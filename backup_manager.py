# -*- coding: utf-8 -*-
"""
Backup & auto-restore for the hosting bot.

Backs up:
  1. bot_data.db   (users, subscriptions, admins, bans, limits, VIP, channels...)
  2. upload_bots/  (users' uploaded files / ZIP projects)

Where:
  - Local copies in BASE_DIR/backups (rotated, last BACKUP_KEEP kept)
  - Telegram: sent to OWNER chat, DB backup is pinned (survives server wipe)

Restore:
  - On startup: if DB missing/corrupt -> newest local backup -> else pinned Telegram backup
  - Owner replies to any backup file with /restore
  - Deleted user files are purged from local backups and DB snapshots
"""
import os
import glob
import shutil
import sqlite3
import zipfile
import logging
import threading
import time
from datetime import datetime

logger = logging.getLogger(__name__)

BACKUP_INTERVAL = 30 * 60          # seconds between automatic backups
BACKUP_KEEP = 10                   # local copies to keep (per type)
TG_SEND_LIMIT = 45 * 1024 * 1024   # Telegram upload limit ~50MB
TG_GET_LIMIT = 20 * 1024 * 1024    # Telegram getFile download limit ~20MB


class BackupManager:
    def __init__(self, bot, owner_id, db_path, uploads_dir, backup_dir):
        self.bot = bot
        self.owner_id = owner_id
        self.db_path = db_path
        self.uploads_dir = uploads_dir
        self.backup_dir = backup_dir
        self._lock = threading.Lock()
        os.makedirs(self.backup_dir, exist_ok=True)

    # ---------- helpers ----------
    @staticmethod
    def _stamp():
        return datetime.now().strftime('%Y%m%d_%H%M%S')

    @staticmethod
    def _is_good_db(path):
        try:
            conn = sqlite3.connect(path, timeout=30)
            ok = conn.execute('PRAGMA integrity_check').fetchone()[0] == 'ok'
            conn.close()
            return ok
        except Exception:
            return False

    def _rotate(self):
        for prefix in ('bot_data_', 'upload_bots_'):
            files = sorted(glob.glob(os.path.join(self.backup_dir, prefix + '*')))
            for old in files[:-BACKUP_KEEP]:
                try:
                    os.remove(old)
                except OSError:
                    pass

    def _download(self, file_id, name):
        info = self.bot.get_file(file_id)
        data = self.bot.download_file(info.file_path)
        path = os.path.join(self.backup_dir, name)
        with open(path, 'wb') as f:
            f.write(data)
        return path

    def _install_db(self, src):
        if os.path.exists(self.db_path):
            os.replace(self.db_path, f"{self.db_path}.bad_{self._stamp()}")
        shutil.copy2(src, self.db_path)

    def _extract(self, zip_path):
        os.makedirs(self.uploads_dir, exist_ok=True)
        root = os.path.abspath(self.uploads_dir)
        with zipfile.ZipFile(zip_path) as z:
            # Refuse archives that would write outside the uploads folder (zip-slip).
            for member in z.infolist():
                target = os.path.abspath(os.path.join(root, member.filename))
                if target != root and not target.startswith(root + os.sep):
                    raise ValueError(f"Unsafe path in backup zip: {member.filename}")
            z.extractall(self.uploads_dir)

    # ---------- creating backups ----------
    def _snapshot_db(self, stamp):
        dest = os.path.join(self.backup_dir, f'bot_data_{stamp}.db')
        src = sqlite3.connect(self.db_path, timeout=30)
        dst = sqlite3.connect(dest, timeout=30)
        try:
            src.backup(dst)  # safe online copy, works while bot is running
        finally:
            dst.close()
            src.close()
        return dest

    def _zip_uploads(self, stamp):
        dest = os.path.join(self.backup_dir, f'upload_bots_{stamp}.zip')
        with zipfile.ZipFile(dest, 'w', zipfile.ZIP_DEFLATED) as z:
            for root, _, files in os.walk(self.uploads_dir):
                for name in files:
                    full = os.path.join(root, name)
                    z.write(full, os.path.relpath(full, self.uploads_dir))
        return dest

    def run_backup(self, send=True):
        with self._lock:
            stamp = self._stamp()
            try:
                db_copy = self._snapshot_db(stamp)
                zip_copy = self._zip_uploads(stamp)
                self._rotate()
                logger.info(f"Backup created: {db_copy} | {zip_copy}")
            except Exception as e:
                logger.error(f"Backup failed: {e}", exc_info=True)
                return False
        if send:
            self._send_to_owner(db_copy, zip_copy)
        return True

    def _send_to_owner(self, db_copy, zip_copy):
        caption = (f"🗄 DB backup - {datetime.now():%d-%m-%Y %H:%M}\n"
                   "Reply to this message with /restore to restore the backup.")
        try:
            with open(db_copy, 'rb') as f:
                msg = self.bot.send_document(self.owner_id, f, caption=caption,
                                             visible_file_name=os.path.basename(db_copy))
            try:
                self.bot.pin_chat_message(self.owner_id, msg.message_id, disable_notification=True)
            except Exception as e:
                logger.warning(f"Could not pin backup: {e}")
        except Exception as e:
            logger.error(f"Failed to send DB backup to owner: {e}")

        try:
            if os.path.getsize(zip_copy) <= TG_SEND_LIMIT:
                with open(zip_copy, 'rb') as f:
                    self.bot.send_document(self.owner_id, f, caption="📦 User files backup",
                                           visible_file_name=os.path.basename(zip_copy))
            else:
                logger.warning("User files zip too big for Telegram. Kept local only.")
        except Exception as e:
            logger.error(f"Failed to send files backup to owner: {e}")

    def loop(self, interval=BACKUP_INTERVAL):
        time.sleep(60)  # let the bot settle first
        while True:
            self.run_backup(send=True)
            time.sleep(interval)

    # ---------- remove deleted user files from backups ----------
    def purge_from_backups(self, user_id, rel_paths=(), projects=()):
        """Call when a user deletes a file or ZIP project. Runs in background."""
        threading.Thread(target=self._purge,
                         args=(user_id, tuple(rel_paths), tuple(projects)),
                         daemon=True).start()

    def _purge(self, user_id, rel_paths, projects):
        exact = {f"{user_id}/{p}" for p in rel_paths}
        prefixes = tuple(f"{user_id}/{p}/" for p in projects)
        with self._lock:
            for zp in glob.glob(os.path.join(self.backup_dir, 'upload_bots_*.zip')):
                try:
                    self._rewrite_zip_without(zp, exact, prefixes)
                except Exception as e:
                    logger.error(f"[PURGE] zip {zp}: {e}")
            for dbp in glob.glob(os.path.join(self.backup_dir, 'bot_data_*.db')):
                try:
                    conn = sqlite3.connect(dbp, timeout=30)
                    for p in rel_paths:
                        conn.execute('DELETE FROM user_files WHERE user_id=? AND file_name=?', (user_id, p))
                    for p in projects:
                        conn.execute('DELETE FROM zip_projects WHERE user_id=? AND project=?', (user_id, p))
                    conn.commit()
                    conn.close()
                except Exception as e:
                    logger.error(f"[PURGE] db {dbp}: {e}")
        logger.info(f"[PURGE] user {user_id}: removed {list(rel_paths)} {list(projects)} from backups")
        self.run_backup(send=True)  # fresh backup so the Telegram copy is clean too

    @staticmethod
    def _rewrite_zip_without(zp, exact, prefixes):
        with zipfile.ZipFile(zp) as src:
            infos = src.infolist()
            if not any(i.filename in exact or i.filename.startswith(prefixes) for i in infos):
                return
            tmp = zp + '.tmp'
            with zipfile.ZipFile(tmp, 'w', zipfile.ZIP_DEFLATED) as dst:
                for i in infos:
                    if i.filename in exact or i.filename.startswith(prefixes):
                        continue
                    dst.writestr(i.filename, src.read(i.filename))
        os.replace(tmp, zp)

    # ---------- restoring ----------
    def restore_if_needed(self):
        """Call BEFORE init_db(). Restores DB if missing or corrupt."""
        if os.path.exists(self.db_path) and self._is_good_db(self.db_path):
            return 'db ok'

        logger.warning("Database missing or corrupt. Trying restore...")

        # 1. Newest local backup
        for p in sorted(glob.glob(os.path.join(self.backup_dir, 'bot_data_*.db')), reverse=True):
            if self._is_good_db(p):
                self._install_db(p)
                logger.info(f"DB restored from local backup: {p}")
                return f'local {os.path.basename(p)}'

        # 2. Pinned backup in owner's Telegram chat
        try:
            chat = self.bot.get_chat(self.owner_id)
            pm = getattr(chat, 'pinned_message', None)
            if pm and pm.document:
                p = self._download(pm.document.file_id, 'restored_from_telegram.db')
                if self._is_good_db(p):
                    self._install_db(p)
                    logger.info("DB restored from Telegram backup.")
                    return 'telegram'
        except Exception as e:
            logger.error(f"Telegram restore failed: {e}")

        logger.warning("No backup found. Starting with a fresh database.")
        return None

    def restore_uploads_if_empty(self):
        """Call after the uploads folder is created."""
        if os.path.isdir(self.uploads_dir) and os.listdir(self.uploads_dir):
            return
        zips = sorted(glob.glob(os.path.join(self.backup_dir, 'upload_bots_*.zip')))
        if zips:
            self._extract(zips[-1])
            logger.info(f"User files restored from {zips[-1]}")

    # ---------- owner commands ----------
    def register_handlers(self):
        @self.bot.message_handler(commands=['backup'])
        def _backup_cmd(message):
            if message.from_user.id != self.owner_id:
                return
            self.bot.reply_to(message, "⏳ Creating backup...")
            ok = self.run_backup(send=True)
            self.bot.send_message(self.owner_id,
                                  "✅ Backup completed." if ok else "❌ Backup failed, check logs.")

        @self.bot.message_handler(commands=['restore'])
        def _restore_cmd(message):
            if message.from_user.id != self.owner_id:
                return
            r = message.reply_to_message
            if not r or not r.document:
                self.bot.reply_to(message, "Reply to any backup file with /restore.")
                return
            name = r.document.file_name or 'backup'
            try:
                path = self._download(r.document.file_id, 'restore_' + name)
                if name.endswith('.db'):
                    if not self._is_good_db(path):
                        self.bot.reply_to(message, "❌ This is not a valid DB file.")
                        return
                    self._install_db(path)
                    self.bot.reply_to(message, "✅ DB restored. Please restart the bot.")
                elif name.endswith('.zip'):
                    self._extract(path)
                    self.bot.reply_to(message, "✅ User files restored.")
                else:
                    self.bot.reply_to(message, "❌ Only reply to a .db or .zip backup file.")
            except Exception as e:
                self.bot.reply_to(message, f"❌ Restore fail: {e}")
