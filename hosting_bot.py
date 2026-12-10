# -*- coding: utf-8 -*-
import telebot
import subprocess
import os
from dotenv import load_dotenv

load_dotenv(dotenv_path=os.path.join(os.path.dirname(os.path.abspath(__file__)), ".env"))
import zipfile
import tempfile
import shutil
from telebot import types
import time
from datetime import datetime, timedelta
import psutil
import sqlite3
import json
import logging
import signal
import threading
import re
import sys
import atexit
import requests
import shlex
import html as _html
import hashlib
import random
from premium_emoji import premiumize_html, leading_button_icon
from ui_theme import (header, divider, badge, meter, section, bullet, gradient_bar,
                      spinner_frames, animate_edit, BRAND)

# Optional: Pillow renders the console as a coloured image. Without it, the console uses plain text mode.
try:
    from PIL import Image, ImageDraw, ImageFont
    PIL_OK = True
except ImportError:
    PIL_OK = False

# --- Flask Keep Alive ---
from flask import Flask
from threading import Thread

app = Flask('')
NAME='STORMY FX HOSTING' 
@app.route('/')
def home():
    return f"I am {NAME} BOT"

def run_flask():
    port = int(os.environ.get("PORT", 8080))
    app.run(host='0.0.0.0', port=port)

def keep_alive():
    t = Thread(target=run_flask)
    t.daemon = True
    t.start()
    print("Flask Keep-Alive server started.")
# --- End Flask Keep Alive ---

# --- Performance tuning (keeps features, pricing and permissions unchanged) ---
FAST_LAUNCH_GAP = 0.08       # brief scheduling yield between bulk launches
_BOT_STARTED_AT = time.time()

def _fmt_uptime(seconds):
    try:
        seconds = int(seconds)
    except Exception:
        seconds = 0
    if seconds < 60:
        return f"{seconds}s"
    if seconds < 3600:
        return f"{seconds // 60}m {seconds % 60}s"
    if seconds < 86400:
        return f"{seconds // 3600}h {(seconds % 3600) // 60}m"
    return f"{seconds // 86400}d {(seconds % 86400) // 3600}h"
FAST_STATUS_DELAY = 0.25     # UI status refresh after starting a process
FAST_RESTART_GAP = 0.25      # short settle time after a process has been stopped
FAST_RESUME_SETTLE = 3      # allow resumed processes to register before first state save

# --- Configuration ---
TOKEN = os.getenv('BOT_TOKEN', '').strip()
if not TOKEN:
    raise RuntimeError('BOT_TOKEN is missing. Set it in the .env file beside hosting_bot.py.')
OWNER_ID = int(os.getenv('OWNER_ID', '0') or 0)
if not OWNER_ID:
    raise RuntimeError('OWNER_ID is missing. Set it in the .env file beside hosting_bot.py.')
try:
    ADMIN_ID = int(os.getenv('ADMIN_ID', str(OWNER_ID)))
except ValueError:
    ADMIN_ID = OWNER_ID
YOUR_USERNAME = os.getenv('YOUR_USERNAME', '@stormy_fx').strip()
UPDATE_CHANNEL = os.getenv('UPDATE_CHANNEL', '@stormy_fx').strip()

# Folder setup
BASE_DIR = os.path.abspath(os.path.dirname(__file__))
UPLOAD_BOTS_DIR = os.path.join(BASE_DIR, 'upload_bots')
IROTECH_DIR = os.path.join(BASE_DIR, 'inf')
DATABASE_PATH = os.path.join(IROTECH_DIR, 'bot_data.db')

# File upload limits
FREE_USER_LIMIT = 5
SUBSCRIBED_USER_LIMIT = 29
ADMIN_LIMIT = 20  # admins: max 20 single files
OWNER_LIMIT = float('inf')

# ZIP project limits (counts ZIP projects, not individual files).
# When the limit is reached, new ZIP upload is blocked (old projects are NOT auto-deleted).
FREE_ZIP_LIMIT = 5
SUBSCRIBED_ZIP_LIMIT = 10
VIP_ZIP_LIMIT = 20
OWNER_ZIP_LIMIT = float('inf')  # owner: unlimited ZIP projects
ADMIN_ZIP_LIMIT = 20  # admins: max 20 ZIP projects

# Storage limit (total size of all files). Unlimited for VIP, admins and owner.
FREE_STORAGE_LIMIT = 10 * 1024 * 1024  # 10 MB
DEFAULT_VIP_PRICE = "7 days = 30 rs\n15 days = 50 rs\n30 days = 80 rs\nPermanent = 599 rs"
DEFAULT_BOOST_PRICE = ("💾 +50 MB storage\n💾 +200 MB storage\n💾 +1 GB storage\n"
                       "🤖 +1 / +3 / +5 running scripts\n📦 +5 / +20 ZIP projects\n"
                       "🔄 Unlimited auto-restart (never stops after crashes)")

# Create necessary directories
os.makedirs(UPLOAD_BOTS_DIR, exist_ok=True)
os.makedirs(IROTECH_DIR, exist_ok=True)

def _db_connect():
    """One SQLite connection with a generous busy timeout.

    WAL mode (enabled once in init_db) lets readers and the writer work at the
    same time, and the timeout makes concurrent write bursts wait instead of
    raising 'database is locked'.
    """
    conn = sqlite3.connect(DATABASE_PATH, timeout=30, check_same_thread=False)
    try:
        conn.execute('PRAGMA busy_timeout=30000')
    except sqlite3.Error:
        pass
    return conn

# Initialize bot
bot = telebot.TeleBot(TOKEN)

# --- Data structures ---
bot_scripts = {}
# Launch info of running scripts. Used only by the startup self-heal (restarts a script after an auto-fix).
# Manual Stop / Delete / ban / storage-limit stop remove the entry.
launch_info = {}  # {script_key: {'owner', 'file', 'path', 'folder', 'type', 'msg'}}
user_subscriptions = {}
user_files = {}
active_users = set()
user_profiles_mem = {}  # {user_id: {first_name,last_name,username,language_code,joined_at,last_seen_at}}
script_restart_hours = {}  # {(user_id, base_file_name): hour 0-23} daily auto-restart
user_boosts_mem = {}  # {user_id: {storage_mb, running, zip, autoheal}} paid add-ons granted by admins
admin_ids = {ADMIN_ID, OWNER_ID}
banned_users = set()
user_limits = {}  # Custom limits per user
bot_locked = False
vip_users = set()     # VIP users (unlimited storage)
vip_expiry = {}      # {user_id: datetime or None (permanent)}
bot_settings = {}     # misc settings from DB, e.g. 'vip_price'

# --- Manual Modules Installation System ---
pending_modules = {}  # {user_id: {module_name: package_name}}
manual_install_requests = {}  # {admin_id: {user_id: {module_name: package_name}}}

# --- Mandatory Channels/Groups ---
mandatory_channels = {}  # {channel_id: {'username': 'channel_username', 'name': 'Channel Name'}}

# Store pending ZIP files for approval
pending_zip_files = {}  # {user_id: {file_name: file_content}}

# --- Security Settings ---
SECURITY_CONFIG = {
    'blocked_modules': ['os.system', 'os', 'zipfile', 'subprocess.Popen', 'subprocess', 'eval', 'exec','compile', '__import__'],
    'max_file_size': 20 * 1024 * 1024,  # 20MB
    'max_script_runtime': 3600,  # 1 hour
    'allowed_extensions': ['.py', '.js'],
    'blocked_imports': ['shutil.rmtree', 'subprocess','os.remove', 'os.unlink']
}

# --- Logging Setup ---
logging.basicConfig(level=logging.INFO,
                    format='%(asctime)s - %(name)s - %(levelname)s - %(message)s')
logger = logging.getLogger(__name__)

# Persistent, rotated log file next to the database (production diagnostics).
from logging.handlers import RotatingFileHandler
try:
    _file_handler = RotatingFileHandler(os.path.join(IROTECH_DIR, 'bot.log'),
                                        maxBytes=5 * 1024 * 1024, backupCount=3, encoding='utf-8')
    _file_handler.setFormatter(logging.Formatter('%(asctime)s - %(name)s - %(levelname)s - %(message)s'))
    logging.getLogger().addHandler(_file_handler)
except Exception as _log_err:
    logger.warning(f"Could not open log file: {_log_err}")

# Temporary UI messages (e.g. Bot Speed) are removed after TEMP_UI_MESSAGE_SECONDS.
# Set TEMP_UI_SECONDS=0 in .env to keep them forever.
try:
    TEMP_UI_MESSAGE_SECONDS = max(0, int(os.getenv('TEMP_UI_SECONDS', '10')))
except ValueError:
    TEMP_UI_MESSAGE_SECONDS = 10

def _delete_message_later(chat_id, message_id, delay=TEMP_UI_MESSAGE_SECONDS):
    if not chat_id or not message_id or delay is None or delay <= 0:
        return
    def _delete():
        try:
            bot.delete_message(chat_id, message_id)
        except Exception as exc:
            # Telegram may reject deletion if the message is already gone or too old.
            logger.debug("Temporary message cleanup skipped (%s): %s", message_id, exc)
    timer = threading.Timer(delay, _delete)
    timer.daemon = True
    timer.start()
    return timer

# --- Auto-clean chat: delete bot replies after AUTO_DELETE_SECONDS ---
# Messages that carry any keyboard (menus, console, control panels), broadcasts and
# documents (backups, logs) are never deleted automatically.
try:
    AUTO_DELETE_SECONDS = max(0, int(os.getenv('AUTO_DELETE_SECONDS', '0')))
except ValueError:
    AUTO_DELETE_SECONDS = 0

def _schedule_auto_delete(msg, reply_markup=None):
    if not AUTO_DELETE_SECONDS or msg is None or reply_markup is not None:
        return
    chat_id = getattr(getattr(msg, 'chat', None), 'id', None)
    msg_id = getattr(msg, 'message_id', None)
    if chat_id and msg_id:
        _delete_message_later(chat_id, msg_id, AUTO_DELETE_SECONDS)

# --- 🎨 Colored Buttons (Telegram Bot API 9.4+ "style": primary=blue, success=green, danger=red) ---
# This patch automatically colours each InlineKeyboardButton / KeyboardButton based on its text.
# To colour a button manually: set types.InlineKeyboardButton(..., style='danger').
_BTN_RED = ('stop', 'delete', 'remove', 'reject', 'cancel', 'kill', 'exit', 'close', 'cleanup', 'terminate', 'lock bot', 'ban')
_BTN_GREEN = ('start', 'run', 'approve', 'add', 'upload', 'confirm', 'install', 'open', 'join', 'verify',
              'essentials', 'update & upgrade', 'termux')

def auto_button_style(text, callback_data=None):
    t = (text or '').lower()
    cd = (callback_data or '').lower()
    if 'unban' in t or 'unlock' in t:
        return 'success'
    if 'restart' in t or 'back' in t or cd == 'back_to_main':
        return 'primary'
    if any(k in t for k in _BTN_RED):
        return 'danger'
    if any(k in t for k in _BTN_GREEN):
        return 'success'
    return 'primary'

def _patch_button_colors():
    for cls in (types.InlineKeyboardButton, types.KeyboardButton):
        if not hasattr(cls, 'to_dict') or getattr(cls, '_colors_patched', False):
            continue
        def _make(orig):
            def to_dict(self):
                d = orig(self)
                if isinstance(d, dict) and 'style' not in d:
                    s = getattr(self, 'style', None) or auto_button_style(d.get('text', ''), d.get('callback_data'))
                    if s:
                        d['style'] = s
                return d
            return to_dict
        cls.to_dict = _make(cls.to_dict)
        cls._colors_patched = True

_patch_button_colors()

def _patch_button_icons():
    """Give inline buttons a premium (animated) icon instead of a unicode emoji.

    "📢 Updates Channel" -> text "Updates Channel" + icon_custom_emoji_id=<animated 📢 alias>.
    Colour patch runs first, so button colour still sees the original text.
    Toggle with BUTTON_PREMIUM_ICONS=0 in .env (the patch is applied at import,
    so flip the env var before restarting).
    """
    if os.getenv('BUTTON_PREMIUM_ICONS', '1') == '0':
        return
    cls = types.InlineKeyboardButton
    if not hasattr(cls, 'to_dict') or getattr(cls, '_icons_patched', False):
        return
    orig = cls.to_dict
    def to_dict(self):
        d = orig(self)
        if isinstance(d, dict) and 'icon_custom_emoji_id' not in d:
            hit = leading_button_icon(d.get('text', ''))
            if hit:
                icon_id, rest = hit
                if rest:  # never send an empty button label
                    d['icon_custom_emoji_id'] = icon_id
                    d['text'] = rest
        return d
    cls.to_dict = to_dict
    cls._icons_patched = True

_patch_button_icons()

# --- Blockquote wrapper: every bot message and caption is sent inside a Telegram quote (blockquote) ---
_ORIG = {
    'send_message': telebot.TeleBot.send_message,
    'edit_message_text': telebot.TeleBot.edit_message_text,
    'send_photo': telebot.TeleBot.send_photo,
    'send_document': telebot.TeleBot.send_document,
    'send_video': telebot.TeleBot.send_video,
    'edit_message_caption': telebot.TeleBot.edit_message_caption,
}

def _md_to_html(escaped):
    """Convert the bot's Markdown to HTML. The input must already be HTML-escaped."""
    s = re.sub(r'```(.+?)```', lambda m: '<pre>' + m.group(1).strip('\n') + '</pre>', escaped, flags=re.S)
    s = re.sub(r'`([^`\n]+)`', r'<code>\1</code>', s)
    s = re.sub(r'\*([^*\n]+)\*', r'<b>\1</b>', s)
    s = re.sub(r'\[([^\]\n]+)\]\((https?://[^)\s]+)\)', r'<a href="\2">\1</a>', s)
    return s

def _quote_html(text, parse_mode, limit):
    """Return (html_text, 'HTML') wrapped in a blockquote, or None if the text should be sent unchanged."""
    if not isinstance(text, str) or not text:
        return None
    pm = (parse_mode or '').lower()
    if pm == 'html':
        body = text
    else:
        body = _html.escape(text, quote=False)
        if pm.startswith('markdown'):
            body = _md_to_html(body)
    body = premiumize_html(body)
    if len(body) > 800:   # long cards collapse into a luxury expandable quote
        quoted = '<blockquote expandable>' + body + '</blockquote>'
    else:
        quoted = '<blockquote>' + body + '</blockquote>'
    return (quoted, 'HTML') if len(quoted) <= limit else None

# Telegram premium message effects (sparkle overlays on sent messages).
# If a client/API rejects an effect, wrappers below retry without it.
EFFECT_PARTY = '5046509860389126442'    # 🎉
EFFECT_FIRE = '5104841245755180586'     # 🔥
EFFECT_HEART = '5159385139981059251'    # ❤️
EFFECT_THUMBSUP = '5107584321108051014' # 👍

_sticker_cache = {}

def _premium_sticker_file_id(alt='🎉'):
    """Animated sticker file_id for a glyph from PREMIUM_STICKER_PACK (default AnimatedEmojies)."""
    if alt in _sticker_cache:
        return _sticker_cache[alt]
    fid = None
    try:
        ss = bot.get_sticker_set(os.getenv('PREMIUM_STICKER_PACK', 'AnimatedEmojies'))
        stickers = getattr(ss, 'stickers', None) or []
        chosen = next((s for s in stickers if getattr(s, 'emoji', None) == alt), None) or (stickers[0] if stickers else None)
        fid = getattr(chosen, 'file_id', None) if chosen else None
    except Exception as e:
        logger.debug(f"Premium sticker pack lookup failed: {e}")
    _sticker_cache[alt] = fid
    return fid

def _send_premium_sticker(chat_id, alt='🎉'):
    fid = _premium_sticker_file_id(alt)
    if not fid:
        return False
    try:
        bot.send_sticker(chat_id, fid)
        return True
    except Exception as e:
        logger.debug(f"Premium sticker send failed: {e}")
        _sticker_cache.pop(alt, None)
        return False

def _is_parse_error(e):
    s = str(e).lower()
    return 'parse' in s or 'entit' in s or 'unsupported' in s

def _q_send_message(self, chat_id, text, parse_mode=None, *args, **kwargs):
    keep = kwargs.pop('keep', False)   # internal flag: never forward to Telegram
    q = _quote_html(text, parse_mode, 4096) if not args and 'entities' not in kwargs else None
    msg = None
    if q:
        try:
            msg = _ORIG['send_message'](self, chat_id, q[0], parse_mode=q[1], **kwargs)
        except Exception as e:
            if 'message_effect_id' in kwargs:   # effect rejected: retry plain
                kwargs.pop('message_effect_id')
                try:
                    msg = _ORIG['send_message'](self, chat_id, q[0], parse_mode=q[1], **kwargs)
                except Exception as e2:
                    if not _is_parse_error(e2):
                        raise
            elif not _is_parse_error(e):
                raise
    if msg is None:
        try:
            msg = _ORIG['send_message'](self, chat_id, text, parse_mode, *args, **kwargs)
        except Exception as e:
            if 'message_effect_id' in kwargs:
                kwargs.pop('message_effect_id')
                msg = _ORIG['send_message'](self, chat_id, text, parse_mode, *args, **kwargs)
            else:
                raise
    if not keep:
        _schedule_auto_delete(msg, kwargs.get('reply_markup'))
    return msg

def _q_edit_message_text(self, text, chat_id=None, message_id=None, inline_message_id=None,
                         parse_mode=None, *args, **kwargs):
    q = _quote_html(text, parse_mode, 4096) if not args and 'entities' not in kwargs else None
    if q:
        try:
            return _ORIG['edit_message_text'](self, q[0], chat_id=chat_id, message_id=message_id,
                                              inline_message_id=inline_message_id, parse_mode=q[1], **kwargs)
        except Exception as e:
            if not _is_parse_error(e):
                raise
    return _ORIG['edit_message_text'](self, text, chat_id, message_id, inline_message_id, parse_mode,
                                      *args, **kwargs)

def _make_caption_wrapper(name, auto_delete=False):
    orig = _ORIG[name]
    def wrapper(self, *args, **kwargs):
        keep = kwargs.pop('keep', False)
        msg = None
        cap = kwargs.get('caption')
        if cap and 'caption_entities' not in kwargs:
            q = _quote_html(cap, kwargs.get('parse_mode'), 1024)
            if q:
                try:
                    msg = orig(self, *args, **dict(kwargs, caption=q[0], parse_mode=q[1]))
                except Exception as e:
                    if 'message_effect_id' in kwargs:   # effect rejected: retry plain
                        _kw = {k2: v2 for k2, v2 in kwargs.items() if k2 != 'message_effect_id'}
                        try:
                            msg = orig(self, *args, **dict(_kw, caption=q[0], parse_mode=q[1]))
                        except Exception as e2:
                            if not _is_parse_error(e2):
                                raise
                    elif not _is_parse_error(e):
                        raise
        if msg is None:
            try:
                msg = orig(self, *args, **kwargs)
            except Exception as e:
                if 'message_effect_id' in kwargs:
                    msg = orig(self, *args, **{k2: v2 for k2, v2 in kwargs.items() if k2 != 'message_effect_id'})
                else:
                    raise
        if auto_delete and not keep:
            _schedule_auto_delete(msg, kwargs.get('reply_markup'))
        return msg
    wrapper.__name__ = name
    return wrapper

telebot.TeleBot.send_message = _q_send_message
telebot.TeleBot.edit_message_text = _q_edit_message_text
for _name, _auto_delete in (('send_photo', True), ('send_document', False),
                           ('send_video', True), ('edit_message_caption', False)):
    setattr(telebot.TeleBot, _name, _make_caption_wrapper(_name, _auto_delete))


# --- Command Button Layouts ---
COMMAND_BUTTONS_LAYOUT_USER_SPEC = [
    ["📢 Updates Channel"],
    ["📤 Upload File", "📂 Check Files"],
    ["⚡ Bot Speed", "📊 Statistics"],
    ["📞 Contact Owner"],
    ["💎 VIP Price"],
    ["📦 Manual Install"]
]

ADMIN_COMMAND_BUTTONS_LAYOUT_USER_SPEC = [
    ["📢 Updates Channel"],
    ["📤 Upload File", "📂 Check Files"],
    ["⚡ Bot Speed", "📊 Statistics"],
    ["📢 Broadcast"],
    ["🔒 Lock Bot", "🟢 Running All Code"],
    ["👑 Admin Panel", "📞 Contact Owner"],
    ["📢 Channel Add", "🛠️ Manual Install"],
    ["👥 User Management", "⚙️ Settings"]
]

# --- Database Setup ---
def init_db():
    """Initialize the database with required tables"""
    logger.info(f"Initializing database at: {DATABASE_PATH}")
    try:
        conn = _db_connect()
        c = conn.cursor()
        c.execute('PRAGMA journal_mode=WAL')
        c.execute('PRAGMA synchronous=NORMAL')
        c.execute('''CREATE TABLE IF NOT EXISTS subscriptions
                     (user_id INTEGER PRIMARY KEY, expiry TEXT)''')
        c.execute('''CREATE TABLE IF NOT EXISTS user_files
                     (user_id INTEGER, file_name TEXT, file_type TEXT,
                      PRIMARY KEY (user_id, file_name))''')
        c.execute('''CREATE TABLE IF NOT EXISTS zip_projects
                     (user_id INTEGER, project TEXT, uploaded_at REAL,
                      PRIMARY KEY (user_id, project))''')
        c.execute('''CREATE TABLE IF NOT EXISTS active_users
                     (user_id INTEGER PRIMARY KEY, join_date TEXT, last_seen TEXT)''')
        c.execute('''CREATE TABLE IF NOT EXISTS user_profiles
                     (user_id INTEGER PRIMARY KEY, first_name TEXT, last_name TEXT,
                      username TEXT, language_code TEXT, joined_at TEXT, last_seen_at TEXT)''')
        c.execute('''CREATE TABLE IF NOT EXISTS script_schedules
                     (user_id INTEGER, file_name TEXT, restart_hour INTEGER,
                      PRIMARY KEY (user_id, file_name))''')
        c.execute('''CREATE TABLE IF NOT EXISTS user_boosts
                     (user_id INTEGER PRIMARY KEY, storage_mb INTEGER DEFAULT 0,
                      extra_running INTEGER DEFAULT 0, extra_zip INTEGER DEFAULT 0,
                      autoheal_unlimited INTEGER DEFAULT 0, updated_at TEXT, updated_by INTEGER)''')
        c.execute('''CREATE TABLE IF NOT EXISTS admins
                     (user_id INTEGER PRIMARY KEY, added_by INTEGER, added_date TEXT)''')
        c.execute('''CREATE TABLE IF NOT EXISTS banned_users
                     (user_id INTEGER PRIMARY KEY, reason TEXT, banned_by INTEGER, ban_date TEXT)''')
        c.execute('''CREATE TABLE IF NOT EXISTS user_limits
                     (user_id INTEGER PRIMARY KEY, file_limit INTEGER, set_by INTEGER, set_date TEXT)''')
        c.execute('''CREATE TABLE IF NOT EXISTS vip_users
                     (user_id INTEGER PRIMARY KEY, added_by INTEGER, added_date TEXT)''')
        try: c.execute('ALTER TABLE vip_users ADD COLUMN expiry TEXT')
        except sqlite3.OperationalError: pass  # column already exists
        c.execute('''CREATE TABLE IF NOT EXISTS bot_settings
                     (key TEXT PRIMARY KEY, value TEXT)''')
        c.execute('''CREATE TABLE IF NOT EXISTS mandatory_channels
                     (channel_id TEXT PRIMARY KEY, 
                      channel_username TEXT,
                      channel_name TEXT,
                      added_by INTEGER,
                      added_date TEXT)''')
        c.execute('''CREATE TABLE IF NOT EXISTS install_logs
                     (id INTEGER PRIMARY KEY AUTOINCREMENT,
                      user_id INTEGER,
                      module_name TEXT,
                      package_name TEXT,
                      status TEXT,
                      log TEXT,
                      install_date TEXT)''')
        
        c.execute('INSERT OR IGNORE INTO admins (user_id, added_by, added_date) VALUES (?, ?, ?)', 
                  (OWNER_ID, OWNER_ID, datetime.now().isoformat()))
        if ADMIN_ID != OWNER_ID:
            c.execute('INSERT OR IGNORE INTO admins (user_id, added_by, added_date) VALUES (?, ?, ?)', 
                      (ADMIN_ID, OWNER_ID, datetime.now().isoformat()))
        conn.commit()
        conn.close()
        logger.info("Database initialized successfully.")
    except Exception as e:
        logger.error(f"❌ Database initialization error: {e}", exc_info=True)

def load_data():
    """Load data from database into memory"""
    logger.info("Loading data from database...")
    try:
        conn = _db_connect()
        c = conn.cursor()

        # Load subscriptions
        c.execute('SELECT user_id, expiry FROM subscriptions')
        for user_id, expiry in c.fetchall():
            try:
                user_subscriptions[user_id] = {'expiry': datetime.fromisoformat(expiry)}
            except ValueError:
                logger.warning(f"⚠️ Invalid expiry date format for user {user_id}: {expiry}. Skipping.")

        # Load user files
        c.execute('SELECT user_id, file_name, file_type FROM user_files')
        for user_id, file_name, file_type in c.fetchall():
            if user_id not in user_files:
                user_files[user_id] = []
            user_files[user_id].append((file_name, file_type))

        # Load active users
        c.execute('SELECT user_id FROM active_users')
        active_users.update(user_id for (user_id,) in c.fetchall())

        # Load user profiles (name/username/language saved on every /start)
        try:
            c.execute('SELECT user_id, first_name, last_name, username, language_code, joined_at, last_seen_at FROM user_profiles')
            for uid, fn, ln, un, lc, ja, ls in c.fetchall():
                user_profiles_mem[uid] = {'first_name': fn, 'last_name': ln, 'username': un,
                                          'language_code': lc, 'joined_at': ja, 'last_seen_at': ls}
        except Exception as e:
            logger.warning(f"Could not load user_profiles: {e}")

        # Load daily restart schedules
        try:
            c.execute('SELECT user_id, file_name, restart_hour FROM script_schedules')
            for _uid, _fn, _hr in c.fetchall():
                if _hr is not None and 0 <= int(_hr) <= 23:
                    script_restart_hours[(int(_uid), _fn)] = int(_hr)
        except Exception as e:
            logger.warning(f"Could not load script_schedules: {e}")

        # Load paid boosts
        try:
            c.execute('SELECT user_id, storage_mb, extra_running, extra_zip, autoheal_unlimited FROM user_boosts')
            for _uid, _smb, _er, _ez, _ah in c.fetchall():
                user_boosts_mem[int(_uid)] = {'storage_mb': int(_smb or 0), 'running': int(_er or 0),
                                              'zip': int(_ez or 0), 'autoheal': int(_ah or 0)}
        except Exception as e:
            logger.warning(f"Could not load user_boosts: {e}")

        # Load admins
        c.execute('SELECT user_id FROM admins')
        admin_ids.update(user_id for (user_id,) in c.fetchall())

        # Load banned users
        c.execute('SELECT user_id FROM banned_users')
        banned_users.update(user_id for (user_id,) in c.fetchall())

        # Load user limits
        c.execute('SELECT user_id, file_limit FROM user_limits')
        for user_id, file_limit in c.fetchall():
            user_limits[user_id] = file_limit

        # Load VIP users
        c.execute('SELECT user_id, expiry FROM vip_users')
        for uid, exp in c.fetchall():
            vip_users.add(uid)
            try:
                vip_expiry[uid] = datetime.fromisoformat(exp) if exp else None
            except Exception:
                logger.warning(f"Invalid VIP expiry for {uid}: {exp}. Treating as permanent.")
                vip_expiry[uid] = None

        # Load bot settings
        c.execute('SELECT key, value FROM bot_settings')
        bot_settings.update({k: v for k, v in c.fetchall()})

        # Load mandatory channels
        c.execute('SELECT channel_id, channel_username, channel_name FROM mandatory_channels')
        for channel_id, channel_username, channel_name in c.fetchall():
            mandatory_channels[channel_id] = {
                'username': channel_username,
                'name': channel_name
            }

        conn.close()
        logger.info(f"Data loaded: {len(active_users)} users, {len(user_subscriptions)} subscriptions, {len(admin_ids)} admins, {len(banned_users)} banned users, {len(user_limits)} custom limits, {len(mandatory_channels)} mandatory channels.")
    except Exception as e:
        logger.error(f"❌ Error loading data: {e}", exc_info=True)

# --- Backup / auto-restore ---
from backup_manager import BackupManager
backup = BackupManager(bot, OWNER_ID, DATABASE_PATH, UPLOAD_BOTS_DIR, os.path.join(BASE_DIR, 'backups'))
backup.restore_if_needed()         # restore DB if missing/corrupt (must run before init_db)
backup.restore_uploads_if_empty()
backup.register_handlers()         # /backup and /restore

# Initialize DB and Load Data at startup
init_db()
load_data()

# --- Security Functions ---
# Advisory only: uploads are auto-approved, so these patterns are just what gets
# reported to admins. Kept narrow on purpose - a hosting bot runs arbitrary user
# code by design, and overly broad matches (e.g. 'ls', 'pid', '.name') only create noise.
_SUSPICIOUS_PATTERNS = [
    r'\bos\.system\b',
    r'\bsubprocess\.(Popen|call|run)\b',
    r'\beval\b',
    r'\bexec\b',
    r'\b__import__\b',
    r'rm\s+-rf',
    r'format\s+c:',
    r'\bdel\s+c:',
    r'\bshutdown\b',
    r'\breboot\b',
    r'\bmkfs\b',
    r'\bfdisk\b',
    r'dd\s+if=',
    r'chmod\s+777',
]

def _find_suspicious(content):
    return [p for p in _SUSPICIOUS_PATTERNS if re.search(p, content, re.IGNORECASE)]

def check_code_security(file_path, file_type):
    """Check code for dangerous commands (advisory)."""
    try:
        with open(file_path, 'r', encoding='utf-8', errors='ignore') as f:
            content = f.read()
        found_patterns = _find_suspicious(content)
        if found_patterns:
            logger.warning(f"🚨 Dangerous patterns detected in {file_path}: {found_patterns}")
            return False, f"Code contains dangerous commands: {', '.join(found_patterns[:5])}"  # Show first 5 only
        return True, "Code is safe"
    except Exception as e:
        logger.error(f"Error in security check: {e}")
        return False, f"Security check error: {str(e)}"

def scan_zip_security(zip_path):
    """Check ZIP contents for security (advisory)."""
    try:
        with zipfile.ZipFile(zip_path, 'r') as zip_ref:
            for file_info in zip_ref.infolist():
                if file_info.filename.endswith(('.py', '.js', '.zip', '.txt', '.sh', '.bat', '.cmd')):
                    with zip_ref.open(file_info.filename) as f:
                        try:
                            content = f.read().decode('utf-8', errors='ignore')
                        except Exception:
                            continue
                        found = _find_suspicious(content)
                        if found:
                            return False, f"File {file_info.filename} contains dangerous command: {found[0]}"
        return True, "Archive is safe"
    except Exception as e:
        return False, f"Error scanning archive: {str(e)}"

# --- Mandatory Channels Functions ---
def is_user_member(user_id, channel_id):
    """Check if user is member of a channel"""
    try:
        chat_member = bot.get_chat_member(channel_id, user_id)
        return chat_member.status in ['member', 'administrator', 'creator']
    except Exception as e:
        logger.error(f"Error checking channel membership for {user_id} in {channel_id}: {e}")
        return False

def check_mandatory_subscription(user_id):
    """Check if user is subscribed to all mandatory channels"""
    if not mandatory_channels:
        return True, []  # No mandatory channels exist
    
    not_joined = []
    for channel_id, channel_info in mandatory_channels.items():
        if not is_user_member(user_id, channel_id):
            not_joined.append((channel_id, channel_info))
    
    if not_joined:
        return False, not_joined
    return True, []

def save_mandatory_channel(channel_id, channel_username, channel_name, added_by):
    """Save mandatory channel to database"""
    with DB_LOCK:
        conn = _db_connect()
        c = conn.cursor()
        try:
            added_date = datetime.now().isoformat()
            c.execute('INSERT OR REPLACE INTO mandatory_channels (channel_id, channel_username, channel_name, added_by, added_date) VALUES (?, ?, ?, ?, ?)',
                      (channel_id, channel_username, channel_name, added_by, added_date))
            conn.commit()
            mandatory_channels[channel_id] = {
                'username': channel_username,
                'name': channel_name
            }
            logger.info(f"Saved mandatory channel: {channel_name} ({channel_id})")
            return True
        except sqlite3.Error as e:
            logger.error(f"❌ SQLite error saving channel: {e}")
            return False
        except Exception as e:
            logger.error(f"❌ Unexpected error saving channel: {e}", exc_info=True)
            return False
        finally:
            conn.close()

def remove_mandatory_channel_db(channel_id):
    """Remove mandatory channel from database"""
    with DB_LOCK:
        conn = _db_connect()
        c = conn.cursor()
        try:
            c.execute('DELETE FROM mandatory_channels WHERE channel_id = ?', (channel_id,))
            conn.commit()
            if channel_id in mandatory_channels:
                del mandatory_channels[channel_id]
            logger.info(f"Removed mandatory channel: {channel_id}")
            return True
        except sqlite3.Error as e:
            logger.error(f"❌ SQLite error removing channel: {e}")
            return False
        except Exception as e:
            logger.error(f"❌ Unexpected error removing channel: {e}", exc_info=True)
            return False
        finally:
            conn.close()

def create_mandatory_channels_menu():
    """Create mandatory channels management menu"""
    markup = types.InlineKeyboardMarkup(row_width=2)
    markup.row(
        types.InlineKeyboardButton('➕ Add Channel', callback_data='add_mandatory_channel'),
        types.InlineKeyboardButton('➖ Remove Channel', callback_data='remove_mandatory_channel')
    )
    markup.row(types.InlineKeyboardButton('📋 List Channels', callback_data='list_mandatory_channels'))
    markup.row(types.InlineKeyboardButton('🔙 Back to Main', callback_data='back_to_main'))
    return markup

def create_subscription_check_message(not_joined_channels):
    """Create subscription verification message"""
    message = (f"{header('ACCESS LOCKED', '🔒')}\n\n"
               "👋 Almost in! Join the channels below to unlock the bot.\n\n")
    
    markup = types.InlineKeyboardMarkup()
    
    for channel_id, channel_info in not_joined_channels:
        channel_username = channel_info.get('username', '')
        channel_name = channel_info.get('name', 'Channel')
        
        if channel_username:
            channel_link = f"https://t.me/{channel_username.replace('@', '')}"
        else:
            channel_link = f"https://t.me/c/{channel_id.replace('-100', '')}"
        
        message += f"〔 ✦ {channel_name} 〕\n"
        markup.add(types.InlineKeyboardButton(f"Join {channel_name}", url=channel_link))
    
    message += "\n✅ Joined everything? Tap Verify."
    markup.add(types.InlineKeyboardButton("✅ Verify Subscription", callback_data='check_subscription_status'))
    
    return message, markup

# --- Database Lock ---
DB_LOCK = threading.Lock()

# --- User Management Functions ---
def is_user_banned(user_id):
    """Check if user is banned"""
    return user_id in banned_users

def ban_user_db(user_id, reason, banned_by):
    """Ban a user"""
    with DB_LOCK:
        conn = _db_connect()
        c = conn.cursor()
        try:
            ban_date = datetime.now().isoformat()
            c.execute('INSERT OR REPLACE INTO banned_users (user_id, reason, banned_by, ban_date) VALUES (?, ?, ?, ?)',
                      (user_id, reason, banned_by, ban_date))
            conn.commit()
            banned_users.add(user_id)
            logger.warning(f"User {user_id} banned by {banned_by}. Reason: {reason}")
            return True
        except sqlite3.Error as e:
            logger.error(f"❌ SQLite error banning user {user_id}: {e}")
            return False
        except Exception as e:
            logger.error(f"❌ Unexpected error banning user {user_id}: {e}", exc_info=True)
            return False
        finally:
            conn.close()

def unban_user_db(user_id):
    """Unban a user"""
    with DB_LOCK:
        conn = _db_connect()
        c = conn.cursor()
        try:
            c.execute('DELETE FROM banned_users WHERE user_id = ?', (user_id,))
            conn.commit()
            banned_users.discard(user_id)
            logger.info(f"User {user_id} unbanned")
            return True
        except sqlite3.Error as e:
            logger.error(f"❌ SQLite error unbanning user {user_id}: {e}")
            return False
        except Exception as e:
            logger.error(f"❌ Unexpected error unbanning user {user_id}: {e}", exc_info=True)
            return False
        finally:
            conn.close()

def set_user_limit_db(user_id, limit, set_by):
    """Set custom file limit for a user"""
    with DB_LOCK:
        conn = _db_connect()
        c = conn.cursor()
        try:
            set_date = datetime.now().isoformat()
            c.execute('INSERT OR REPLACE INTO user_limits (user_id, file_limit, set_by, set_date) VALUES (?, ?, ?, ?)',
                      (user_id, limit, set_by, set_date))
            conn.commit()
            user_limits[user_id] = limit
            logger.info(f"Set file limit {limit} for user {user_id} by {set_by}")
            return True
        except sqlite3.Error as e:
            logger.error(f"❌ SQLite error setting limit for user {user_id}: {e}")
            return False
        except Exception as e:
            logger.error(f"❌ Unexpected error setting limit for user {user_id}: {e}", exc_info=True)
            return False
        finally:
            conn.close()

def remove_user_limit_db(user_id):
    """Remove custom file limit for a user"""
    with DB_LOCK:
        conn = _db_connect()
        c = conn.cursor()
        try:
            c.execute('DELETE FROM user_limits WHERE user_id = ?', (user_id,))
            conn.commit()
            if user_id in user_limits:
                del user_limits[user_id]
            logger.info(f"Removed custom limit for user {user_id}")
            return True
        except sqlite3.Error as e:
            logger.error(f"❌ SQLite error removing limit for user {user_id}: {e}")
            return False
        except Exception as e:
            logger.error(f"❌ Unexpected error removing limit for user {user_id}: {e}", exc_info=True)
            return False
        finally:
            conn.close()

# --- Modified Helper Functions ---
def get_user_folder(user_id):
    """Get or create user's folder for storing files"""
    user_folder = os.path.join(UPLOAD_BOTS_DIR, str(user_id))
    os.makedirs(user_folder, exist_ok=True)
    return user_folder

def get_user_file_limit(user_id):
    """Get the file upload limit for a user"""
    if user_id == OWNER_ID: return OWNER_LIMIT
    if user_id in admin_ids: return ADMIN_LIMIT
    if user_id in user_limits: return user_limits[user_id]
    if user_id in user_subscriptions and user_subscriptions[user_id]['expiry'] > datetime.now():
        return SUBSCRIBED_USER_LIMIT
    return FREE_USER_LIMIT

def get_user_file_count(user_id):
    """Number of single .py/.js files of a user (ZIP project files are not counted)"""
    return sum(1 for fn, _ in user_files.get(user_id, []) if '/' not in fn)

def get_user_zip_limit(user_id):
    """Max ZIP projects a user can keep (tier limit + paid boost)."""
    if user_id == OWNER_ID: return OWNER_ZIP_LIMIT
    if user_id in admin_ids: return ADMIN_ZIP_LIMIT
    if user_id in user_limits: base = user_limits[user_id]
    elif user_id in vip_users: base = VIP_ZIP_LIMIT
    elif user_id in user_subscriptions and user_subscriptions[user_id]['expiry'] > datetime.now():
        base = SUBSCRIBED_ZIP_LIMIT
    else: base = FREE_ZIP_LIMIT
    return base + _user_boost(user_id)['zip']

def get_user_zip_projects(user_id):
    """ZIP projects of a user, oldest first: [(project_name, uploaded_at_timestamp)]"""
    names = {fn.split('/', 1)[0] for fn, _ in user_files.get(user_id, []) if '/' in fn}
    with DB_LOCK:
        conn = _db_connect()
        try:
            times = dict(conn.execute('SELECT project, uploaded_at FROM zip_projects WHERE user_id = ?',
                                      (user_id,)).fetchall())
        except sqlite3.Error as e:
            logger.error(f"SQLite error reading zip projects for {user_id}: {e}")
            times = {}
        finally:
            conn.close()
    result = []
    for name in names:
        ts = times.get(name)
        if ts is None:  # ZIP uploaded before this feature: use the folder's ctime
            path = os.path.join(UPLOAD_BOTS_DIR, str(user_id), name)
            ts = os.path.getctime(path) if os.path.exists(path) else 0
        result.append((name, ts))
    return sorted(result, key=lambda x: x[1])

def save_zip_project_db(user_id, project):
    with DB_LOCK:
        conn = _db_connect()
        try:
            conn.execute('INSERT OR REPLACE INTO zip_projects (user_id, project, uploaded_at) VALUES (?, ?, ?)',
                         (user_id, project, time.time()))
            conn.commit()
        except sqlite3.Error as e:
            logger.error(f"SQLite error saving zip project '{project}' for {user_id}: {e}")
        finally:
            conn.close()

def remove_zip_project_db(user_id, project):
    with DB_LOCK:
        conn = _db_connect()
        try:
            conn.execute('DELETE FROM zip_projects WHERE user_id = ? AND project = ?', (user_id, project))
            conn.commit()
        except sqlite3.Error as e:
            logger.error(f"SQLite error removing zip project '{project}' for {user_id}: {e}")
        finally:
            conn.close()

def zip_usage_text(user_id):
    limit = get_user_zip_limit(user_id)
    return f"{len(get_user_zip_projects(user_id))} / {'Unlimited' if limit == float('inf') else limit}"

def _zip_project_name(file_name_zip):
    # Each ZIP gets its own project folder, named after the ZIP
    return re.sub(r'[^A-Za-z0-9_-]', '_', os.path.splitext(file_name_zip)[0])[:40] or 'project'

def _zip_projects_to_evict(user_id, project):
    """Which old ZIP projects must be removed to save a new one (oldest first)."""
    existing = [name for name, _ in get_user_zip_projects(user_id)]
    if project in existing:   # a ZIP with the same name is being replaced, so no new slot is needed
        return []
    limit = get_user_zip_limit(user_id)
    if limit == float('inf'):
        return []
    excess = len(existing) - int(limit) + 1
    return existing[:excess] if excess > 0 else []

def delete_zip_project(user_id, project):
    """Fully delete one ZIP project: stop running scripts, DB records and the project folder."""
    prefix = project + '/'
    for fn, _ in list(user_files.get(user_id, [])):
        if not fn.startswith(prefix):
            continue
        key = f"{user_id}_{fn}"
        info = bot_scripts.pop(key, None)
        if info:
            try:
                kill_process_tree(info)
            except Exception as e:
                logger.error(f"Error stopping {key} while deleting zip: {e}")
        launch_info.pop(key, None)
        console_main_keys.discard(key)
        remove_user_file_db(user_id, fn)
    project_dir = os.path.join(UPLOAD_BOTS_DIR, str(user_id), project)
    if os.path.isdir(project_dir):
        shutil.rmtree(project_dir, ignore_errors=True)
    remove_zip_project_db(user_id, project)
    backup.purge_from_backups(user_id, projects=[project])
    logger.info(f"[ZIP-LIMIT] Deleted zip project '{project}' of user {user_id}")

def has_unlimited_storage(user_id):
    """No storage limit for Owner, admins and VIP users"""
    return user_id == OWNER_ID or user_id in admin_ids or user_id in vip_users

# --- Launch guards (keep the VPS alive under load) ---
# Defaults are tuned for a small VPS. Override in .env:
#   MAX_RUNNING_TOTAL=25, MAX_RUNNING_PER_USER=3, HOST_MEM_LIMIT_PERCENT=88
def _env_int(name, default):
    try:
        return int(os.getenv(name, str(default)))
    except ValueError:
        return default

MAX_RUNNING_TOTAL = max(1, _env_int('MAX_RUNNING_TOTAL', 25))
MAX_RUNNING_PER_USER = max(1, _env_int('MAX_RUNNING_PER_USER', 3))
HOST_MEM_LIMIT_PERCENT = min(99, max(50, _env_int('HOST_MEM_LIMIT_PERCENT', 88)))

def _cgroup_memory():
    """(usage_bytes, limit_bytes) of this container, or None if unavailable."""
    pairs = [
        (os.path.join('/sys/fs/cgroup', 'memory.max'), os.path.join('/sys/fs/cgroup', 'memory.current')),
        (os.path.join('/sys/fs/cgroup', 'memory', 'memory.limit_in_bytes'),
         os.path.join('/sys/fs/cgroup', 'memory', 'memory.usage_in_bytes')),
    ]
    for limit_path, usage_path in pairs:
        try:
            with open(limit_path) as f:
                limit = int(f.read().strip())
            if limit <= 0 or limit >= (1 << 62):
                continue
            with open(usage_path) as f:
                usage = int(f.read().strip())
            return usage, limit
        except Exception:
            continue
    return None

def _cgroup_memory_percent(base='/sys/fs/cgroup'):
    """Memory usage % of this container's cgroup limit, or None if unavailable.

    Matters on Railway/containers: /proc/meminfo (and psutil) report the HOST's
    RAM (e.g. 184/322 GB), while the kernel OOM-kills at the container limit.
    """
    pairs = [
        (os.path.join(base, 'memory.max'), os.path.join(base, 'memory.current')),
        (os.path.join(base, 'memory', 'memory.limit_in_bytes'),
         os.path.join(base, 'memory', 'memory.usage_in_bytes')),
    ]
    for limit_path, usage_path in pairs:
        try:
            with open(limit_path) as f:
                limit = int(f.read().strip())
            if limit <= 0 or limit >= (1 << 62):   # 'max' / unlimited sentinel
                continue
            with open(usage_path) as f:
                usage = int(f.read().strip())
            return usage * 100.0 / limit
        except Exception:
            continue
    return None

def _host_memory_percent():
    pct = _cgroup_memory_percent()
    if pct is not None:
        return pct
    try:
        return psutil.virtual_memory().percent
    except Exception:
        return 0.0

def _running_counts():
    """(total_alive, {owner_id: alive}) based on tracked child processes."""
    counts = {}
    total = 0
    for info in list(bot_scripts.values()):
        proc = info.get('process') if isinstance(info, dict) else None
        if proc is None:
            continue
        try:
            alive = proc.poll() is None
        except Exception:
            alive = False
        if alive:
            total += 1
            owner = info.get('script_owner_id')
            if owner is not None:
                counts[owner] = counts.get(owner, 0) + 1
    return total, counts

def _launch_block_reason(script_owner_id, script_key):
    """None = OK to launch. Otherwise a user-facing reason. Prevents OOM storms.

    Note: an already-running identical file is NOT a block anymore - the same
    file (or same-named file in another folder) can run as instance #2, #3...
    (see _find_free_instance). Total/per-user caps still count instances.
    """
    mem = _host_memory_percent()
    if mem >= HOST_MEM_LIMIT_PERCENT:
        logger.warning(f"[GUARD] Launch blocked: host RAM {mem:.0f}% >= {HOST_MEM_LIMIT_PERCENT}%")
        return (f"Server is busy right now (memory {mem:.0f}%). "
                "Please try again in a few minutes.")
    total, counts = _running_counts()
    if total >= MAX_RUNNING_TOTAL:
        logger.warning(f"[GUARD] Launch blocked: {total} scripts running (cap {MAX_RUNNING_TOTAL})")
        return (f"Server script limit reached ({total}/{MAX_RUNNING_TOTAL} running). "
                "Please try again later.")
    if script_owner_id != OWNER_ID:
        _per_user_cap = MAX_RUNNING_PER_USER + _user_boost(script_owner_id)['running']
        if counts.get(script_owner_id, 0) >= _per_user_cap:
            return (f"You already have {_per_user_cap} scripts running. "
                    "Stop one first, or buy a 🤖 running boost from the admin.")
    return None

def _key_file_name(script_key):
    # script_key is "<owner_id>_<file_name>"; file names may contain underscores.
    return script_key.split('_', 1)[1] if '_' in script_key else script_key

# --- Multi-instance identity: same file/folder can run more than once ---
# Instance 1 keeps the legacy key "<owner>_<file>"; instance n>1 uses
# "<owner>_<file>#<n>". Display names in callbacks carry the #n suffix so
# Stop/Restart/Logs/Console buttons target the right process, while DB
# lookups always use the base (folder-qualified) file name.
_INST_RE = re.compile(r'#(\d+)$')

def _inst_number(name):
    m = _INST_RE.search(name or '')
    return int(m.group(1)) if m else 1

def _base_file_name(name):
    return _INST_RE.sub('', name or '')

def _instance_key(owner_id, base_file, n=1):
    return f"{owner_id}_{base_file}" if n == 1 else f"{owner_id}_{base_file}#{n}"

def _proc_alive(info):
    proc = info.get('process') if isinstance(info, dict) else None
    if proc is None:
        return False
    try:
        return proc.poll() is None
    except Exception:
        return False

def _find_free_instance(owner_id, base_file):
    """Return (instance_key, n) for the lowest free slot of this file."""
    n = 1
    while True:
        key = _instance_key(owner_id, base_file, n)
        info = bot_scripts.get(key)
        if info is None or not _proc_alive(info):
            return key, n
        n += 1

def _running_instance_keys(owner_id, base_file):
    keys = []
    for n in range(1, 20):
        key = _instance_key(owner_id, base_file, n)
        info = bot_scripts.get(key)
        if info is not None and _proc_alive(info):
            keys.append(key)
    return keys

def _kill_instance_key(key):
    info = bot_scripts.pop(key, None)
    launch_info.pop(key, None)
    if info:
        kill_process_tree(info)
        return 1
    return 0

def _kill_all_instances(owner_id, base_file):
    killed = 0
    for key in _running_instance_keys(owner_id, base_file):
        killed += _kill_instance_key(key)
    # also drop dead entries for this file
    for n in range(1, 20):
        key = _instance_key(owner_id, base_file, n)
        if key in bot_scripts:
            _kill_instance_key(key)
    return killed

def _log_path_for(user_folder, display_name):
    """Log path matching run_script naming: <stem>.log / <stem>_inst<n>.log"""
    n = _inst_number(display_name)
    stem = os.path.splitext(_base_file_name(display_name))[0]
    return os.path.join(user_folder, f"{stem}.log" if n == 1 else f"{stem}_inst{n}.log")

def set_script_restart_hour(uid, base_file, hour):
    """Persist daily restart hour (None = off) for one folder-qualified file."""
    key = (uid, base_file)
    with DB_LOCK:
        conn = _db_connect()
        try:
            if hour is None:
                conn.execute('DELETE FROM script_schedules WHERE user_id=? AND file_name=?', (uid, base_file))
                script_restart_hours.pop(key, None)
            else:
                conn.execute('INSERT OR REPLACE INTO script_schedules (user_id, file_name, restart_hour) VALUES (?, ?, ?)',
                             (uid, base_file, int(hour)))
                script_restart_hours[key] = int(hour)
            conn.commit()
        finally:
            conn.close()

_BOOST_DEFAULTS = {'storage_mb': 0, 'running': 0, 'zip': 0, 'autoheal': 0}

def _user_boost(uid):
    return {**_BOOST_DEFAULTS, **(user_boosts_mem.get(uid) or {})}

def _effective_storage_limit(uid):
    return FREE_STORAGE_LIMIT + _user_boost(uid)['storage_mb'] * 1024 * 1024

def _boost_lines(uid):
    b = _user_boost(uid)
    lines = []
    if b['storage_mb']:
        lines.append(f"💾 +{b['storage_mb']} MB storage")
    if b['running']:
        lines.append(f"🤖 +{b['running']} running script(s)")
    if b['zip']:
        lines.append(f"📦 +{b['zip']} ZIP project(s)")
    if b['autoheal']:
        lines.append("🔄 Unlimited auto-restart")
    return lines

def apply_user_boost(uid, kind, amount, by_admin):
    """Grant a paid boost pack. kind: storage_mb|running|zip|autoheal. Returns new boosts."""
    amount = int(amount)
    with DB_LOCK:
        conn = _db_connect()
        try:
            row = conn.execute('SELECT storage_mb, extra_running, extra_zip, autoheal_unlimited FROM user_boosts WHERE user_id=?', (uid,)).fetchone()
            cur = {'storage_mb': row[0] if row else 0, 'running': row[1] if row else 0,
                   'zip': row[2] if row else 0, 'autoheal': row[3] if row else 0}
            if kind == 'storage_mb':
                cur['storage_mb'] += amount
            elif kind == 'running':
                cur['running'] += amount
            elif kind == 'zip':
                cur['zip'] += amount
            elif kind == 'autoheal':
                cur['autoheal'] = 1
            conn.execute('''INSERT INTO user_boosts (user_id, storage_mb, extra_running, extra_zip, autoheal_unlimited, updated_at, updated_by)
                VALUES (?, ?, ?, ?, ?, ?, ?)
                ON CONFLICT(user_id) DO UPDATE SET storage_mb=excluded.storage_mb,
                  extra_running=excluded.extra_running, extra_zip=excluded.extra_zip,
                  autoheal_unlimited=excluded.autoheal_unlimited,
                  updated_at=excluded.updated_at, updated_by=excluded.updated_by''',
                (uid, cur['storage_mb'], cur['running'], cur['zip'], cur['autoheal'], datetime.now().isoformat(), by_admin))
            conn.commit()
            user_boosts_mem[uid] = cur
            logger.info(f"[BOOST] user {uid} +{kind}={amount} by admin {by_admin} -> {cur}")
            return cur
        finally:
            conn.close()

def clear_user_boosts(uid, by_admin):
    with DB_LOCK:
        conn = _db_connect()
        try:
            conn.execute('DELETE FROM user_boosts WHERE user_id=?', (uid,))
            conn.commit()
        finally:
            conn.close()
    user_boosts_mem.pop(uid, None)
    logger.info(f"[BOOST] cleared all boosts of user {uid} by admin {by_admin}")

_sched_last_fired = {}

def _script_schedule_pass(now=None):
    """One scheduler tick: restart due scripts at their configured hour (once/day each)."""
    now = now or datetime.now()
    day = now.strftime('%Y-%m-%d')
    for (uid, fn), hour in list(script_restart_hours.items()):
        if hour != now.hour:
            continue
        skey = (uid, fn)
        if _sched_last_fired.get(skey) == day:
            continue
        _sched_last_fired[skey] = day
        keys = _running_instance_keys(uid, fn)
        if not keys:
            continue
        count = len(keys)
        for k in keys:
            _kill_instance_key(k)
        time.sleep(FAST_RESTART_GAP)
        ftype = next((t for f, t in user_files.get(uid, []) if f == fn), 'py' if fn.lower().endswith('.py') else 'js')
        path = os.path.join(get_user_folder(uid), fn)
        if not os.path.exists(path):
            continue
        target = run_script if ftype == 'py' else run_js_script
        for _ in range(count):
            threading.Thread(target=target, args=(path, uid, get_user_folder(uid), fn, None), daemon=True).start()
            time.sleep(FAST_LAUNCH_GAP)
        logger.info(f"[SCHEDULE] daily restart fired for {uid}_{fn} x{count} at {hour:02d}:00")

def script_schedule_loop():
    while True:
        try:
            _script_schedule_pass()
        except Exception as e:
            logger.error(f"[SCHEDULE] loop error: {e}", exc_info=True)
        time.sleep(30)

_expiry_reminded = set()

def _expiry_reminder_pass():
    """One tick: warn VIP/Premium users at 3/2/1/0 days left (once per day-value)."""
    now = datetime.now()
    checks = []
    for uid, exp in list(vip_expiry.items()):
        if exp:
            checks.append((uid, 'VIP', exp))
    for uid, data in list(user_subscriptions.items()):
        exp = (data or {}).get('expiry')
        if exp:
            checks.append((uid, 'Premium', exp))
    for uid, kind, exp in checks:
        try:
            days = (exp - now).days
        except Exception:
            continue
        if not (0 <= days <= 3):
            continue
        marker = (kind, uid, exp.isoformat(), days)
        if marker in _expiry_reminded:
            continue
        _expiry_reminded.add(marker)
        when = "today" if days == 0 else f"in {days} day(s)"
        text = (f"{header('EXPIRY REMINDER', '⏳')}\n\n"
                f"⚠️ Your *{kind}* plan expires *{when}* ({exp.strftime('%d %b %Y')}).\n"
                f"💎 Renew via 💎 VIP Price to keep unlimited storage & priority slots.")
        try:
            bot.send_message(uid, text, parse_mode='Markdown', keep=True, message_effect_id=EFFECT_HEART)
            logger.info(f"[EXPIRY] reminded {uid} ({kind}, {days}d left)")
        except Exception as e:
            logger.debug(f"[EXPIRY] remind {uid} failed: {e}")

def expiry_reminder_loop():
    while True:
        try:
            _expiry_reminder_pass()
        except Exception as e:
            logger.error(f"[EXPIRY] loop error: {e}", exc_info=True)
        time.sleep(1800)

def get_folder_size(folder, exclude=None):
    """Total size (bytes) of all files inside the folder, including subfolders.

    Cached for 30s: the storage monitor and welcome loop call this constantly,
    and walking a tree with node_modules thousands of times is a top VPS CPU sink.
    Pass exclude=... to bypass the cache (fresh exact measurement).
    """
    if not os.path.isdir(folder):
        return 0
    excl = {os.path.abspath(p) for p in (exclude or [])}
    cache_key = os.path.abspath(folder)
    now = time.time()
    if not excl:
        hit = _FOLDER_SIZE_CACHE.get(cache_key)
        if hit and now - hit[0] < _FOLDER_SIZE_TTL:
            return hit[1]
    total = 0
    for root, _, files in os.walk(folder):
        for fname in files:
            if fname.endswith('.log'):   # script logs not counted (they grew and caused auto-stops)
                continue
            fp = os.path.abspath(os.path.join(root, fname))
            if fp in excl:
                continue
            try:
                total += os.path.getsize(fp)
            except OSError:
                pass
    if not excl:
        _FOLDER_SIZE_CACHE[cache_key] = (now, total)
    return total

_FOLDER_SIZE_CACHE = {}
_FOLDER_SIZE_TTL = 30

def get_user_storage_used(user_id):
    """Total size of the user's folder: uploads, script logs, node_modules, everything."""
    return get_folder_size(os.path.join(UPLOAD_BOTS_DIR, str(user_id)))

def check_storage_quota(user_id, incoming_bytes, replace_path=None):
    """Returns (ok, used_bytes, limit_bytes). limit None = unlimited.
    replace_path: if this same file is being overwritten, its old size is not counted."""
    used = get_user_storage_used(user_id)
    if has_unlimited_storage(user_id):
        return True, used, None
    if replace_path and os.path.isfile(replace_path):
        try:
            used -= os.path.getsize(replace_path)
        except OSError:
            pass
    limit = _effective_storage_limit(user_id)
    ok = (used + incoming_bytes) <= limit
    return ok, used, limit

def format_storage_size(num_bytes):
    return f"{num_bytes / (1024 * 1024):.2f} MB"

def storage_display_text(user_id):
    used = format_storage_size(get_user_storage_used(user_id))
    if has_unlimited_storage(user_id):
        return f"{used} / Unlimited ♾️"
    return f"{used} / {format_storage_size(_effective_storage_limit(user_id))}"

def get_server_storage_text():
    """Host disk usage and total size of all user uploads, used in the startup report."""
    def _gb(n):
        return f"{n / (1024 ** 3):.2f} GB"
    try:
        total, used, free = shutil.disk_usage(BASE_DIR)
        disk_line = (f"💽 Server disk: {_gb(used)} used / {_gb(total)} total "
                     f"({_gb(free)} free)")
    except Exception as e:
        disk_line = f"💽 Server disk: unavailable ({e})"
    uploads_line = f"🗂️ All user uploads: {format_storage_size(get_folder_size(UPLOAD_BOTS_DIR))}"
    return disk_line, uploads_line

def storage_limit_message(used, limit, incoming):
    return (f"⚠️ Storage limit exceed!\n"
            f"📦 Your storage: {format_storage_size(used)} / {format_storage_size(limit)}\n"
            f"📁 This file's size: {format_storage_size(incoming)}\n\n"
            f"Delete old files (/checkfiles) or get VIP (💎 VIP Price).")

def _owner_from_folder(folder):
    try:
        return int(os.path.basename(os.path.normpath(folder)))
    except (TypeError, ValueError):
        return None

def storage_blocks_run(owner_id):
    """True if the owner's storage limit is exceeded, so the script will not start."""
    if owner_id is None or has_unlimited_storage(owner_id):
        return False
    return get_user_storage_used(owner_id) > _effective_storage_limit(owner_id)

def enforce_storage_limits():
    """Storage limits still apply while hosting: stops running scripts of owners who are over the limit."""
    owners = {}
    for key, info in list(bot_scripts.items()):
        owner = info.get('script_owner_id')
        if owner is not None:
            owners.setdefault(owner, []).append(key)
    for owner, keys in owners.items():
        if has_unlimited_storage(owner):
            continue
        used = get_user_storage_used(owner)
        if used <= _effective_storage_limit(owner):
            continue
        logger.warning(f"[STORAGE] {owner} used {used} bytes (> limit). Stopping {len(keys)} running script(s).")
        for key in keys:
            info = bot_scripts.get(key)
            if info:
                try:
                    kill_process_tree(info)
                except Exception as e:
                    logger.error(f"[STORAGE] kill failed for {key}: {e}")
            bot_scripts.pop(key, None)
            launch_info.pop(key, None)   # storage limit stop: self-heal must not restart it
        try:
            bot.send_message(owner,
                f"⚠️ Storage limit ({format_storage_size(_effective_storage_limit(owner))}) exceeded.\n"
                f"📦 Your storage: {format_storage_size(used)}\n"
                f"Your running script(s) have been stopped. Delete files (/checkfiles) "
                f"then start again, or get VIP (💎 VIP Price).")
        except Exception as e:
            logger.error(f"[STORAGE] notify failed for {owner}: {e}")

def storage_monitor_loop(interval=15):
    while True:
        try:
            enforce_storage_limits()
        except Exception as e:
            logger.error(f"[STORAGE] monitor error: {e}", exc_info=True)
        time.sleep(interval)

def _is_exact_running(script_owner_id, file_name):
    """Check one exact instance key (file_name may carry a #n suffix)."""
    script_key = f"{script_owner_id}_{file_name}"
    script_info = bot_scripts.get(script_key)
    if script_info and script_info.get('process'):
        try:
            proc = psutil.Process(script_info['process'].pid)
            is_running = proc.is_running() and proc.status() != psutil.STATUS_ZOMBIE
            if not is_running:
                logger.warning(f"Process {script_info['process'].pid} for {script_key} found in memory but not running/zombie. Cleaning up.")
                if 'log_file' in script_info and hasattr(script_info['log_file'], 'close') and not script_info['log_file'].closed:
                    try:
                        script_info['log_file'].close()
                    except Exception as log_e:
                        logger.error(f"Error closing log file during zombie cleanup {script_key}: {log_e}")
                if script_key in bot_scripts:
                    del bot_scripts[script_key]
            return is_running
        except psutil.NoSuchProcess:
            logger.warning(f"Process for {script_key} not found (NoSuchProcess). Cleaning up.")
            if 'log_file' in script_info and hasattr(script_info['log_file'], 'close') and not script_info['log_file'].closed:
                try:
                     script_info['log_file'].close()
                except Exception as log_e:
                     logger.error(f"Error closing log file during cleanup of non-existent process {script_key}: {log_e}")
            if script_key in bot_scripts:
                 del bot_scripts[script_key]
            return False
        except Exception as e:
            logger.error(f"Error checking process status for {script_key}: {e}", exc_info=True)
            return False
    return False

def is_bot_running(script_owner_id, file_name):
    """True if this exact instance runs - or, for a base file name, if ANY
    instance of it runs (status icons). Exact #n names check only that slot."""
    if _is_exact_running(script_owner_id, file_name):
        return True
    if '#' not in (file_name or ''):
        return bool(_running_instance_keys(script_owner_id, file_name))
    return False

def kill_process_tree(process_info):
    """Kill a process and all its children, ensuring log file is closed."""
    pid = None
    log_file_closed = False
    script_key = process_info.get('script_key', 'N/A') 

    try:
        if 'log_file' in process_info and hasattr(process_info['log_file'], 'close') and not process_info['log_file'].closed:
            try:
                process_info['log_file'].close()
                log_file_closed = True
                logger.info(f"Closed log file for {script_key} (PID: {process_info.get('process', {}).get('pid', 'N/A')})")
            except Exception as log_e:
                logger.error(f"Error closing log file during kill for {script_key}: {log_e}")

        process = process_info.get('process')
        if process and hasattr(process, 'pid'):
           pid = process.pid
           if pid: 
                try:
                    parent = psutil.Process(pid)
                    children = parent.children(recursive=True)
                    logger.info(f"Attempting to kill process tree for {script_key} (PID: {pid}, Children: {[c.pid for c in children]})")

                    for child in children:
                        try:
                            child.terminate()
                            logger.info(f"Terminated child process {child.pid} for {script_key}")
                        except psutil.NoSuchProcess:
                            logger.warning(f"Child process {child.pid} for {script_key} already gone.")
                        except Exception as e:
                            logger.error(f"Error terminating child {child.pid} for {script_key}: {e}. Trying kill...")
                            try: child.kill(); logger.info(f"Killed child process {child.pid} for {script_key}")
                            except Exception as e2: logger.error(f"Failed to kill child {child.pid} for {script_key}: {e2}")

                    gone, alive = psutil.wait_procs(children, timeout=1)
                    for p in alive:
                        logger.warning(f"Child process {p.pid} for {script_key} still alive. Killing.")
                        try: p.kill()
                        except Exception as e: logger.error(f"Failed to kill child {p.pid} for {script_key} after wait: {e}")

                    try:
                        parent.terminate()
                        logger.info(f"Terminated parent process {pid} for {script_key}")
                        try: parent.wait(timeout=1)
                        except psutil.TimeoutExpired:
                            logger.warning(f"Parent process {pid} for {script_key} did not terminate. Killing.")
                            parent.kill()
                            logger.info(f"Killed parent process {pid} for {script_key}")
                    except psutil.NoSuchProcess:
                        logger.warning(f"Parent process {pid} for {script_key} already gone.")
                    except Exception as e:
                        logger.error(f"Error terminating parent {pid} for {script_key}: {e}. Trying kill...")
                        try: parent.kill(); logger.info(f"Killed parent process {pid} for {script_key}")
                        except Exception as e2: logger.error(f"Failed to kill parent {pid} for {script_key}: {e2}")

                except psutil.NoSuchProcess:
                    logger.warning(f"Process {pid or 'N/A'} for {script_key} not found during kill. Already terminated?")
           else: logger.error(f"Process PID is None for {script_key}.")
        elif log_file_closed: logger.warning(f"Process object missing for {script_key}, but log file closed.")
        else: logger.error(f"Process object missing for {script_key}, and no log file. Cannot kill.")
    except (psutil.AccessDenied, PermissionError) as e:
        # Android/Termux may restrict /proc access. Fall back to the Popen handle,
        # which can still terminate the direct child without inspecting /proc.
        logger.warning(f"Process-tree inspection unavailable on this device for {script_key}: {e}. Falling back to direct process termination.")
        try:
            process = process_info.get('process')
            if process and process.poll() is None:
                process.terminate()
                try:
                    process.wait(timeout=2)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait(timeout=2)
                logger.info(f"Terminated direct process for {script_key} using subprocess fallback.")
        except Exception as fallback_error:
            logger.error(f"Fallback termination failed for {script_key}: {fallback_error}", exc_info=True)
    except Exception as e:
        logger.error(f"❌ Unexpected error killing process tree for PID {pid or 'N/A'} ({script_key}): {e}", exc_info=True)
        try:
            process = process_info.get('process')
            if process and process.poll() is None:
                process.terminate()
                try:
                    process.wait(timeout=2)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait(timeout=2)
        except Exception as fallback_error:
            logger.error(f"Fallback termination failed for {script_key}: {fallback_error}", exc_info=True)

# --- Map Telegram import names to actual PyPI package names ---
TELEGRAM_MODULES = {
    # Main Bot Frameworks
    'telebot': 'pyTelegramBotAPI',
    'telegram': 'python-telegram-bot',
    'python_telegram_bot': 'python-telegram-bot',
    'aiogram': 'aiogram',
    'pyrogram': 'pyrogram',
    'telethon': 'telethon',
    'telethon.sync': 'telethon', # Handle specific imports
    'from telethon.sync import telegramclient': 'telethon', # Example

    # Additional Libraries (add more specific mappings if import name differs)
    'telepot': 'telepot',
    'pytg': 'pytg',
    'tgcrypto': 'tgcrypto',
    'telegram_upload': 'telegram-upload',
    'telegram_send': 'telegram-send',
    'telegram_text': 'telegram-text',

    # MTProto & Low-Level
    'mtproto': 'telegram-mtproto', # Example, check actual package name
    'tl': 'telethon',  # Part of Telethon, install 'telethon'

    # Utilities & Helpers (examples, verify package names)
    'telegram_utils': 'telegram-utils',
    'telegram_logger': 'telegram-logger',
    'telegram_handlers': 'python-telegram-handlers',

    # Database Integrations (examples)
    'telegram_redis': 'telegram-redis',
    'telegram_sqlalchemy': 'telegram-sqlalchemy',

    # Payment & E-commerce (examples)
    'telegram_payment': 'telegram-payment',
    'telegram_shop': 'telegram-shop-sdk',

    # Testing & Debugging (examples)
    'pytest_telegram': 'pytest-telegram',
    'telegram_debug': 'telegram-debug',

    # Scraping & Analytics (examples)
    'telegram_scraper': 'telegram-scraper',
    'telegram_analytics': 'telegram-analytics',

    # NLP & AI (examples)
    'telegram_nlp': 'telegram-nlp-toogit',
    'telegram_ai': 'telegram-ai', # Assuming this exists

    # Web & API Integration (examples)
    'telegram_api': 'telegram-api-client',
    'telegram_web': 'telegram-web-integration',

    # Gaming & Interactive (examples)
    'telegram_games': 'telegram-games',
    'telegram_quiz': 'telegram-quiz-bot',

    # File & Media Handling (examples)
    'telegram_ffmpeg': 'telegram-ffmpeg',
    'telegram_media': 'telegram-media-utils',

    # Security & Encryption (examples)
    'telegram_2fa': 'telegram-twofa',
    'telegram_crypto': 'telegram-crypto-bot',

    # Localization & i18n (examples)
    'telegram_i18n': 'telegram-i18n',
    'telegram_translate': 'telegram-translate',

    # Common non-telegram examples
    'bs4': 'beautifulsoup4',
    'requests': 'requests',
    'pillow': 'Pillow', # Note the capitalization difference
    'cv2': 'opencv-python', # Common import name for OpenCV
    'yaml': 'PyYAML',
    'dotenv': 'python-dotenv',
    'dateutil': 'python-dateutil',
    'pandas': 'pandas',
    'numpy': 'numpy',
    'flask': 'Flask',
    'django': 'Django',
    'sqlalchemy': 'SQLAlchemy',
    'asyncio': None, # Core module, should not be installed
    'json': None,    # Core module
    'datetime': None,# Core module
    'os': None,      # Core module
    'sys': None,     # Core module
    're': None,      # Core module
    'time': None,    # Core module
    'math': None,    # Core module
    'random': None,  # Core module
    'logging': None, # Core module
    'threading': None,# Core module
    'subprocess':None,# Core module
    'zipfile':None,  # Core module
    'tempfile':None, # Core module
    'shutil':None,   # Core module
    'sqlite3':None,  # Core module
    'psutil': 'psutil',
    'atexit': None   # Core module
}

# --- Manual Modules Installation System ---
def save_install_log(user_id, module_name, package_name, status, log):
    """Save installation log to database"""
    with DB_LOCK:
        conn = _db_connect()
        c = conn.cursor()
        try:
            install_date = datetime.now().isoformat()
            c.execute('INSERT INTO install_logs (user_id, module_name, package_name, status, log, install_date) VALUES (?, ?, ?, ?, ?, ?)',
                      (user_id, module_name, package_name, status, log, install_date))
            conn.commit()
            logger.info(f"Saved install log for user {user_id}: {module_name} - {status}")
        except sqlite3.Error as e:
            logger.error(f"❌ SQLite error saving install log: {e}")
        except Exception as e:
            logger.error(f"❌ Unexpected error saving install log: {e}", exc_info=True)
        finally:
            conn.close()

def attempt_install_pip(module_name, message, manual_request=False):
    """Install Python package via pip"""
    package_name = TELEGRAM_MODULES.get(module_name.lower(), module_name) 
    if package_name is None: 
        logger.info(f"Module '{module_name}' is core. Skipping pip install.")
        return False, "Core module - no installation needed"
    
    try:
        if manual_request:
            bot.reply_to(message, f"🔄 Manual installation requested for `{module_name}` -> `{package_name}`...", parse_mode='Markdown')
        else:
            bot.reply_to(message, f"🐍 Module `{module_name}` not found. Installing `{package_name}`...", parse_mode='Markdown')
        
        command = [sys.executable, '-m', 'pip', 'install', package_name]
        logger.info(f"Running install: {' '.join(command)}")
        result = subprocess.run(command, capture_output=True, text=True, check=False, encoding='utf-8', errors='ignore')
        
        if result.returncode == 0:
            log_msg = f"Installed {package_name}. Output:\n{result.stdout}"
            logger.info(log_msg)
            success_msg = f"✅ Package `{package_name}` (for `{module_name}`) installed successfully."
            bot.reply_to(message, success_msg, parse_mode='Markdown')
            save_install_log(message.from_user.id, module_name, package_name, "success", log_msg)
            return True, log_msg
        else:
            error_msg = f"❌ Failed to install `{package_name}` for `{module_name}`.\nLog:\n```\n{result.stderr or result.stdout}\n```"
            logger.error(error_msg)
            if len(error_msg) > 4000: error_msg = error_msg[:4000] + "\n... (Log truncated)"
            bot.reply_to(message, error_msg, parse_mode='Markdown')
            save_install_log(message.from_user.id, module_name, package_name, "failed", error_msg)
            return False, error_msg
    except Exception as e:
        error_msg = f"❌ Error installing `{package_name}`: {str(e)}"
        logger.error(error_msg, exc_info=True)
        bot.reply_to(message, error_msg)
        save_install_log(message.from_user.id, module_name, package_name, "error", error_msg)
        return False, error_msg

def attempt_install_npm(module_name, user_folder, message, manual_request=False):
    """Install Node package via npm"""
    try:
        if manual_request:
            bot.reply_to(message, f"🔄 Manual Node package installation requested for `{module_name}`...", parse_mode='Markdown')
        else:
            bot.reply_to(message, f"🟠 Node package `{module_name}` not found. Installing locally...", parse_mode='Markdown')
        
        command = ['npm', 'install', module_name]
        logger.info(f"Running npm install: {' '.join(command)} in {user_folder}")
        result = subprocess.run(command, capture_output=True, text=True, check=False, cwd=user_folder, encoding='utf-8', errors='ignore')
        
        if result.returncode == 0:
            log_msg = f"Installed {module_name}. Output:\n{result.stdout}"
            logger.info(log_msg)
            _owner = _owner_from_folder(user_folder)
            if _owner is not None:
                _ok, _used, _limit = check_storage_quota(_owner, 0)
                if not _ok:
                    subprocess.run(['npm', 'uninstall', module_name], cwd=user_folder, capture_output=True, text=True, check=False)
                    rb_msg = (f"❌ Storage limit exceeded! '{module_name}' install was rolled back.\n"
                              f"📦 Used: {format_storage_size(_used)} / {format_storage_size(_limit)}")
                    bot.reply_to(message, rb_msg)
                    save_install_log(message.from_user.id, module_name, module_name, "failed", rb_msg)
                    return False, rb_msg
            success_msg = f"✅ Node package `{module_name}` installed locally."
            bot.reply_to(message, success_msg, parse_mode='Markdown')
            save_install_log(message.from_user.id, module_name, module_name, "success", log_msg)
            return True, log_msg
        else:
            error_msg = f"❌ Failed to install Node package `{module_name}`.\nLog:\n```\n{result.stderr or result.stdout}\n```"
            logger.error(error_msg)
            if len(error_msg) > 4000: error_msg = error_msg[:4000] + "\n... (Log truncated)"
            bot.reply_to(message, error_msg, parse_mode='Markdown')
            save_install_log(message.from_user.id, module_name, module_name, "failed", error_msg)
            return False, error_msg
    except FileNotFoundError:
         error_msg = "❌ Error: 'npm' not found. Ensure Node.js/npm are installed and in PATH."
         logger.error(error_msg)
         bot.reply_to(message, error_msg)
         save_install_log(message.from_user.id, module_name, module_name, "error", error_msg)
         return False, error_msg
    except Exception as e:
        error_msg = f"❌ Error installing Node package `{module_name}`: {str(e)}"
        logger.error(error_msg, exc_info=True)
        bot.reply_to(message, error_msg)
        save_install_log(message.from_user.id, module_name, module_name, "error", error_msg)
        return False, error_msg

def manual_install_module_init(message):
    """Initialize manual module installation"""
    user_id = message.from_user.id
    
    if is_user_banned(user_id):
        bot.reply_to(message, "❌ You are banned from using this bot.")
        return
    
    # Check mandatory subscription first
    is_subscribed, not_joined = check_mandatory_subscription(user_id)
    if not is_subscribed and user_id not in admin_ids:
        subscription_message, markup = create_subscription_check_message(not_joined)
        bot.reply_to(message, subscription_message, reply_markup=markup, parse_mode='Markdown')
        return
    
    if bot_locked and user_id not in admin_ids:
        bot.reply_to(message, "⚠️ Bot locked by admin. Try later.")
        return
    
    msg = bot.reply_to(message, "📦 Send module name to install (e.g., `requests` or `pillow`)\nFor Node.js: `npm:module_name`\n/cancel to cancel")
    bot.register_next_step_handler(msg, process_manual_install_module)

def process_manual_install_module(message):
    """Process manual module installation"""
    user_id = message.from_user.id
    
    if is_user_banned(user_id):
        bot.reply_to(message, "❌ You are banned from using this bot.")
        return
    
    if message.text.lower() == '/cancel':
        bot.reply_to(message, "❌ Installation cancelled.")
        return
    
    module_name = message.text.strip()
    
    # Check if it's a Node.js module
    if module_name.lower().startswith('npm:'):
        module_name = module_name[4:].strip()
        user_folder = get_user_folder(user_id)
        success, log = attempt_install_npm(module_name, user_folder, message, manual_request=True)
    else:
        # Python module
        success, log = attempt_install_pip(module_name, message, manual_request=True)
    
    if success:
        logger.info(f"User {user_id} manually installed module: {module_name}")

# --- Database Operations ---
def save_user_file(user_id, file_name, file_type='py'):
    with DB_LOCK:
        conn = _db_connect()
        c = conn.cursor()
        try:
            c.execute('INSERT OR REPLACE INTO user_files (user_id, file_name, file_type) VALUES (?, ?, ?)',
                      (user_id, file_name, file_type))
            conn.commit()
            if user_id not in user_files: user_files[user_id] = []
            user_files[user_id] = [(fn, ft) for fn, ft in user_files[user_id] if fn != file_name]
            user_files[user_id].append((file_name, file_type))
            logger.info(f"Saved file '{file_name}' ({file_type}) for user {user_id}")
        except sqlite3.Error as e: logger.error(f"❌ SQLite error saving file for user {user_id}, {file_name}: {e}")
        except Exception as e: logger.error(f"❌ Unexpected error saving file for {user_id}, {file_name}: {e}", exc_info=True)
        finally: conn.close()

def remove_user_file_db(user_id, file_name):
    with DB_LOCK:
        conn = _db_connect()
        c = conn.cursor()
        try:
            c.execute('DELETE FROM user_files WHERE user_id = ? AND file_name = ?', (user_id, file_name))
            conn.commit()
            if user_id in user_files:
                user_files[user_id] = [f for f in user_files[user_id] if f[0] != file_name]
                if not user_files[user_id]: del user_files[user_id]
            logger.info(f"Removed file '{file_name}' for user {user_id} from DB")
        except sqlite3.Error as e: logger.error(f"❌ SQLite error removing file for {user_id}, {file_name}: {e}")
        except Exception as e: logger.error(f"❌ Unexpected error removing file for {user_id}, {file_name}: {e}", exc_info=True)
        finally: conn.close()

def add_active_user(user_id):
    active_users.add(user_id) 
    with DB_LOCK:
        conn = _db_connect()
        c = conn.cursor()
        try:
            join_date = datetime.now().isoformat()
            c.execute('INSERT OR REPLACE INTO active_users (user_id, join_date, last_seen) VALUES (?, ?, ?)', 
                      (user_id, join_date, join_date))
            conn.commit()
            logger.info(f"Added/Updated active user {user_id} in DB")
        except sqlite3.Error as e: logger.error(f"❌ SQLite error adding active user {user_id}: {e}")
        except Exception as e: logger.error(f"❌ Unexpected error adding active user {user_id}: {e}", exc_info=True)
        finally: conn.close()

def save_user_profile(from_user):
    """Persist Telegram profile (name/username/language) + last_seen. Called on every /start."""
    if from_user is None or getattr(from_user, 'id', None) is None:
        return
    uid = from_user.id
    now = datetime.now().isoformat()
    first = getattr(from_user, 'first_name', None) or ''
    last = getattr(from_user, 'last_name', None) or ''
    username = getattr(from_user, 'username', None) or None
    lang = getattr(from_user, 'language_code', None) or None
    user_profiles_mem[uid] = {'first_name': first, 'last_name': last, 'username': username,
                              'language_code': lang,
                              'joined_at': (user_profiles_mem.get(uid) or {}).get('joined_at') or now,
                              'last_seen_at': now}
    with DB_LOCK:
        conn = _db_connect()
        try:
            conn.execute('''INSERT INTO user_profiles
                (user_id, first_name, last_name, username, language_code, joined_at, last_seen_at)
                VALUES (?, ?, ?, ?, ?, ?, ?)
                ON CONFLICT(user_id) DO UPDATE SET
                  first_name=excluded.first_name, last_name=excluded.last_name,
                  username=excluded.username, language_code=excluded.language_code,
                  last_seen_at=excluded.last_seen_at''',
                (uid, first, last, username, lang, now, now))
            conn.commit()
        except Exception as e:
            logger.error(f"Error saving user profile {uid}: {e}", exc_info=True)
        finally:
            conn.close()

def _get_user_profile(uid):
    prof = user_profiles_mem.get(uid)
    if prof:
        return prof
    try:
        conn = _db_connect()
        try:
            row = conn.execute('SELECT first_name, last_name, username, language_code, joined_at, last_seen_at FROM user_profiles WHERE user_id=?', (uid,)).fetchone()
        finally:
            conn.close()
        if row:
            prof = {'first_name': row[0], 'last_name': row[1], 'username': row[2],
                    'language_code': row[3], 'joined_at': row[4], 'last_seen_at': row[5]}
            user_profiles_mem[uid] = prof
            return prof
    except Exception:
        pass
    return None

def _profile_name(uid):
    prof = _get_user_profile(uid)
    if not prof:
        return None
    return _md_safe(f"{prof.get('first_name') or ''} {prof.get('last_name') or ''}".strip()) or None

def _profile_username(uid):
    prof = _get_user_profile(uid)
    return f"@{prof['username']}" if prof and prof.get('username') else None

def save_subscription(user_id, expiry):
    with DB_LOCK:
        conn = _db_connect()
        c = conn.cursor()
        try:
            expiry_str = expiry.isoformat()
            c.execute('INSERT OR REPLACE INTO subscriptions (user_id, expiry) VALUES (?, ?)', (user_id, expiry_str))
            conn.commit()
            user_subscriptions[user_id] = {'expiry': expiry}
            logger.info(f"Saved subscription for {user_id}, expiry {expiry_str}")
        except sqlite3.Error as e: logger.error(f"❌ SQLite error saving subscription for {user_id}: {e}")
        except Exception as e: logger.error(f"❌ Unexpected error saving subscription for {user_id}: {e}", exc_info=True)
        finally: conn.close()

def remove_subscription_db(user_id):
    with DB_LOCK:
        conn = _db_connect()
        c = conn.cursor()
        try:
            c.execute('DELETE FROM subscriptions WHERE user_id = ?', (user_id,))
            conn.commit()
            if user_id in user_subscriptions: del user_subscriptions[user_id]
            logger.info(f"Removed subscription for {user_id} from DB")
        except sqlite3.Error as e: logger.error(f"❌ SQLite error removing subscription for {user_id}: {e}")
        except Exception as e: logger.error(f"❌ Unexpected error removing subscription for {user_id}: {e}", exc_info=True)
        finally: conn.close()

def add_admin_db(admin_id, added_by):
    with DB_LOCK:
        conn = _db_connect()
        c = conn.cursor()
        try:
            added_date = datetime.now().isoformat()
            c.execute('INSERT OR IGNORE INTO admins (user_id, added_by, added_date) VALUES (?, ?, ?)', 
                      (admin_id, added_by, added_date))
            conn.commit()
            admin_ids.add(admin_id) 
            logger.info(f"Added admin {admin_id} to DB by {added_by}")
        except sqlite3.Error as e: logger.error(f"❌ SQLite error adding admin {admin_id}: {e}")
        except Exception as e: logger.error(f"❌ Unexpected error adding admin {admin_id}: {e}", exc_info=True)
        finally: conn.close()

def remove_admin_db(admin_id):
    if admin_id == OWNER_ID:
        logger.warning("Attempted to remove OWNER_ID from admins.")
        return False 
    with DB_LOCK:
        conn = _db_connect()
        c = conn.cursor()
        removed = False
        try:
            c.execute('SELECT 1 FROM admins WHERE user_id = ?', (admin_id,))
            if c.fetchone():
                c.execute('DELETE FROM admins WHERE user_id = ?', (admin_id,))
                conn.commit()
                removed = c.rowcount > 0 
                if removed: admin_ids.discard(admin_id); logger.info(f"Removed admin {admin_id} from DB")
                else: logger.warning(f"Admin {admin_id} found but delete affected 0 rows.")
            else:
                logger.warning(f"Admin {admin_id} not found in DB.")
                admin_ids.discard(admin_id)
            return removed
        except sqlite3.Error as e: logger.error(f"❌ SQLite error removing admin {admin_id}: {e}"); return False
        except Exception as e: logger.error(f"❌ Unexpected error removing admin {admin_id}: {e}", exc_info=True); return False
        finally: conn.close()

# --- Menu creation (Inline and ReplyKeyboards) ---
def create_main_menu_inline(user_id):
    markup = types.InlineKeyboardMarkup(row_width=2)
    buttons = [
        types.InlineKeyboardButton('📢 Updates Channel', url=f'https://t.me/{UPDATE_CHANNEL.replace("@", "")}'),
        types.InlineKeyboardButton('📤 Upload File', callback_data='upload'),
        types.InlineKeyboardButton('📂 My Files', callback_data='check_files'),
        types.InlineKeyboardButton('⚡ Speed Test', callback_data='speed'),
        types.InlineKeyboardButton('📦 Module Install', callback_data='manual_install'),
        types.InlineKeyboardButton('📞 Support', url=f'https://t.me/{YOUR_USERNAME.replace("@", "")}')
    ]

    if user_id in admin_ids:
        admin_buttons = [
            types.InlineKeyboardButton('📊 Stats', callback_data='stats'),
            types.InlineKeyboardButton('🔒 Lock Bot' if not bot_locked else '🔓 Unlock Bot',
                                     callback_data='lock_bot' if not bot_locked else 'unlock_bot'),
            types.InlineKeyboardButton('📢 Broadcast', callback_data='broadcast'),
            types.InlineKeyboardButton('👑 Admin Panel', callback_data='admin_panel'),
            types.InlineKeyboardButton('🟢 Run All Scripts', callback_data='run_all_scripts'),
            types.InlineKeyboardButton('📢 Channels', callback_data='manage_mandatory_channels'),
            types.InlineKeyboardButton('👥 Users', callback_data='user_management'),
            types.InlineKeyboardButton('🛠️ Install', callback_data='admin_install'),
            types.InlineKeyboardButton('⚙️ Settings', callback_data='admin_settings')
        ]
        markup.add(buttons[0]) # Updates
        markup.add(buttons[1], buttons[2]) # Upload, My Files
        markup.add(buttons[3], admin_buttons[0]) # Speed, Stats
        markup.add(admin_buttons[2], admin_buttons[1]) # Broadcast, Lock Bot
        markup.add(admin_buttons[4], admin_buttons[5]) # Run All Scripts, Channels
        markup.add(admin_buttons[7], admin_buttons[6]) # Install, Users
        markup.add(admin_buttons[8], admin_buttons[3]) # Settings, Admin Panel
        if user_id == OWNER_ID:
            markup.add(types.InlineKeyboardButton('💻 Terminal', callback_data='termux'),
                       types.InlineKeyboardButton('📂 All User Folders', callback_data='owner_folders'))
        markup.add(buttons[5]) # Support
    else:
        markup.add(buttons[0])
        markup.add(buttons[1], buttons[2])
        markup.add(buttons[3], buttons[4]) # Speed, Module Install
        markup.add(types.InlineKeyboardButton('📊 Stats', callback_data='stats')) # Allow non-admins to see stats too
        markup.add(types.InlineKeyboardButton('👤 My Profile', callback_data='my_profile'),
                   types.InlineKeyboardButton('💎 VIP Price', callback_data='vip_price'))
        markup.add(buttons[5])
    return markup

def create_reply_keyboard_main_menu(user_id):
    markup = types.ReplyKeyboardMarkup(resize_keyboard=True, row_width=2)
    layout_to_use = ADMIN_COMMAND_BUTTONS_LAYOUT_USER_SPEC if user_id in admin_ids else COMMAND_BUTTONS_LAYOUT_USER_SPEC
    if user_id == OWNER_ID:
        layout_to_use = list(layout_to_use) + [["💻 Termux"]]
    for row_buttons_text in layout_to_use:
        markup.add(*[types.KeyboardButton(text) for text in row_buttons_text])
    return markup

def create_control_buttons(script_owner_id, file_name, is_running=True):
    # Target the oldest running instance (callbacks carry its #n suffix);
    # DB lookups/downloads use the base (folder-qualified) name.
    _base_name = _base_file_name(file_name)
    if '#' not in file_name:
        try:
            _keys = _running_instance_keys(script_owner_id, _base_name)
            if _keys:
                file_name = _keys[0].split('_', 1)[1]
        except Exception:
            pass
    markup = types.InlineKeyboardMarkup(row_width=2)
    if is_running:
        markup.row(
            types.InlineKeyboardButton("🔴 Stop", callback_data=f'stop_{script_owner_id}_{file_name}'),
            types.InlineKeyboardButton("🔄 Restart", callback_data=f'restart_{script_owner_id}_{file_name}')
        )
        markup.row(
            types.InlineKeyboardButton("🗑️ Delete", callback_data=f'delete_{script_owner_id}_{file_name}'),
            types.InlineKeyboardButton("📜 Logs", callback_data=f'logs_{script_owner_id}_{file_name}')
        )
    else:
        markup.row(
            types.InlineKeyboardButton("🟢 Start", callback_data=f'start_{script_owner_id}_{file_name}'),
            types.InlineKeyboardButton("🗑️ Delete", callback_data=f'delete_{script_owner_id}_{file_name}')
        )
        markup.row(
            types.InlineKeyboardButton("📜 View Logs", callback_data=f'logs_{script_owner_id}_{file_name}')
        )
    try:
        _scripts, _projects, _other = _folder_inventory(script_owner_id)
        _combined = _scripts + _other
        if _base_name in _combined:
            _idx = _combined.index(_base_name)
            markup.row(
                types.InlineKeyboardButton("⬇️ Download", callback_data=f'download_{script_owner_id}_{_idx}'),
                types.InlineKeyboardButton("✏️ Edit", callback_data=f'edit_{script_owner_id}_{_idx}')
            )
            _sched_h = script_restart_hours.get((script_owner_id, _base_name))
            _sched_label = f"⏰ Daily Restart: {_sched_h:02d}:00" if _sched_h is not None else "⏰ Daily Restart: OFF"
            markup.row(types.InlineKeyboardButton(_sched_label, callback_data=f'sched_{script_owner_id}_{_idx}'))
    except Exception:
        pass
    markup.row(types.InlineKeyboardButton("📺 Live Console", callback_data=f'console_{script_owner_id}_{file_name}'))
    back_cb = f'proj_view_{script_owner_id}_{_project_token(file_name.split("/", 1)[0])}' if '/' in file_name else 'check_files'
    markup.add(types.InlineKeyboardButton("🔙 Back to Files", callback_data=back_cb))
    return markup

def _control_panel_text(file_name, file_type, owner_id, status_text):
    safe = re.sub(r'[`*\[\]]', '', str(file_name))
    text = (f"{header('CONTROL PANEL', '⚙️')}\n\n"
            f"📄 *{safe}*  ·  `{file_type}`\n"
            f"👤 Owner: `{owner_id}`\n"
            f"🚦 Status: {status_text}")
    # Per-instance runtime (PID / uptime / RAM) when something is alive
    try:
        base = _base_file_name(file_name)
        keys = _running_instance_keys(owner_id, base)
        if _inst_number(file_name) > 1:
            only = _instance_key(owner_id, base, _inst_number(file_name))
            keys = [k for k in keys if k == only]
        if keys:
            lines = []
            for key in keys:
                info = bot_scripts.get(key) or {}
                proc = info.get('process')
                pid = getattr(proc, 'pid', '?')
                up = ''
                try:
                    if info.get('start_time'):
                        up = _fmt_uptime((datetime.now() - info['start_time']).total_seconds())
                except Exception:
                    pass
                ram = ''
                try:
                    rss = psutil.Process(pid).memory_info().rss
                    ram = f" · 💾 {rss // (1024 * 1024)} MB"
                except Exception:
                    pass
                n = _inst_number(key)
                label = f"#{n}" if n > 1 else "#1"
                lines.append(f"  {label} PID `{pid}`" + (f" · ⏱ {up}" if up else "") + ram)
            text += "\n🤖 Instances:\n" + "\n".join(lines)
    except Exception:
        pass
    return text

def create_admin_panel(user_id=None):
    markup = types.InlineKeyboardMarkup(row_width=2)
    markup.row(
        types.InlineKeyboardButton('➕ Add Admin', callback_data='add_admin'),
        types.InlineKeyboardButton('➖ Remove Admin', callback_data='remove_admin')
    )
    markup.row(types.InlineKeyboardButton('📋 List Admins', callback_data='list_admins'))
    markup.row(
        types.InlineKeyboardButton('📢 Message User', callback_data='admin_dm'),
        types.InlineKeyboardButton('🟢 Running Scripts', callback_data='admin_running')
    )
    markup.row(
        types.InlineKeyboardButton('⏹ Stop All Scripts', callback_data='admin_stopall_ask'),
        types.InlineKeyboardButton('🗑️ Delete User Files', callback_data='admin_deluser')
    )
    markup.row(types.InlineKeyboardButton('📂 All User Folders', callback_data='owner_folders'))
    markup.row(types.InlineKeyboardButton('🛒 Paid Boosts', callback_data='boosts_menu'))
    if user_id == OWNER_ID:
        markup.row(types.InlineKeyboardButton('💰 Boost Prices', callback_data='boost_price_set'))
    if user_id == OWNER_ID:
        markup.row(types.InlineKeyboardButton('💎 VIP Management', callback_data='vip_management'))
    markup.row(types.InlineKeyboardButton('🔙 Back to Main', callback_data='back_to_main'))
    return markup

def create_user_management_menu():
    markup = types.InlineKeyboardMarkup(row_width=2)
    markup.row(
        types.InlineKeyboardButton('🚫 Ban User', callback_data='ban_user'),
        types.InlineKeyboardButton('✅ Unban User', callback_data='unban_user')
    )
    markup.row(
        types.InlineKeyboardButton('📊 User Info', callback_data='user_info'),
        types.InlineKeyboardButton('👥 All Users', callback_data='all_users')
    )
    markup.row(
        types.InlineKeyboardButton('🔧 Set User Limit', callback_data='set_user_limit'),
        types.InlineKeyboardButton('🗑️ Remove User Limit', callback_data='remove_user_limit')
    )
    markup.row(types.InlineKeyboardButton('🔙 Back to Main', callback_data='back_to_main'))
    return markup

def create_subscription_menu():
    markup = types.InlineKeyboardMarkup(row_width=2)
    markup.row(
        types.InlineKeyboardButton('➕ Add Subscription', callback_data='add_subscription'),
        types.InlineKeyboardButton('➖ Remove Subscription', callback_data='remove_subscription')
    )
    markup.row(types.InlineKeyboardButton('🔍 Check Subscription', callback_data='check_subscription'))
    markup.row(types.InlineKeyboardButton('🔙 Back to Main', callback_data='back_to_main'))
    return markup

def create_admin_settings_menu():
    markup = types.InlineKeyboardMarkup(row_width=2)
    markup.row(
        types.InlineKeyboardButton('📊 System Info', callback_data='system_info'),
        types.InlineKeyboardButton('📈 Bot Performance', callback_data='bot_performance')
    )
    markup.row(
        types.InlineKeyboardButton('🧹 Cleanup Files', callback_data='cleanup_files'),
        types.InlineKeyboardButton('📋 Installation Logs', callback_data='install_logs')
    )
    markup.row(
        types.InlineKeyboardButton('🟢 Running Scripts', callback_data='admin_running'),
        types.InlineKeyboardButton('⏹ Stop All', callback_data='admin_stopall_ask')
    )
    markup.row(types.InlineKeyboardButton('🔙 Back to Main', callback_data='back_to_main'))
    return markup

# --- File Handling ---
def handle_zip_file(downloaded_file_content, file_name_zip, message):
    user_id = message.from_user.id
    user_folder = get_user_folder(user_id)
    temp_dir = None 
    try:
        temp_dir = tempfile.mkdtemp(prefix=f"user_{user_id}_zip_")
        logger.info(f"Temp dir for zip: {temp_dir}")
        zip_path = os.path.join(temp_dir, file_name_zip)
        with open(zip_path, 'wb') as new_file: new_file.write(downloaded_file_content)
        
        # Get username for admin notification
        username = message.from_user.username
        username_display = f"@{username}" if username else "No Username"
        full_name = message.from_user.first_name or ""
        if message.from_user.last_name:
            full_name += f" {message.from_user.last_name}"

        # Security check for ZIP - only notify admin, do NOT block (auto-approve)
        is_safe, security_msg = scan_zip_security(zip_path)
        if not is_safe:
            security_warning_msg = (
                f"⚠️ Security Warning (Auto-Approved)\n"
                f"👤 Name: {full_name}\n"
                f"🔗 Username: {username_display}\n"
                f"🆔 User ID: {user_id}\n"
                f"📁 File: {file_name_zip}\n"
                f"⚠️ Reason: {security_msg}"
            )
            notify_ids = set(admin_ids)
            notify_ids.add(OWNER_ID)
            notify_ids.add(ADMIN_ID)
            for admin_id in notify_ids:
                try:
                    bot.send_message(admin_id, security_warning_msg)
                except Exception as e:
                    logger.error(f"Failed to send security warning to admin {admin_id}: {e}")

        # Auto-approve: always process ZIP file
        process_zip_file(zip_path, user_id, user_folder, file_name_zip, message, temp_dir)
        
    except zipfile.BadZipFile as e:
        logger.error(f"Bad zip file from {user_id}: {e}")
        bot.reply_to(message, f"❌ Error: Invalid/corrupted ZIP. {e}")
    except Exception as e:
        logger.error(f"❌ Error processing zip for {user_id}: {e}", exc_info=True)
        bot.reply_to(message, f"❌ Error processing zip: {str(e)}")
    finally:
        if temp_dir and os.path.exists(temp_dir):
            try: shutil.rmtree(temp_dir); logger.info(f"Cleaned temp dir: {temp_dir}")
            except Exception as e: logger.error(f"Failed to clean temp dir {temp_dir}: {e}", exc_info=True)

def _merge_move(src, dst):
    # Merges/overwrites src into dst. Existing files in dst (e.g. account.json) are kept.
    if os.path.isdir(src):
        if os.path.isdir(dst):
            shutil.copytree(src, dst, dirs_exist_ok=True)
            shutil.rmtree(src)
        else:
            if os.path.exists(dst):
                os.remove(dst)
            shutil.move(src, dst)
    else:
        if os.path.isdir(dst):
            shutil.rmtree(dst)
        shutil.move(src, dst)

def process_zip_file(zip_path, user_id, user_folder, file_name_zip, message, temp_dir=None):
    """Process ZIP file extraction and setup"""
    cleanup_temp = False
    if temp_dir is None:
        temp_dir = tempfile.mkdtemp(prefix=f"user_{user_id}_zip_")
        cleanup_temp = True
        
    try:
        project = _zip_project_name(file_name_zip)
        # Block if ZIP limit full (no auto-delete of old projects)
        evict = _zip_projects_to_evict(user_id, project)
        if evict:
            bot.reply_to(message,
                f"⚠️ ZIP limit full ({zip_usage_text(user_id)}).\n"
                f"Delete an old project from /checkfiles first, then upload again.\n"
                f"(Old projects are NOT auto-deleted.)")
            return

        with zipfile.ZipFile(zip_path, 'r') as zip_ref:
            # Check for safe paths
            for member in zip_ref.infolist():
                member_path = os.path.abspath(os.path.join(temp_dir, member.filename))
                if not member_path.startswith(os.path.abspath(temp_dir)):
                    raise zipfile.BadZipFile(f"Zip has unsafe path: {member.filename}")
            # Storage quota: check using the extracted (uncompressed) size
            _zip_size = sum(m.file_size for m in zip_ref.infolist())
            _ok, _used, _limit = check_storage_quota(user_id, _zip_size)
            if not _ok:
                bot.reply_to(message, storage_limit_message(_used, _limit, _zip_size))
                return
            zip_ref.extractall(temp_dir)
            logger.info(f"Extracted zip to {temp_dir}")

        # Walk the complete archive tree: ZIPs commonly wrap source files in a folder.
        all_files = []
        for root, dirs, files in os.walk(temp_dir):
            dirs[:] = [d for d in dirs if d not in {'.git', '__pycache__', 'node_modules', '.venv', 'venv'}]
            for fname in files:
                rel = os.path.relpath(os.path.join(root, fname), temp_dir)
                all_files.append(rel)
        py_files = [f for f in all_files if f.lower().endswith('.py')]
        js_files = [f for f in all_files if f.lower().endswith('.js')]
        scripts = [(f, 'py') for f in sorted(py_files)] + [(f, 'js') for f in sorted(js_files)]
        if not scripts:
            bot.reply_to(message, "❌ No `.py` or `.js` script found in archive!"); return

        project_dir = os.path.join(user_folder, project)
        deps_marker = os.path.join(project_dir, '.stormy_requirements_installed')
        req_rel = next((f for f in all_files if os.path.basename(f).lower() == 'requirements.txt'), None)
        pkg_rel = next((f for f in all_files if os.path.basename(f).lower() == 'package.json'), None)

        # First-run dependency setup. A marker is written only after a successful install.
        if req_rel and not os.path.exists(deps_marker):
            req_path = os.path.join(temp_dir, req_rel)
            bot.reply_to(message, f"🔄 First setup: installing Python dependencies from `{req_rel}`...")
            try:
                result = subprocess.run([sys.executable, '-m', 'pip', 'install', '-r', req_path],
                    capture_output=True, text=True, check=True, encoding='utf-8', errors='ignore')
                logger.info(f"Python requirements installed for {project}: {result.stdout[-3000:]}")
            except subprocess.CalledProcessError as e:
                detail = (e.stderr or e.stdout or str(e))[-3000:]
                bot.reply_to(message, f"❌ Dependency installation failed. Project was not started.\n```\n{detail}\n```", parse_mode='Markdown'); return
            except Exception as e:
                bot.reply_to(message, f"❌ Dependency setup failed: {e}"); return

        if pkg_rel and not os.path.exists(os.path.join(project_dir, '.stormy_npm_installed')):
            bot.reply_to(message, f"🔄 First setup: installing Node dependencies from `{pkg_rel}`...")
            try:
                subprocess.run(['npm', 'install'], cwd=os.path.dirname(os.path.join(temp_dir, pkg_rel)),
                    capture_output=True, text=True, check=True, encoding='utf-8', errors='ignore')
            except FileNotFoundError:
                bot.reply_to(message, "❌ npm is not installed on the hosting server."); return
            except subprocess.CalledProcessError as e:
                detail = (e.stderr or e.stdout or str(e))[-3000:]
                bot.reply_to(message, f"❌ npm install failed. Project was not started.\n```\n{detail}\n```", parse_mode='Markdown'); return

        # Storage quota check after extraction/setup, then move into the user's isolated folder.
        _actual_size = get_folder_size(temp_dir, exclude=[os.path.abspath(zip_path)])
        _ok, _used, _limit = check_storage_quota(user_id, _actual_size)
        if not _ok:
            bot.reply_to(message, storage_limit_message(_used, _limit, _actual_size)); return

        os.makedirs(project_dir, exist_ok=True)
        logger.info(f"Extracting project '{project}' to {project_dir}")
        for item_name in os.listdir(temp_dir):
            _merge_move(os.path.join(temp_dir, item_name), os.path.join(project_dir, item_name))

        rel_names = []
        for name, ftype in scripts:
            rel = f"{project}/{name}"
            save_user_file(user_id, rel, ftype)
            rel_names.append(rel)
        save_zip_project_db(user_id, project)
        if req_rel:
            open(deps_marker, 'a').close()
        if pkg_rel:
            open(os.path.join(project_dir, '.stormy_npm_installed'), 'a').close()

        entry_rel = detect_project_entrypoint(project_dir, [name for name, _ in scripts])
        if not entry_rel:
            candidates = '\n'.join(f"• `{project}/{n}`" for n, _ in scripts[:25])
            bot.reply_to(message, f"✅ Project `{project}` uploaded and indexed.\n⚠️ I couldn't safely identify one entry point, so nothing was launched.\nChoose the main file from these candidates:\n{candidates}", parse_mode='Markdown')
            return

        entry_type = 'js' if entry_rel.lower().endswith('.js') else 'py'
        entry_file = f"{project}/{entry_rel}"
        entry_path = os.path.join(project_dir, entry_rel)
        console_main_keys.add(f"{user_id}_{entry_file}")
        bot.reply_to(message, f"✅ Project `{project}` ready.\n📁 Detected files: {len(scripts)}\n⭐ Main file: `{entry_file}`\n🚀 Starting only the main file...", parse_mode='Markdown')
        runner = run_script if entry_type == 'py' else run_js_script
        threading.Thread(target=runner, args=(entry_path, user_id, user_folder, entry_file, message), daemon=True).start()

    except Exception as e:
        logger.error(f"Error processing zip file: {e}", exc_info=True)
        bot.reply_to(message, f"❌ Error processing zip: {str(e)}")
    finally:
        if cleanup_temp and temp_dir and os.path.exists(temp_dir):
            try: shutil.rmtree(temp_dir); logger.info(f"Cleaned temp dir: {temp_dir}")
            except Exception as e: logger.error(f"Failed to clean temp dir {temp_dir}: {e}", exc_info=True)

def handle_js_file(file_path, script_owner_id, user_folder, file_name, message):
    try:
        save_user_file(script_owner_id, file_name, 'js')
        threading.Thread(target=run_js_script, args=(file_path, script_owner_id, user_folder, file_name, message)).start()
    except Exception as e:
        logger.error(f"❌ Error processing JS file {file_name} for {script_owner_id}: {e}", exc_info=True)
        bot.reply_to(message, f"❌ Error processing JS file: {str(e)}")

def handle_py_file(file_path, script_owner_id, user_folder, file_name, message):
    try:
        save_user_file(script_owner_id, file_name, 'py')
        threading.Thread(target=run_script, args=(file_path, script_owner_id, user_folder, file_name, message)).start()
    except Exception as e:
        logger.error(f"❌ Error processing Python file {file_name} for {script_owner_id}: {e}", exc_info=True)
        bot.reply_to(message, f"❌ Error processing Python file: {str(e)}")

# --- Console core (PTY + session). Output is shown in the bot chat, input is sent from the chat ---
ANSI_RE = re.compile(r'\x1b\[[0-?]*[ -/]*[@-~]|\x1b\][^\x07]*\x07|\x1b[@-Z\\-_]')
CONSOLE_BUF_LIMIT = 200000
LOG_MAX_BYTES = 2 * 1024 * 1024  # script log max 2MB, then restarts from top
CONSOLE_REFRESH_SECONDS = 1.0   # Telegram-friendly text refresh; avoids edit-rate-limit spam
console_attachments = {}     # {chat_id: {'session', 'owner_id', 'stop_event', 'msg_id'}}
console_attach_lock = threading.Lock()
console_main_keys = set()
console_wanted_keys = set()  # scripts started by a restart: their console reopens automatically    # script_keys of zip project main scripts (only these open a console automatically)
MAIN_SCRIPT_NAMES = ('app.py', 'main.py', 'bot.py', 'run.py', 'server.py', 'index.py', 'index.js', 'main.js', 'bot.js', 'app.js', 'run.js', 'server.js')

# Files that are normally imported modules, generated protobuf code, or configuration.
NON_ENTRYPOINT_NAMES = {'__init__.py', 'config.py', 'settings.py', 'message_ids.py', 'auto_deps.py'}

def detect_project_entrypoint(project_root, script_paths):
    """Return one safe, deterministic entry point; never return every source file."""
    files = [p for p in script_paths if os.path.isfile(os.path.join(project_root, p))]
    by_name = {}
    for rel in files:
        base = os.path.basename(rel).lower()
        if base in NON_ENTRYPOINT_NAMES or base.endswith('_pb2.py') or base.endswith('_pb2.js'):
            continue
        by_name.setdefault(base, []).append(rel)
    # Prefer conventional names at project root, then conventional names in subfolders.
    for preferred in MAIN_SCRIPT_NAMES:
        matches = by_name.get(preferred, [])
        if matches:
            return sorted(matches, key=lambda x: (x.count(os.sep), x.lower()))[0]
    # A single plausible source file is unambiguous enough to auto-run.
    candidates = sorted((p for p in files if os.path.basename(p).lower() not in NON_ENTRYPOINT_NAMES
                         and not os.path.basename(p).lower().endswith(('_pb2.py', '_pb2.js'))), key=str.lower)
    return candidates[0] if len(candidates) == 1 else None

def _spawn_with_console(cmd, cwd, env=None, startupinfo=None, creationflags=0):
    # Linux/Termux: uses a PTY so scripts with input() menus work properly
    env = dict(os.environ) if env is None else env
    env.setdefault('TERM', 'xterm-256color')
    if os.name == 'posix':
        import pty
        master_fd, slave_fd = pty.openpty()
        try:
            proc = subprocess.Popen(cmd, cwd=cwd, env=env, stdin=slave_fd, stdout=slave_fd,
                                    stderr=slave_fd, start_new_session=True, close_fds=True)
        except Exception:
            os.close(master_fd)
            raise
        finally:
            os.close(slave_fd)
        return proc, master_fd
    proc = subprocess.Popen(cmd, cwd=cwd, env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, startupinfo=startupinfo, creationflags=creationflags)
    return proc, None

def _console_append(session, text):
    clean = ANSI_RE.sub('', text).replace('\r', '')
    with session['lock']:
        session['raw'] += text                      # keep raw output with ANSI codes (for the coloured image view)
        session['total'] += len(text)
        if len(session['raw']) > CONSOLE_BUF_LIMIT:
            cut = len(session['raw']) - CONSOLE_BUF_LIMIT
            nl = session['raw'].find('\n', cut)
            session['raw'] = session['raw'][nl + 1 if nl != -1 else cut:]
            session['trimmed'] = True          # earliest output was dropped from the buffer
        if clean:
            session['buf'] += clean
            extra = len(session['buf']) - CONSOLE_BUF_LIMIT
            if extra > 0:
                session['buf'] = session['buf'][extra:]
    if not clean:
        return
    try:
        session['log_file'].write(clean)
        session['log_file'].flush()
        if session['log_file'].tell() > LOG_MAX_BYTES:
            session['log_file'].seek(0)
            session['log_file'].truncate()
    except Exception:
        pass

def _console_reader(session):
    proc = session['process']
    fd = session['master_fd']
    try:
        while True:
            try:
                data = os.read(fd, 4096) if fd is not None else os.read(proc.stdout.fileno(), 4096)
            except OSError:
                break
            if not data:
                break
            _console_append(session, data.decode('utf-8', errors='ignore'))
    finally:
        try:
            session['exit_code'] = proc.wait(timeout=10)
        except Exception:
            session['exit_code'] = proc.poll()
        _console_append(session, f"\n[process exited with code {session['exit_code']}]\n")
        session['ended'] = True
        if fd is not None:
            try:
                os.close(fd)
            except OSError:
                pass
        try:
            _maybe_self_heal(session)
        except Exception as e:
            logger.error(f"[SELF-HEAL] check failed: {e}", exc_info=True)

# --- Self-heal on startup library errors ---
SELF_HEAL_WINDOW = 120           # crash within 2 min of start counts as a startup failure
SELF_HEAL_COOLDOWN = 3600        # at most one auto-fix per script per hour (prevents loops)
SELF_HEAL_MARKERS = (
    'ImportError', 'ModuleNotFoundError', 'OSError', 'cannot open shared object',
    'wrong ELF class', 'Exec format error', 'Invalid ELF header', 'undefined symbol',
    'GLIBC_', 'implementation differs', 'differs from the build', 'Rebuild here',
)
_last_self_heal = {}             # script_key -> time of last auto-fix attempt

def _run_fix_cmd(cmd, cwd, timeout=900):
    try:
        r = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=timeout)
        return r.returncode == 0, (r.stdout + r.stderr)[-800:]
    except Exception as e:
        return False, str(e)[-800:]

def _self_heal_worker(script_key, info):
    owner, folder, fname = info['owner'], info['folder'], info['file']

    def say(text):
        try:
            bot.send_message(owner, text)
        except Exception as e:
            logger.error(f"[SELF-HEAL] notify failed for {owner}: {e}")

    say(f"⚙️ {fname} crashed at startup with a library error. Running auto-fix...")

    steps = []
    req = os.path.join(folder, 'requirements.txt')
    if os.path.exists(req):
        ok, out = _run_fix_cmd([sys.executable, '-m', 'pip', 'install', '--force-reinstall',
                                '--no-cache-dir', '-r', req], folder)
        steps.append(('pip reinstall', ok, out))
    if os.path.exists(os.path.join(folder, 'setup.py')):
        ok, out = _run_fix_cmd([sys.executable, 'setup.py', 'build_ext', '--inplace'], folder)
        steps.append(('rebuild extensions (setup.py)', ok, out))
    elif os.path.exists(os.path.join(folder, 'Makefile')):
        ok, out = _run_fix_cmd(['make'], folder)
        steps.append(('rebuild (make)', ok, out))

    if not steps:
        say(f"⚠️ No requirements.txt, setup.py or Makefile found for {fname}. "
            "A prebuilt .so with no source cannot be rebuilt automatically. "
            "Rebuild it on this machine or upload its source code.")
        return

    # clear stale bytecode before retrying
    for root, dirs, _ in os.walk(folder):
        for d in dirs:
            if d == '__pycache__':
                shutil.rmtree(os.path.join(root, d), ignore_errors=True)

    failed = [(name, out) for name, ok, out in steps if not ok]
    if failed:
        name, out = failed[0]
        say(f"❌ Auto-fix step failed: {name}.\n\nDetails:\n{out[-500:]}")
    else:
        say("✅ Auto-fix finished. Restarting " + fname + " once.")

    # only restart if the user did not stop it in the meantime
    if script_key not in launch_info or is_bot_running(owner, fname):
        return
    target = run_script if info['type'] == 'py' else run_js_script
    threading.Thread(target=target,
                     args=(info['path'], owner, folder, fname, info['msg']),
                     daemon=True).start()

def _maybe_self_heal(session):
    key = session['script_key']
    info = launch_info.get(key)          # manual Stop/Delete removes this, so no auto-fix then
    if not info or session.get('exit_code') in (0, None):
        return
    if time.time() - session.get('started', 0) > SELF_HEAL_WINDOW:
        return                              # only startup crashes are auto-fixed
    tail = session['buf'][-4000:]
    if not any(marker in tail for marker in SELF_HEAL_MARKERS):
        return
    now = time.time()
    if now - _last_self_heal.get(key, 0) < SELF_HEAL_COOLDOWN:
        return
    _last_self_heal[key] = now
    logger.warning(f"[SELF-HEAL] Startup library error in {key}. Starting auto-fix.")
    threading.Thread(target=_self_heal_worker, args=(key, dict(info)), daemon=True).start()

def start_console_session(process, master_fd, script_key, file_name, log_file):
    session = {
        'script_key': script_key, 'file_name': file_name,
        'process': process, 'master_fd': master_fd, 'log_file': log_file,
        'buf': '', 'raw': '', 'total': 0, 'rows_cache': None, 'trimmed': False, 'lock': threading.Lock(),
        'ended': False, 'exit_code': None, 'started': time.time(),
    }
    threading.Thread(target=_console_reader, args=(session,), daemon=True).start()
    return session

def console_send_input(session, text):
    """Send input and start a fresh visible console screen; the full log remains on disk."""
    if session['ended']:
        return False
    try:
        # Clear only the Telegram-visible rolling screen before the next command.
        # Keep the log file intact so previous output is still available in Logs.
        with session['lock']:
            session['buf'] = ''
            session['raw'] = ''
            session['trimmed'] = False
            session['total'] += 1  # force the Telegram console editor to refresh
        if session['master_fd'] is not None:
            os.write(session['master_fd'], (text + '\n').encode('utf-8'))
        else:
            session['process'].stdin.write((text + '\n').encode('utf-8'))
            session['process'].stdin.flush()
            _console_append(session, text + '\n')
        return True
    except Exception as e:
        logger.error(f"Console input failed for {session['script_key']}: {e}")
        return False

# --- Automatic Package Installation & Script Running ---
def run_script(script_path, script_owner_id, user_folder, file_name, message_obj_for_reply, attempt=1):
    """Run Python script. script_owner_id is used for the script_key. message_obj_for_reply is for sending feedback."""
    max_attempts = 2 
    if attempt > max_attempts:
        _safe_reply(message_obj_for_reply, f"❌ Failed to run '{file_name}' after {max_attempts} attempts. Check logs.")
        return

    script_key = f"{script_owner_id}_{file_name}"
    logger.info(f"Attempt {attempt} to run Python script: {script_path} (Key: {script_key}) for user {script_owner_id}")
    if storage_blocks_run(script_owner_id):
        _safe_reply(message_obj_for_reply, storage_limit_message(get_user_storage_used(script_owner_id), _effective_storage_limit(script_owner_id), 0) + f"\n\n'{file_name}' did not start.")
        return
    _block = _launch_block_reason(script_owner_id, script_key)
    if _block:
        logger.warning(f"[GUARD] Not starting {script_key}: {_block}")
        _safe_reply(message_obj_for_reply, f"⛔ {_block}")
        return
    # Multi-instance: same file/folder can run again as #2, #3... (own slot+log)
    script_key, _inst_n = _find_free_instance(script_owner_id, file_name)
    _inst_display = file_name if _inst_n == 1 else f"{file_name}#{_inst_n}"

    try:
        if not os.path.exists(script_path):
             _safe_reply(message_obj_for_reply, f"❌ Error: Script '{file_name}' not found at '{script_path}'! Re-upload the file.")
             logger.error(f"Script not found: {script_path} for user {script_owner_id}")
             # Do NOT auto-remove from DB / user_files — keep record so user can re-upload
             return

        if attempt == 1:
            # Syntax check ONLY - never execute user code as a "pre-check".
            # (The old 5s execution pass ran every script twice, leaked child
            # processes on timeout, and was a major VPS load/OOM source.)
            # Missing-module installs are handled by the zip requirements
            # setup + startup self-heal instead.
            try:
                with open(script_path, 'r', encoding='utf-8', errors='ignore') as _f:
                    compile(_f.read(), script_path, 'exec')
            except SyntaxError as e:
                _safe_reply(message_obj_for_reply, f"❌ Syntax error in '{file_name}':\n```\n{e}\n```\nFix the script.", parse_mode='Markdown')
                return
            except Exception as e:
                logger.warning(f"Syntax check skipped for {script_key}: {e}")

        logger.info(f"Starting long-running Python process for {script_key}")
        log_file_path = _log_path_for(user_folder, _inst_display)
        log_file = None; process = None
        try: log_file = open(log_file_path, 'w', encoding='utf-8', errors='ignore')
        except Exception as e:
             logger.error(f"Failed to open log file '{log_file_path}' for {script_key}: {e}", exc_info=True)
             _safe_reply(message_obj_for_reply, f"❌ Failed to open log file '{log_file_path}': {e}")
             return
        try:
            startupinfo = None; creationflags = 0
            if os.name == 'nt':
                 startupinfo = subprocess.STARTUPINFO(); startupinfo.dwFlags |= subprocess.STARTF_USESHOWWINDOW
                 startupinfo.wShowWindow = subprocess.SW_HIDE
            child_env = os.environ.copy()
            child_env['PYTHONUNBUFFERED'] = '1'
            process, master_fd = _spawn_with_console([sys.executable, '-u', script_path], os.path.dirname(script_path), child_env, startupinfo, creationflags)
            logger.info(f"Started Python process {process.pid} for {script_key}")
            web_console_session = start_console_session(process, master_fd, script_key, file_name, log_file)
            web_console_session['instance'] = _inst_n
            web_console_session['instance_key'] = script_key
            bot_scripts[script_key] = {
                'process': process, 'log_file': log_file, 'file_name': file_name,
                'chat_id': (message_obj_for_reply.chat.id if message_obj_for_reply and getattr(message_obj_for_reply, 'chat', None) else int(script_owner_id)), # Safe fallback for watchdog/background launches
                'script_owner_id': script_owner_id, # Actual owner of the script
                'start_time': datetime.now(), 'user_folder': user_folder, 'type': 'py', 'script_key': script_key, 'instance': _inst_n, 'console': web_console_session
            }
            launch_info[script_key] = {'owner': script_owner_id, 'file': file_name, 'path': script_path,
                                          'folder': user_folder, 'type': 'py', 'msg': message_obj_for_reply}
            _safe_reply(message_obj_for_reply, f"✅ Python script '{file_name}' started{'' if _inst_n == 1 else f' (instance #{_inst_n})'}! (PID: {process.pid}) (For User: {script_owner_id})", message_effect_id=EFFECT_FIRE)
            if message_obj_for_reply and getattr(message_obj_for_reply, 'chat', None) and ('/' not in file_name or script_key in console_main_keys or script_key in console_wanted_keys):
                console_wanted_keys.discard(script_key)
                attach_console(message_obj_for_reply.chat.id, script_owner_id, web_console_session)
        except FileNotFoundError:
             logger.error(f"Python interpreter {sys.executable} not found for long run {script_key}")
             _safe_reply(message_obj_for_reply, f"❌ Error: Python interpreter '{sys.executable}' not found.")
             if log_file and not log_file.closed: log_file.close()
             if script_key in bot_scripts: del bot_scripts[script_key]
        except Exception as e:
            if log_file and not log_file.closed: log_file.close()
            error_msg = f"❌ Error starting Python script '{file_name}': {str(e)}"
            logger.error(error_msg, exc_info=True)
            _safe_reply(message_obj_for_reply, error_msg)
            if process and process.poll() is None:
                 logger.warning(f"Killing potentially started Python process {process.pid} for {script_key}")
                 kill_process_tree({'process': process, 'log_file': log_file, 'script_key': script_key})
            if script_key in bot_scripts: del bot_scripts[script_key]
    except Exception as e:
        error_msg = f"❌ Unexpected error running Python script '{file_name}': {str(e)}"
        logger.error(error_msg, exc_info=True)
        _safe_reply(message_obj_for_reply, error_msg)
        if script_key in bot_scripts:
             logger.warning(f"Cleaning up {script_key} due to error in run_script.")
             kill_process_tree(bot_scripts[script_key])
             del bot_scripts[script_key]

def run_js_script(script_path, script_owner_id, user_folder, file_name, message_obj_for_reply, attempt=1):
    """Run JS script. script_owner_id is used for the script_key. message_obj_for_reply is for sending feedback."""
    max_attempts = 2
    if attempt > max_attempts:
        _safe_reply(message_obj_for_reply, f"❌ Failed to run '{file_name}' after {max_attempts} attempts. Check logs.")
        return

    script_key = f"{script_owner_id}_{file_name}"
    logger.info(f"Attempt {attempt} to run JS script: {script_path} (Key: {script_key}) for user {script_owner_id}")
    if storage_blocks_run(script_owner_id):
        _safe_reply(message_obj_for_reply, storage_limit_message(get_user_storage_used(script_owner_id), _effective_storage_limit(script_owner_id), 0) + f"\n\n'{file_name}' did not start.")
        return
    _block = _launch_block_reason(script_owner_id, script_key)
    if _block:
        logger.warning(f"[GUARD] Not starting {script_key}: {_block}")
        _safe_reply(message_obj_for_reply, f"⛔ {_block}")
        return
    script_key, _inst_n = _find_free_instance(script_owner_id, file_name)
    _inst_display = file_name if _inst_n == 1 else f"{file_name}#{_inst_n}"

    try:
        if not os.path.exists(script_path):
             _safe_reply(message_obj_for_reply, f"❌ Error: Script '{file_name}' not found at '{script_path}'! Re-upload the file.")
             logger.error(f"JS Script not found: {script_path} for user {script_owner_id}")
             # Do NOT auto-remove from DB / user_files — keep record so user can re-upload
             return

        if attempt == 1:
            # Syntax check ONLY via `node --check` - never execute user code
            # as a "pre-check" (old behaviour ran every script twice and
            # leaked child processes, overloading small VPS hosts).
            try:
                _chk = subprocess.run(['node', '--check', script_path],
                                      capture_output=True, text=True, timeout=15,
                                      encoding='utf-8', errors='ignore')
                if _chk.returncode != 0:
                    _safe_reply(message_obj_for_reply, f"❌ JS syntax error in '{file_name}':\n```\n{(_chk.stderr or _chk.stdout)[:500]}\n```\nFix the script.", parse_mode='Markdown')
                    return
            except FileNotFoundError:
                error_msg = "❌ Error: 'node' not found. Ensure Node.js is installed for JS files."
                logger.error(error_msg)
                _safe_reply(message_obj_for_reply, error_msg)
                return
            except subprocess.TimeoutExpired:
                logger.warning(f"JS syntax check timed out for {script_key}; proceeding.")
            except Exception as e:
                logger.warning(f"JS syntax check skipped for {script_key}: {e}")

        logger.info(f"Starting long-running JS process for {script_key}")
        log_file_path = _log_path_for(user_folder, _inst_display)
        log_file = None; process = None
        try: log_file = open(log_file_path, 'w', encoding='utf-8', errors='ignore')
        except Exception as e:
            logger.error(f"Failed to open log file '{log_file_path}' for JS script {script_key}: {e}", exc_info=True)
            _safe_reply(message_obj_for_reply, f"❌ Failed to open log file '{log_file_path}': {e}")
            return
        try:
            startupinfo = None; creationflags = 0
            if os.name == 'nt':
                 startupinfo = subprocess.STARTUPINFO(); startupinfo.dwFlags |= subprocess.STARTF_USESHOWWINDOW
                 startupinfo.wShowWindow = subprocess.SW_HIDE
            process, master_fd = _spawn_with_console(['node', script_path], os.path.dirname(script_path), None, startupinfo, creationflags)
            logger.info(f"Started JS process {process.pid} for {script_key}")
            web_console_session = start_console_session(process, master_fd, script_key, file_name, log_file)
            web_console_session['instance'] = _inst_n
            web_console_session['instance_key'] = script_key
            bot_scripts[script_key] = {
                'process': process, 'log_file': log_file, 'file_name': file_name,
                'chat_id': (message_obj_for_reply.chat.id if message_obj_for_reply and getattr(message_obj_for_reply, 'chat', None) else int(script_owner_id)), # Safe fallback for watchdog/background launches
                'script_owner_id': script_owner_id, # Actual owner of the script
                'start_time': datetime.now(), 'user_folder': user_folder, 'type': 'js', 'script_key': script_key, 'instance': _inst_n, 'console': web_console_session
            }
            launch_info[script_key] = {'owner': script_owner_id, 'file': file_name, 'path': script_path,
                                          'folder': user_folder, 'type': 'js', 'msg': message_obj_for_reply}
            _safe_reply(message_obj_for_reply, f"✅ JS script '{file_name}' started{'' if _inst_n == 1 else f' (instance #{_inst_n})'}! (PID: {process.pid}) (For User: {script_owner_id})", message_effect_id=EFFECT_FIRE)
            if message_obj_for_reply and getattr(message_obj_for_reply, 'chat', None) and ('/' not in file_name or script_key in console_main_keys or script_key in console_wanted_keys):
                console_wanted_keys.discard(script_key)
                attach_console(message_obj_for_reply.chat.id, script_owner_id, web_console_session)
        except FileNotFoundError:
             error_msg = "❌ Error: 'node' not found for long run. Ensure Node.js is installed."
             logger.error(error_msg)
             if log_file and not log_file.closed: log_file.close()
             _safe_reply(message_obj_for_reply, error_msg)
             if script_key in bot_scripts: del bot_scripts[script_key]
        except Exception as e:
            if log_file and not log_file.closed: log_file.close()
            error_msg = f"❌ Error starting JS script '{file_name}': {str(e)}"
            logger.error(error_msg, exc_info=True)
            _safe_reply(message_obj_for_reply, error_msg)
            if process and process.poll() is None:
                 logger.warning(f"Killing potentially started JS process {process.pid} for {script_key}")
                 kill_process_tree({'process': process, 'log_file': log_file, 'script_key': script_key})
            if script_key in bot_scripts: del bot_scripts[script_key]
    except Exception as e:
        error_msg = f"❌ Unexpected error running JS script '{file_name}': {str(e)}"
        logger.error(error_msg, exc_info=True)
        _safe_reply(message_obj_for_reply, error_msg)
        if script_key in bot_scripts:
             logger.warning(f"Cleaning up {script_key} due to error in run_js_script.")
             kill_process_tree(bot_scripts[script_key])
             del bot_scripts[script_key]

# --- Logic Functions (called by commands and text handlers) ---
def get_user_profile_photo_id(user_id):
    try:
        photos = bot.get_user_profile_photos(user_id, limit=1)
        if photos and photos.total_count > 0 and photos.photos:
            return photos.photos[0][-1].file_id
    except Exception as e:
        logger.warning(f"Profile photo fetch failed for {user_id}: {e}")
    return None

# --- Welcome message: one message per user, kept up to date in place (never a new message for storage changes) ---
LIVE_WELCOME = {}  # user_id -> that user's welcome message (chat, message id, last text); saved in the DB
LIVE_WELCOME_LOCK = threading.Lock()
WELCOME_CHECK_INTERVAL = 0.5     # the bot checks for changes every 0.5 s
WELCOME_EDIT_MIN_GAP = 2.0       # one message is edited at most every 2 s (Telegram rate limit)
WELCOME_MAX_EDITS_PER_TICK = 8   # across all users, so the whole bot stays under Telegram's flood limits

def build_welcome_text(user_id, user_name, menu=False):
    file_limit = get_user_file_limit(user_id)
    limit_str = str(file_limit) if file_limit != float('inf') else "Unlimited"
    files_count = len(user_files.get(user_id, []))
    safe_name = re.sub(r'[*`\[\]]', '', user_name or 'User') or 'User'
    expiry_info = ""
    header_icon = "⚡"
    if user_id == OWNER_ID:
        user_status = badge("👑 OWNER"); header_icon = "👑"
    elif user_id in admin_ids:
        user_status = badge("🛡️ ADMIN"); header_icon = "🛡️"
    elif user_id in vip_users:
        user_status = badge("💎 VIP"); header_icon = "💎"
    elif user_id in user_subscriptions:
        expiry_date = user_subscriptions[user_id].get('expiry')
        if expiry_date and expiry_date > datetime.now():
            user_status = badge("⭐ PREMIUM"); header_icon = "⭐"
            days_left = (expiry_date - datetime.now()).days
            expiry_info = f"\n⏳ *{days_left} days* of premium left"
        else:
            user_status = badge("🆓 FREE")
            remove_subscription_db(user_id)
    else:
        user_status = badge("🆓 FREE")

    used = get_user_storage_used(user_id)
    if has_unlimited_storage(user_id):
        storage_line = f"*{format_storage_size(used)}* / Unlimited ♾️"
        storage_meter = meter(1, 1)
    else:
        _eff_limit = _effective_storage_limit(user_id)
        storage_line = f"*{format_storage_size(used)}* / {format_storage_size(_eff_limit)}"
        storage_meter = meter(used, _eff_limit)

    greet = (f"👋 Welcome back, *{safe_name}*!" if menu
             else f"👋 Welcome aboard, *{safe_name}*!")
    return (f"{header(icon=header_icon)}\n\n"
            f"{greet}\n\n"
            f"{user_status}   🆔 `{user_id}`{expiry_info}\n"
            f"{divider(14)}\n"
            f"📁 Files   *{files_count} / {limit_str}*\n"
            f"📚 ZIP     *{zip_usage_text(user_id)}*\n"
            f"📦 Storage {storage_line}\n"
            f"   {storage_meter}\n\n"
            f"⚡ Host *Python* `.py` or *JS* `.js`\n"
            f"📤 Single scripts or `.zip` projects\n"
            f"🧩 Manual modules ready\n\n"
            f"👇 Tap a button or type a command")

def _welcome_db(sql, params=(), fetch=False):
    with DB_LOCK:
        conn = _db_connect()
        try:
            cur = conn.execute(sql, params)
            rows = cur.fetchall() if fetch else None
            conn.commit()
            return rows
        except sqlite3.Error as e:
            logger.error(f"SQLite error (welcome messages): {e}")
            return None
        finally:
            conn.close()

def load_welcome_messages():
    """After a restart, find the welcome messages sent before, so they keep updating without /start."""
    _welcome_db('CREATE TABLE IF NOT EXISTS welcome_messages (user_id INTEGER PRIMARY KEY, chat_id INTEGER, '
                'message_id INTEGER, is_photo INTEGER, user_name TEXT)')
    rows = _welcome_db('SELECT user_id, chat_id, message_id, is_photo, user_name FROM welcome_messages',
                       fetch=True) or []
    with LIVE_WELCOME_LOCK:
        for user_id, chat_id, message_id, is_photo, user_name in rows:
            LIVE_WELCOME[user_id] = {'chat_id': chat_id, 'message_id': message_id, 'is_photo': bool(is_photo),
                                     'user_name': user_name or 'User', 'last_text': '', 'last_sent': 0.0,
                                     'retry_at': 0.0}
    logger.info(f"Welcome messages to keep updated: {len(rows)}")

def remember_welcome(user_id, chat_id, message_id, is_photo, user_name, text):
    with LIVE_WELCOME_LOCK:
        LIVE_WELCOME[user_id] = {'chat_id': chat_id, 'message_id': message_id, 'is_photo': is_photo,
                                 'user_name': user_name, 'last_text': text, 'last_sent': time.time(),
                                 'retry_at': 0.0}
    _welcome_db('INSERT OR REPLACE INTO welcome_messages (user_id, chat_id, message_id, is_photo, user_name) '
                'VALUES (?, ?, ?, ?, ?)', (user_id, chat_id, message_id, int(is_photo), user_name))

def _drop_live_welcome(user_id, state):
    """Stop updating a message that no longer exists (deleted, bot blocked, chat gone)."""
    with LIVE_WELCOME_LOCK:
        if LIVE_WELCOME.get(user_id) is not state:
            return
        del LIVE_WELCOME[user_id]
    _welcome_db('DELETE FROM welcome_messages WHERE user_id = ?', (user_id,))

def _edit_welcome_safe(st, text):
    """Edit the welcome message in place. Returns 'ok', 'same', 'retry' or 'gone'. Never sends a new message."""
    try:
        if st['is_photo']:
            bot.edit_message_caption(caption=text, chat_id=st['chat_id'],
                                     message_id=st['message_id'], parse_mode='Markdown')
        else:
            bot.edit_message_text(text, st['chat_id'], st['message_id'], parse_mode='Markdown')
        return 'ok'
    except Exception as e:
        err = str(e).lower()
        if 'not modified' in err:
            return 'same'
        if 'too many requests' in err or 'retry after' in err:
            return 'retry'
        return 'gone'

def _refresh_existing_welcome(user_id, chat_id, text):
    """/start again: update the message the user already has. True means it was handled (no new message)."""
    with LIVE_WELCOME_LOCK:
        st = LIVE_WELCOME.get(user_id)
    if not st or st['chat_id'] != chat_id:
        return False
    result = _edit_welcome_safe(st, text)
    if result == 'gone':
        _drop_live_welcome(user_id, st)
        return False
    if result in ('ok', 'same'):
        st['last_text'] = text
        st['last_sent'] = time.time()
    else:  # rate limited: the live loop applies the new text shortly
        st['retry_at'] = time.time() + 5
    return True

def welcome_live_loop():
    while True:
        try:
            now = time.time()
            with LIVE_WELCOME_LOCK:
                items = list(LIVE_WELCOME.items())
            edits = 0
            for user_id, st in items:
                if edits >= WELCOME_MAX_EDITS_PER_TICK:
                    break
                if now < st['retry_at']:
                    continue
                # Building the text walks the user's folder for storage size: throttle it.
                if now - st.get('last_build', 0) < 5:
                    continue
                st['last_build'] = now
                try:
                    text = build_welcome_text(user_id, st['user_name'])
                except Exception as e:
                    logger.error(f"Live welcome build failed for {user_id}: {e}")
                    continue
                if text == st['last_text'] or time.time() - st['last_sent'] < WELCOME_EDIT_MIN_GAP:
                    continue
                edits += 1
                result = _edit_welcome_safe(st, text)
                if result == 'gone':
                    _drop_live_welcome(user_id, st)
                elif result == 'retry':
                    st['retry_at'] = time.time() + 5
                else:
                    st['last_text'] = text
                    st['last_sent'] = time.time()
        except Exception as e:
            logger.error(f"Live welcome loop error: {e}", exc_info=True)
        time.sleep(WELCOME_CHECK_INTERVAL)

def _md_safe(s):
    return re.sub(r'[*_`\[\]]', '', str(s or '')).strip() or '—'

def _notify_new_user_admins(from_user):
    """Alert every admin (incl. owner/env admin) about a brand-new registration."""
    user_id = from_user.id
    full_name = _md_safe(f"{from_user.first_name or ''} {from_user.last_name or ''}")
    username = f"@{from_user.username}" if getattr(from_user, 'username', None) else '—'
    joined = datetime.now().strftime('%d %b %Y, %H:%M:%S')
    text = (f"{header('NEW USER JOINED', '🎉')}\n\n"
            f"👤 Name: *{full_name}*\n"
            f"🔗 Username: `{username}`\n"
            f"🆔 User ID: `{user_id}`\n"
            f"🌐 Language: `{getattr(from_user, 'language_code', None) or '—'}`\n"
            f"🕒 Joined: {joined}\n"
            f"{divider(14)}\n"
            f"👥 Total users: *{len(active_users)}*\n"
            f"📁 Open their folder from 👑 Owner Panel -> 📂 All User Folders")
    photo_id = None
    try:
        photo_id = get_user_profile_photo_id(user_id)
    except Exception:
        photo_id = None
    recipients = sorted(set(admin_ids) | {OWNER_ID, ADMIN_ID})
    for admin_id in recipients:
        try:
            if photo_id and len(text) <= 1000:
                bot.send_photo(admin_id, photo_id, caption=text, parse_mode='Markdown', keep=True, message_effect_id=EFFECT_PARTY)
            else:
                bot.send_message(admin_id, text, parse_mode='Markdown', keep=True, message_effect_id=EFFECT_PARTY)
        except Exception as e:
            logger.error(f"⚠️ Failed to notify admin {admin_id} about new user {user_id}: {e}")
    logger.info(f"🎉 New user registered: {user_id} ({full_name} {username}); admins notified: {recipients}")

def _logic_send_welcome(message, from_user=None):
    from_user = from_user or message.from_user
    user_id = from_user.id
    chat_id = message.chat.id
    user_name = from_user.first_name

    logger.info(f"Welcome request from user_id: {user_id}")

    # Check if user is banned
    if is_user_banned(user_id):
        bot.send_message(chat_id, "❌ You are banned from using this bot.")
        return

    # Check mandatory subscription FIRST - before anything else
    is_subscribed, not_joined = check_mandatory_subscription(user_id)
    if not is_subscribed and user_id not in admin_ids:
        subscription_message, markup = create_subscription_check_message(not_joined)
        bot.send_message(chat_id, subscription_message, reply_markup=markup, parse_mode='Markdown')
        return

    if bot_locked and user_id not in admin_ids:
        bot.send_message(chat_id, "⚠️ Bot locked by admin. Try later.")
        return

    save_user_profile(from_user)

    _is_new_user = user_id not in active_users
    if _is_new_user:
        add_active_user(user_id)
        _notify_new_user_admins(from_user)

    welcome_msg_text = build_welcome_text(user_id, user_name)

    # Same user, same chat: update the welcome message they already have instead of sending a new one
    if _refresh_existing_welcome(user_id, chat_id, welcome_msg_text):
        return

    main_reply_markup = create_reply_keyboard_main_menu(user_id)
    photo_id = get_user_profile_photo_id(user_id)
    try:
        if photo_id and len(welcome_msg_text) <= 1024:
            _photo_kw = {'message_effect_id': EFFECT_PARTY} if _is_new_user else {}
            sent = bot.send_photo(chat_id, photo_id, caption=welcome_msg_text,
                                  reply_markup=main_reply_markup, parse_mode='Markdown', **_photo_kw)
            is_photo = True
        elif _is_new_user:
            # Premium first-run reveal: placeholder -> animated frames -> final card
            sent = bot.send_message(chat_id, "⚡", reply_markup=main_reply_markup, parse_mode='Markdown',
                                    message_effect_id=EFFECT_PARTY)
            animate_edit(bot, chat_id, sent.message_id, welcome_msg_text,
                         spinner_frames("WELCOME", ["Loading your dashboard...",
                                                    "Checking your files...",
                                                    "Almost there..."]),
                         interval=0.7, parse_mode='Markdown')
            is_photo = False
        else:
            sent = bot.send_message(chat_id, welcome_msg_text, reply_markup=main_reply_markup, parse_mode='Markdown')
            is_photo = False
    except Exception as e:
        logger.error(f"Error sending welcome with photo to {user_id}: {e}", exc_info=True)
        try:
            sent = bot.send_message(chat_id, welcome_msg_text, reply_markup=main_reply_markup, parse_mode='Markdown')
            is_photo = False
        except Exception as e2:
            logger.error(f"Error sending welcome to {user_id}: {e2}", exc_info=True)
            return
    if _is_new_user:
        _send_premium_sticker(chat_id, '🎉')
    remember_welcome(user_id, chat_id, sent.message_id, is_photo, user_name, welcome_msg_text)

def _logic_updates_channel(message):
    markup = types.InlineKeyboardMarkup()
    markup.add(types.InlineKeyboardButton('📢 Updates Channel', url=f'https://t.me/{UPDATE_CHANNEL.replace("@", "")}'))
    bot.reply_to(message, f"{header('UPDATES CHANNEL', '📢')}\n\nStay tuned for fresh drops ✦",
                 reply_markup=markup, parse_mode='Markdown')

def _logic_upload_file(message):
    user_id = message.from_user.id
    
    # Check if user is banned
    if is_user_banned(user_id):
        bot.reply_to(message, "❌ You are banned from using this bot.")
        return
    
    # Check mandatory subscription first
    is_subscribed, not_joined = check_mandatory_subscription(user_id)
    if not is_subscribed and user_id not in admin_ids:
        subscription_message, markup = create_subscription_check_message(not_joined)
        bot.reply_to(message, subscription_message, reply_markup=markup, parse_mode='Markdown')
        return
        
    if bot_locked and user_id not in admin_ids:
        bot.reply_to(message, "⚠️ Bot locked by admin, cannot accept files.")
        return

    bot.reply_to(message, "📤 Send your Python (`.py`), JS (`.js`), or ZIP (`.zip`) file.")

def _logic_check_files(message):
    user_id = message.from_user.id
    
    # Check if user is banned
    if is_user_banned(user_id):
        bot.reply_to(message, "❌ You are banned from using this bot.")
        return
    
    # Check mandatory subscription first
    is_subscribed, not_joined = check_mandatory_subscription(user_id)
    if not is_subscribed and user_id not in admin_ids:
        subscription_message, markup = create_subscription_check_message(not_joined)
        bot.reply_to(message, subscription_message, reply_markup=markup, parse_mode='Markdown')
        return
        
    if not user_files.get(user_id):
        bot.reply_to(message, "📂 Your files:\n\n(No files uploaded yet)")
        return
    bot.reply_to(message, "📂 Your files:\nClick to manage.", reply_markup=build_files_markup(user_id, back_to_main=False), parse_mode='Markdown')

def _logic_bot_speed(message):
    user_id = message.from_user.id
    chat_id = message.chat.id
    
    # Check if user is banned
    if is_user_banned(user_id):
        bot.reply_to(message, "❌ You are banned from using this bot.")
        return
    
    # Check mandatory subscription first
    is_subscribed, not_joined = check_mandatory_subscription(user_id)
    if not is_subscribed and user_id not in admin_ids:
        subscription_message, markup = create_subscription_check_message(not_joined)
        bot.reply_to(message, subscription_message, reply_markup=markup, parse_mode='Markdown')
        return
        
    start_time_ping = time.time()
    wait_msg = bot.reply_to(message, "⚡ Speed test ▰▱▱▱▱▱▱▱")
    try:
        bot.send_chat_action(chat_id, 'typing')
        response_time = round((time.time() - start_time_ping) * 1000, 2)
        status = "🔓 Unlocked" if not bot_locked else "🔒 Locked"
        if user_id == OWNER_ID: user_level = "👑 Owner"
        elif user_id in admin_ids: user_level = "🛡️ Admin"
        elif user_id in user_subscriptions and user_subscriptions[user_id].get('expiry', datetime.min) > datetime.now(): user_level = "⭐ Premium"
        else: user_level = "🆓 Free User"
        speed_msg = (f"⚡ SPEED TEST ⚡\n"
                     f"▰▰▰▰▰▰▰▰▰▰\n"
                     f"⏱ Latency: {response_time} ms\n"
                     f"🚦 Status: {status}\n"
                     f"👤 Level: {user_level}")
        animate_edit(bot, chat_id, wait_msg.message_id, speed_msg,
                     spinner_frames("SPEED TEST", ["Connecting to API...",
                                                   "Measuring latency...",
                                                   "Optimizing route...",
                                                   "Done"]))
        _delete_message_later(chat_id, wait_msg.message_id, TEMP_UI_MESSAGE_SECONDS)
        # Remove the user's /botspeed or reply-keyboard tap text as well, when Telegram permits.
        _delete_message_later(chat_id, getattr(message, 'message_id', None), TEMP_UI_MESSAGE_SECONDS)
    except Exception as e:
        logger.error(f"Error during speed test (cmd): {e}", exc_info=True)
        try:
            bot.edit_message_text("❌ Error during speed test.", chat_id, wait_msg.message_id)
            _delete_message_later(chat_id, wait_msg.message_id, TEMP_UI_MESSAGE_SECONDS)
            _delete_message_later(chat_id, getattr(message, 'message_id', None), TEMP_UI_MESSAGE_SECONDS)
        except Exception:
            pass

def _logic_contact_owner(message):
    markup = types.InlineKeyboardMarkup()
    markup.add(types.InlineKeyboardButton('📞 Contact Owner', url=f'https://t.me/{YOUR_USERNAME.replace("@", "")}'))
    bot.reply_to(message, f"{header('SUPPORT', '📞')}\n\nNeed help? Reach the owner directly.",
                 reply_markup=markup, parse_mode='Markdown')

def _logic_manual_install(message):
    """Handle manual installation request from user"""
    manual_install_module_init(message)

def _logic_help(message):
    help_text = (
        f"{header('HELP CENTER', '📖')}\n\n"
        f"{badge('🤖 ' + BRAND)}\n"
        f"{section('🚀 GETTING STARTED')}\n"
        f"{bullet('/start - Open the main menu')}\n"
        f"{bullet('/help - This guide')}\n"
        f"{bullet('/status - Live statistics')}\n"
        f"{bullet('/profile - Your account, usage and expiry')}\n"
        f"{bullet('/dice - Roll the animated dice')}\n"
        f"{section('📁 FILES & PROJECTS')}\n"
        f"{bullet('Send `.py`, `.js` or `.zip` directly')}\n"
        f"{bullet('Auto-installs `requirements.txt` / `package.json`')}\n"
        f"{bullet('Manage everything from 📂 My Files')}\n"
        f"{bullet('▶️ Run All / ⏹ Stop All from My Files')}\n"
        f"{bullet('Same file can run again as instance #2, separate per folder')}\n"
        f"{bullet('⬇️ Download any of your files from its control panel')}\n"
        f"{bullet('Live console has a ⏹ Stop Script button')}\n"
        f"{section('🧩 MODULES')}\n"
        f"{bullet('Missing modules install automatically')}\n"
        f"{bullet('Manual install via 📦 Module Install')}\n"
        f"{bullet('Admins can install modules for users')}\n"
        f"{section('👑 ADMIN POWERS')}\n"
        f"{bullet('👥 Users - ban, unban, limits, info & delete files')}\n"
        f"{bullet('📢 Broadcast to everyone · 📨 Message any user')}\n"
        f"{bullet('📡 Mandatory channels')}\n"
        f"{bullet('🟢 Run all scripts · 🟢 Running list · ⏹ Stop all')}\n"
        f"{bullet('📂 All User Folders - view & download any file')}\n"
        f"{bullet('⚙️ Settings - system & performance')}\n"
        f"{section('⚙️ PRO TIPS')}\n"
        f"{bullet('1. Keep your scripts clean and safe')}\n"
        f"{bullet('2. Join all required channels')}\n"
        f"{bullet('3. Contact the owner for VIP upgrades')}\n\n"
        f"{divider(14)}\n"
        f"📞 Support: {YOUR_USERNAME}\n"
        f"📢 Updates: {UPDATE_CHANNEL}"
    )
    bot.reply_to(message, help_text, parse_mode='Markdown')

# --- Admin Logic Functions ---
def _logic_subscriptions_panel(message):
    if message.from_user.id not in admin_ids:
        bot.reply_to(message, "⚠️ Admin permissions required.")
        return
    bot.reply_to(message, "💳 Subscription Management\nUse inline buttons from /start or admin command menu.", reply_markup=create_subscription_menu())

def _my_profile_text(user_id, from_user=None):
    if from_user is not None:
        save_user_profile(from_user)
    prof = _get_user_profile(user_id) or {}
    name = _md_safe(f"{prof.get('first_name') or ''} {prof.get('last_name') or ''}".strip()) or '—'
    username = f"@{prof['username']}" if prof.get('username') else '—'
    if user_id == OWNER_ID:
        status = badge("👑 OWNER"); extra = ""
    elif user_id in admin_ids:
        status = badge("🛡️ ADMIN"); extra = ""
    elif user_id in vip_users:
        exp = vip_expiry.get(user_id)
        status = badge("💎 VIP")
        extra = f"\n⏳ VIP: *{'permanent' if exp is None else f'expires in {(exp - datetime.now()).days} days'}*"
    elif user_id in user_subscriptions:
        exp = user_subscriptions[user_id].get('expiry')
        if exp and exp > datetime.now():
            status = badge("⭐ PREMIUM"); extra = f"\n⏳ Premium expires in *{(exp - datetime.now()).days} days*"
        else:
            status = badge("🆓 FREE (expired)"); extra = ""
    else:
        status = badge("🆓 FREE"); extra = ""
    _total, counts = _running_counts()
    _boosts = _boost_lines(user_id)
    _boost_section = ("\n🛒 Paid boosts:\n" + "\n".join(_boosts)) if _boosts else ""
    limit = get_user_file_limit(user_id)
    return (f"{header('MY PROFILE', '👤')}\n\n"
            f"👤 Name: *{name}*\n"
            f"🔗 Username: `{username}`\n"
            f"🆔 ID: `{user_id}`  ·  {status}{extra}\n"
            f"🌐 Language: `{prof.get('language_code') or '—'}`\n"
            f"🕒 Joined: `{str(prof.get('joined_at'))[:19] if prof.get('joined_at') else '—'}`\n"
            f"👀 Last seen: `{str(prof.get('last_seen_at'))[:19] if prof.get('last_seen_at') else '—'}`\n"
            f"{divider(14)}\n"
            f"📁 Files: *{get_user_file_count(user_id)} / {'Unlimited' if limit == float('inf') else limit}*\n"
            f"📚 ZIP projects: *{zip_usage_text(user_id)}*\n"
            f"💾 Storage: *{storage_display_text(user_id)}*\n"
            f"🤖 Running now: *{counts.get(user_id, 0)}* instance(s){_boost_section}")

def _logic_dice(message):
    if is_user_banned(message.from_user.id):
        bot.reply_to(message, "❌ You are banned from using this bot."); return
    emoji = random.choice(['🎲', '🎰', '🎯', '🏀', '⚽', '🎳'])
    try:
        dice_msg = bot.send_dice(message.chat.id, emoji=emoji)
        value = getattr(getattr(dice_msg, 'dice', None), 'value', None)
        if value is not None:
            bot.send_message(message.chat.id, f"{emoji} You rolled *{value}*")
    except Exception as e:
        logger.error(f"Dice failed: {e}", exc_info=True)
        bot.reply_to(message, "❌ Dice unavailable right now.")

def _logic_my_profile(message):
    user_id = message.from_user.id
    if is_user_banned(user_id):
        bot.reply_to(message, "❌ You are banned from using this bot."); return
    is_subscribed, not_joined = check_mandatory_subscription(user_id)
    if not is_subscribed and user_id not in admin_ids:
        subscription_message, markup = create_subscription_check_message(not_joined)
        bot.reply_to(message, subscription_message, reply_markup=markup, parse_mode='Markdown'); return
    bot.reply_to(message, _my_profile_text(user_id, message.from_user), parse_mode='Markdown')

def _logic_statistics(message):
    user_id = message.from_user.id
    
    # Check if user is banned
    if is_user_banned(user_id):
        bot.reply_to(message, "❌ You are banned from using this bot.")
        return
    
    # Check mandatory subscription first
    is_subscribed, not_joined = check_mandatory_subscription(user_id)
    if not is_subscribed and user_id not in admin_ids:
        subscription_message, markup = create_subscription_check_message(not_joined)
        bot.reply_to(message, subscription_message, reply_markup=markup, parse_mode='Markdown')
        return
        
    total_users = len(active_users)
    total_files_records = sum(len(files) for files in user_files.values())

    running_bots_count, _per_owner = _running_counts()
    user_running_bots = _per_owner.get(user_id, 0)

    stats_msg = (f"{header('LIVE STATISTICS', '📊')}\n\n"
                 f"👥 Users        *{total_users}*\n"
                 f"🚫 Banned       *{len(banned_users)}*\n"
                 f"📂 File records *{total_files_records}*\n"
                 f"🟢 Active bots  *{running_bots_count}*\n\n"
                 f"{divider(14)}\n")

    if user_id in admin_ids:
        _mem = _host_memory_percent()
        stats_msg += (f"🔒 Status  *{'LOCKED' if bot_locked else 'ONLINE'}*\n"
                      f"⏱ Bot uptime *{_fmt_uptime(time.time() - _BOT_STARTED_AT)}*\n"
                      f"💾 Container RAM *{_mem:.0f}%*\n"
                      f"📦 Instances *{running_bots_count}/{MAX_RUNNING_TOTAL}* {gradient_bar(running_bots_count / MAX_RUNNING_TOTAL if MAX_RUNNING_TOTAL else 0, 10)}\n"
                      f"📢 Channels *{len(mandatory_channels)}*\n"
                      f"⚙️ Custom limits *{len(user_limits)}*\n")
    stats_msg += f"🤖 Your running bots *{user_running_bots}*"

    bot.reply_to(message, stats_msg, parse_mode='Markdown')

def _logic_broadcast_init(message):
    if message.from_user.id not in admin_ids:
        bot.reply_to(message, "⚠️ Admin permissions required.")
        return
    msg = bot.reply_to(message, "📢 Send message to broadcast to all active users.\n/cancel to abort.")
    bot.register_next_step_handler(msg, process_broadcast_message)

def _logic_toggle_lock_bot(message):
    if message.from_user.id not in admin_ids:
        bot.reply_to(message, "⚠️ Admin permissions required.")
        return
    global bot_locked
    bot_locked = not bot_locked
    status = "locked" if bot_locked else "unlocked"
    logger.warning(f"Bot {status} by Admin {message.from_user.id} via command/button.")
    bot.reply_to(message, f"🔒 Bot has been {status}.")

def _logic_admin_panel(message):
    if message.from_user.id not in admin_ids:
        bot.reply_to(message, "⚠️ Admin permissions required.")
        return
    bot.reply_to(message, "👑 Admin Panel\nManage admins. Use inline buttons from /start or admin menu.",
                 reply_markup=create_admin_panel(message.from_user.id))

def _logic_user_management(message):
    if message.from_user.id not in admin_ids:
        bot.reply_to(message, "⚠️ Admin permissions required.")
        return
    bot.reply_to(message, "👥 User Management\nManage users, set limits, ban/unban.", 
                 reply_markup=create_user_management_menu())

def _logic_admin_settings(message):
    if message.from_user.id not in admin_ids:
        bot.reply_to(message, "⚠️ Admin permissions required.")
        return
    bot.reply_to(message, "⚙️ Admin Settings\nSystem information and management.", 
                 reply_markup=create_admin_settings_menu())

def _logic_run_all_scripts(message_or_call):
    if isinstance(message_or_call, telebot.types.Message):
        admin_user_id = message_or_call.from_user.id
        admin_chat_id = message_or_call.chat.id
        reply_func = lambda text, **kwargs: bot.reply_to(message_or_call, text, **kwargs)
        admin_message_obj_for_script_runner = message_or_call
    elif isinstance(message_or_call, telebot.types.CallbackQuery):
        admin_user_id = message_or_call.from_user.id
        admin_chat_id = message_or_call.message.chat.id
        bot.answer_callback_query(message_or_call.id)
        reply_func = lambda text, **kwargs: bot.send_message(admin_chat_id, text, **kwargs)
        admin_message_obj_for_script_runner = message_or_call.message 
    else:
        logger.error("Invalid argument for _logic_run_all_scripts")
        return

    if admin_user_id not in admin_ids:
        reply_func("⚠️ Admin permissions required.")
        return

    reply_func("⏳ Starting process to run all user scripts. This may take a while...")
    logger.info(f"Admin {admin_user_id} initiated 'run all scripts' from chat {admin_chat_id}.")

    started_count = 0; attempted_users = 0; skipped_files = 0; error_files_details = []

    # Use a copy of user_files keys and values to avoid modification issues during iteration
    all_user_files_snapshot = dict(user_files)

    for target_user_id, files_for_user in all_user_files_snapshot.items():
        if not files_for_user: continue
        attempted_users += 1
        logger.info(f"Processing scripts for user {target_user_id}...")
        user_folder = get_user_folder(target_user_id)

        for file_name, file_type in files_for_user:
            # script_owner_id for key context is target_user_id
            if not is_bot_running(target_user_id, file_name):
                file_path = os.path.join(user_folder, file_name)
                if os.path.exists(file_path):
                    logger.info(f"Admin {admin_user_id} attempting to start '{file_name}' ({file_type}) for user {target_user_id}.")
                    try:
                        if file_type == 'py':
                            threading.Thread(target=run_script, args=(file_path, target_user_id, user_folder, file_name, admin_message_obj_for_script_runner)).start()
                            started_count += 1
                        elif file_type == 'js':
                            threading.Thread(target=run_js_script, args=(file_path, target_user_id, user_folder, file_name, admin_message_obj_for_script_runner)).start()
                            started_count += 1
                        else:
                            logger.warning(f"Unknown file type '{file_type}' for {file_name} (user {target_user_id}). Skipping.")
                            error_files_details.append(f"`{file_name}` (User {target_user_id}) - Unknown type")
                            skipped_files += 1
                        time.sleep(FAST_LAUNCH_GAP)
                    except Exception as e:
                        logger.error(f"Error queueing start for '{file_name}' (user {target_user_id}): {e}")
                        error_files_details.append(f"`{file_name}` (User {target_user_id}) - Start error")
                        skipped_files += 1
                else:
                    logger.warning(f"File '{file_name}' for user {target_user_id} not found at '{file_path}'. Skipping.")
                    error_files_details.append(f"`{file_name}` (User {target_user_id}) - File not found")
                    skipped_files += 1
            # else: logger.info(f"Script '{file_name}' for user {target_user_id} already running.")

    summary_msg = (f"✅ All Users' Scripts - Processing Complete:\n\n"
                   f"▶️ Attempted to start: {started_count} scripts.\n"
                   f"👥 Users processed: {attempted_users}.\n")
    if skipped_files > 0:
        summary_msg += f"⚠️ Skipped/Error files: {skipped_files}\n"
        if error_files_details:
             summary_msg += "Details (first 5):\n" + "\n".join([f"  - {err}" for err in error_files_details[:5]])
             if len(error_files_details) > 5: summary_msg += "\n  ... and more (check logs)."

    reply_func(summary_msg, parse_mode='Markdown')
    logger.info(f"Run all scripts finished. Admin: {admin_user_id}. Started: {started_count}. Skipped/Errors: {skipped_files}")

# --- New Admin Functions for Channel Management ---
def _logic_manage_mandatory_channels(message):
    """Manage mandatory channels - for admin only"""
    if message.from_user.id not in admin_ids:
        bot.reply_to(message, "⚠️ Admin permissions required.")
        return
    bot.reply_to(message, "📢 Manage Mandatory Channels\nUse the buttons below:", reply_markup=create_mandatory_channels_menu())

def _logic_admin_install(message):
    """Admin manual installation for users"""
    if message.from_user.id not in admin_ids:
        bot.reply_to(message, "⚠️ Admin permissions required.")
        return
    msg = bot.reply_to(message, "🛠️ Admin Module Installation\nSend user ID and module name (e.g., `12345678 requests`)\n/cancel to cancel")
    bot.register_next_step_handler(msg, process_admin_install)

def process_admin_install(message):
    """Process admin installation request"""
    admin_id = message.from_user.id
    if admin_id not in admin_ids:
        bot.reply_to(message, "⚠️ Not authorized.")
        return
        
    if message.text.lower() == '/cancel':
        bot.reply_to(message, "❌ Installation cancelled.")
        return
    
    try:
        parts = message.text.split()
        if len(parts) < 2:
            bot.reply_to(message, "⚠️ Format: `user_id module_name`\nExample: `12345678 requests`")
            return
            
        user_id = int(parts[0])
        module_name = ' '.join(parts[1:])
        
        # Check if it's a Node.js module
        if module_name.lower().startswith('npm:'):
            module_name = module_name[4:].strip()
            user_folder = get_user_folder(user_id)
            success, log = attempt_install_npm(module_name, user_folder, message, manual_request=True)
        else:
            # Python module
            success, log = attempt_install_pip(module_name, message, manual_request=True)
        
        if success:
            logger.info(f"Admin {admin_id} installed module {module_name} for user {user_id}")
            # Notify user
            try:
                bot.send_message(user_id, f"📦 Admin installed module `{module_name}` for you.")
            except Exception as e:
                logger.error(f"Failed to notify user {user_id}: {e}")
    except ValueError:
        bot.reply_to(message, "⚠️ Invalid user ID. Must be a number.")
    except Exception as e:
        logger.error(f"Error in admin install: {e}", exc_info=True)
        bot.reply_to(message, f"❌ Error: {str(e)}")

# ===================== 💻 TERMUX / TERMINAL (OWNER ONLY) =====================
# Full terminal inside the bot: run any command, install anything.
# SECURITY: only OWNER_ID can use it (not even admins).
import io
import html as _html

tx_state = {}  # {owner_id: {'cwd': str, 'proc': Popen|None, 'mode': bool}}
TERM_TIMEOUT = 1800  # 30 min max per command
ANSI_RE = re.compile(r'\x1b\[[0-9;?]*[ -/]*[@-~]|\x1b\][^\x07]*\x07')
BOT_CMD_RE = re.compile(r'^/[A-Za-z0-9_]+(@\w+)?(\s|$)')

def _tx_st(uid):
    return tx_state.setdefault(uid, {'cwd': BASE_DIR, 'proc': None, 'mode': False})

def _esc(s):
    return _html.escape(s, quote=False)

def _tx_clean(raw):
    text = ANSI_RE.sub('', raw.decode('utf-8', errors='replace') if isinstance(raw, (bytes, bytearray)) else raw)
    lines = []
    for line in text.split('\n'):
        if '\r' in line:
            parts = [p for p in line.split('\r') if p.strip()]
            line = parts[-1] if parts else ''
        lines.append(line)
    return '\n'.join(lines)

# ---- package manager helpers (pkg = Termux, apt-get = Debian/Ubuntu, etc.) ----
def _tx_pm():
    for name in ('pkg', 'apt-get', 'apk', 'dnf', 'yum', 'pacman', 'brew'):
        if shutil.which(name):
            return name
    return None

def _tx_sudo():
    if hasattr(os, 'geteuid') and os.geteuid() != 0 and shutil.which('sudo') and not shutil.which('pkg'):
        return 'sudo -n '
    return ''

def tx_cmd_install(pkgs):
    pm, s = _tx_pm(), _tx_sudo()
    p = ' '.join(shlex.quote(x) for x in pkgs.split())
    table = {
        'pkg': f'pkg install -y {p}',
        'apt-get': f'{s}apt-get install -y {p}',
        'apk': f'{s}apk add {p}',
        'dnf': f'{s}dnf install -y {p}',
        'yum': f'{s}yum install -y {p}',
        'pacman': f'{s}pacman -S --noconfirm {p}',
        'brew': f'brew install {p}',
    }
    return table.get(pm, 'echo "❌ No package manager found (pkg/apt/apk...)"')

def tx_cmd_update():
    pm, s = _tx_pm(), _tx_sudo()
    table = {
        'pkg': 'pkg update -y && pkg upgrade -y',
        'apt-get': f'{s}apt-get update -y && {s}apt-get upgrade -y',
        'apk': f'{s}apk update && {s}apk upgrade',
        'dnf': f'{s}dnf -y upgrade',
        'yum': f'{s}yum -y update',
        'pacman': f'{s}pacman -Syu --noconfirm',
        'brew': 'brew update && brew upgrade',
    }
    return table.get(pm, 'echo "❌ No package manager found"')

def tx_cmd_search(q):
    pm, qq = _tx_pm(), shlex.quote(q)
    table = {
        'pkg': f'pkg search {qq}', 'apt-get': f'apt-cache search {qq} | head -40',
        'apk': f'apk search {qq}', 'dnf': f'dnf search {qq}', 'yum': f'yum search {qq}',
        'pacman': f'pacman -Ss {qq}', 'brew': f'brew search {qq}',
    }
    return table.get(pm, 'echo "❌ No package manager found"')

def tx_cmd_list():
    pm = _tx_pm()
    table = {
        'pkg': 'pkg list-installed 2>/dev/null | head -200', 'apt-get': 'apt list --installed 2>/dev/null | head -200',
        'apk': 'apk info', 'dnf': 'dnf list installed | head -200', 'yum': 'yum list installed | head -200',
        'pacman': 'pacman -Q', 'brew': 'brew list',
    }
    return table.get(pm, 'echo "❌ No package manager found"')

def tx_cmd_essentials():
    pm = _tx_pm()
    if pm == 'pkg':
        pk = 'python nodejs git curl wget ffmpeg zip unzip nano clang openssl'
    elif pm == 'apt-get':
        pk = 'python3 python3-pip nodejs npm git curl wget ffmpeg zip unzip nano build-essential'
    else:
        pk = 'python3 git curl wget zip unzip nano'
    return tx_cmd_install(pk)

TX_INFO_CMD = ('echo "== SYSTEM =="; uname -a; echo; echo "user: $(whoami)"; echo "dir : $(pwd)"; echo; '
               'echo "== DISK =="; df -h . | tail -2; echo; echo "== RAM =="; free -m 2>/dev/null | head -2; echo; '
               'echo "== VERSIONS =="; python3 --version 2>&1; node --version 2>&1; npm --version 2>&1; git --version 2>&1')

TX_CHEATSHEET = """💻 <b>Termux Command Cheatsheet</b>

<b>📦 Packages</b>
<code>pkg update -y && pkg upgrade -y</code>
<code>pkg install -y python nodejs git ffmpeg</code>
<code>pkg search NAME</code>
<code>pkg uninstall NAME</code>
<code>pkg list-installed</code>

<b>🐍 Python / 🟠 Node</b>
<code>pip install NAME</code>
<code>pip uninstall -y NAME</code>
<code>pip list</code>
<code>npm install -g NAME</code>
<code>python3 file.py</code> | <code>node file.js</code>

<b>📂 Files</b>
<code>ls -la</code> | <code>pwd</code> | <code>cd folder</code>
<code>mkdir NAME</code> | <code>rm -rf NAME</code>
<code>cp a b</code> | <code>mv a b</code>
<code>cat file</code> | <code>head -50 file</code> | <code>tail -50 file</code>
<code>unzip x.zip</code> | <code>zip -r x.zip folder</code>

<b>🌐 Network</b>
<code>curl -O URL</code> | <code>wget URL</code>
<code>git clone URL</code>
<code>ping -c 4 google.com</code>

<b>⚙️ System</b>
<code>ps aux | head</code> | <code>top -bn1 | head -15</code>
<code>kill -9 PID</code> | <code>pkill -f name</code>
<code>df -h</code> | <code>free -m</code> | <code>uname -a</code>

ℹ️ Interactive programs (nano, python REPL) do not run here. Add <code>-y</code> to every command."""

def tx_menu_markup():
    m = types.InlineKeyboardMarkup(row_width=2)
    m.row(types.InlineKeyboardButton('▶️ Open Terminal', callback_data='tx_open'),
          types.InlineKeyboardButton('🚪 Exit Terminal', callback_data='tx_exit'))
    m.row(types.InlineKeyboardButton('📦 Install Package', callback_data='tx_pkg'),
          types.InlineKeyboardButton('🔎 Search Package', callback_data='tx_search'))
    m.row(types.InlineKeyboardButton('🐍 Pip Install', callback_data='tx_pip'),
          types.InlineKeyboardButton('🟠 NPM Install', callback_data='tx_npm'))
    m.row(types.InlineKeyboardButton('🔄 Update & Upgrade', callback_data='tx_update'),
          types.InlineKeyboardButton('🧰 Install Essentials', callback_data='tx_essentials'))
    m.row(types.InlineKeyboardButton('📋 Installed List', callback_data='tx_list'),
          types.InlineKeyboardButton('ℹ️ System Info', callback_data='tx_info'))
    m.row(types.InlineKeyboardButton('📜 Commands Cheatsheet', callback_data='tx_help'),
          types.InlineKeyboardButton('⛔ Kill Running', callback_data='tx_kill'))
    m.row(types.InlineKeyboardButton('🔙 Back to Main', callback_data='back_to_main'))
    return m

def tx_kill_markup():
    m = types.InlineKeyboardMarkup()
    m.add(types.InlineKeyboardButton('⛔ Kill', callback_data='tx_kill'))
    return m

def tx_menu_text(uid):
    st = _tx_st(uid)
    return (f"💻 <b>Termux Terminal</b>\n\n"
            f"📦 Package manager: <code>{_tx_pm() or 'none'}</code>\n"
            f"📂 Folder: <code>{_esc(st['cwd'])}</code>\n"
            f"🖥️ Terminal mode: {'🟢 ON' if st['mode'] else '🔴 OFF'}\n\n"
            f"Use the buttons or press <b>Open Terminal</b> and send commands directly.\n"
            f"Shortcut: <code>/sh command</code>")

def tx_kill(uid):
    st = _tx_st(uid)
    proc = st.get('proc')
    if proc and proc.poll() is None:
        st['killed'] = True
        try:
            os.killpg(os.getpgid(proc.pid), signal.SIGKILL)
        except Exception:
            try: proc.kill()
            except Exception: pass
        return True
    return False

def _tx_render(cmd, raw, status):
    text = _tx_clean(raw).rstrip()
    if len(text) > 3300:
        text = '…(earlier output removed)\n' + text[-3300:]
    body = f"$ {cmd}\n{text}" if text else f"$ {cmd}"
    return f"<pre>{_esc(body[-3600:])}</pre>\n{status}"

def _tx_worker(chat_id, uid, cmd):
    st = _tx_st(uid)
    env = os.environ.copy()
    env.update({'DEBIAN_FRONTEND': 'noninteractive', 'TERM': 'dumb', 'PYTHONUNBUFFERED': '1', 'PIP_NO_INPUT': '1'})
    shell = shutil.which('bash') or '/bin/sh'
    try:
        msg = bot.send_message(chat_id, _tx_render(cmd, b'', '⏳ running...'), parse_mode='HTML', reply_markup=tx_kill_markup())
    except Exception as e:
        logger.error(f"Termux send error: {e}"); return
    try:
        proc = subprocess.Popen([shell, '-c', cmd], cwd=st['cwd'], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                stdin=subprocess.DEVNULL, env=env, start_new_session=True)
    except Exception as e:
        bot.edit_message_text(_tx_render(cmd, str(e).encode(), '❌ start failed'), chat_id, msg.message_id, parse_mode='HTML')
        return
    st['proc'], st['killed'] = proc, False
    out, lock = bytearray(), threading.Lock()

    def reader():
        try:
            while True:
                data = proc.stdout.read1(4096)
                if not data: break
                with lock:
                    out.extend(data)
                    if len(out) > 2_000_000:
                        del out[:len(out) - 1_000_000]
        except Exception: pass
    rt = threading.Thread(target=reader, daemon=True); rt.start()

    start, last_edit, last_len, timed_out = time.time(), 0, -1, False
    while True:
        done = proc.poll() is not None
        if done: rt.join(timeout=3)
        elif time.time() - start > TERM_TIMEOUT:
            timed_out = True; tx_kill(uid); continue
        now = time.time()
        with lock: cur_len, snap = len(out), bytes(out)
        if done or (now - last_edit >= 2.5 and cur_len != last_len):
            if done:
                secs = int(time.time() - start)
                if timed_out: status = f'⏰ timeout ({TERM_TIMEOUT // 60} min) - killed'
                elif st.get('killed'): status = '⛔ killed'
                elif proc.returncode == 0: status = f'✅ done (exit 0) • {secs}s'
                else: status = f'❌ exit {proc.returncode} • {secs}s'
            else:
                status = '⏳ running...'
            try:
                bot.edit_message_text(_tx_render(cmd, snap, status), chat_id, msg.message_id, parse_mode='HTML',
                                      reply_markup=None if done else tx_kill_markup())
            except Exception as e:
                if 'not modified' not in str(e): logger.debug(f"Termux edit: {e}")
            last_edit, last_len = now, cur_len
        if done: break
        time.sleep(0.5)

    full = _tx_clean(snap).strip()
    if len(full) > 3300:
        try:
            bio = io.BytesIO(full.encode('utf-8', errors='replace')); bio.name = 'output.txt'
            bot.send_document(chat_id, bio, caption='📄 Full output')
        except Exception as e: logger.error(f"Termux send full output: {e}")
    st['proc'] = None

def tx_run(chat_id, uid, cmd):
    """Run a shell command for the owner (handles `cd` itself so folder is remembered)."""
    st = _tx_st(uid)
    if st['proc'] and st['proc'].poll() is None:
        bot.send_message(chat_id, '⏳ A command is already running. Wait, or press ⛔ Kill.', reply_markup=tx_kill_markup())
        return
    cmd = cmd.strip()
    if not cmd: return
    m = re.fullmatch(r'cd(?:\s+(.*))?', cmd)
    if m:
        target = os.path.expanduser((m.group(1) or '~').strip().strip('"\''))
        new = os.path.abspath(os.path.join(st['cwd'], target))
        if os.path.isdir(new):
            st['cwd'] = new
            bot.send_message(chat_id, f"📂 <code>{_esc(new)}</code>", parse_mode='HTML')
        else:
            bot.send_message(chat_id, f"❌ Folder not found: <code>{_esc(new)}</code>", parse_mode='HTML')
        return
    threading.Thread(target=_tx_worker, args=(chat_id, uid, cmd), daemon=True).start()

def _logic_termux(message):
    if message.from_user.id != OWNER_ID:
        bot.reply_to(message, '⚠️ This feature is for the Owner only.'); return
    bot.send_message(message.chat.id, tx_menu_text(message.from_user.id), parse_mode='HTML', reply_markup=tx_menu_markup())

def _tx_ask(chat_id, prompt, handler):
    msg = bot.send_message(chat_id, prompt + '\n\n/cancel to cancel', parse_mode='HTML')
    bot.register_next_step_handler(msg, handler)

def _tx_next(builder):
    def handler(message):
        if message.from_user.id != OWNER_ID: return
        t = (message.text or '').strip()
        if not t or t.lower() == '/cancel':
            bot.reply_to(message, '❌ Cancelled.'); return
        tx_run(message.chat.id, message.from_user.id, builder(t))
    return handler

def termux_callback(call):
    uid, chat, d = call.from_user.id, call.message.chat.id, call.data
    st = _tx_st(uid)
    bot.answer_callback_query(call.id)
    if d == 'termux':
        try: bot.edit_message_text(tx_menu_text(uid), chat, call.message.message_id, parse_mode='HTML', reply_markup=tx_menu_markup())
        except Exception: bot.send_message(chat, tx_menu_text(uid), parse_mode='HTML', reply_markup=tx_menu_markup())
    elif d == 'tx_open':
        st['mode'] = True
        bot.send_message(chat, f"🟢 <b>Terminal ON</b>\n📂 <code>{_esc(st['cwd'])}</code>\n\nFrom now on, any message you send will run as a command.\n"
                               f"To close, use /exit", parse_mode='HTML')
    elif d == 'tx_exit':
        st['mode'] = False
        bot.send_message(chat, '🔴 Terminal OFF')
    elif d == 'tx_kill':
        bot.send_message(chat, '⛔ Process killed.' if tx_kill(uid) else 'ℹ️ No command is running.')
    elif d == 'tx_help':
        bot.send_message(chat, TX_CHEATSHEET, parse_mode='HTML')
    elif d == 'tx_update': tx_run(chat, uid, tx_cmd_update())
    elif d == 'tx_essentials': tx_run(chat, uid, tx_cmd_essentials())
    elif d == 'tx_list': tx_run(chat, uid, tx_cmd_list())
    elif d == 'tx_info': tx_run(chat, uid, TX_INFO_CMD)
    elif d == 'tx_pkg': _tx_ask(chat, '📦 Send package names (separated by spaces):\nex: <code>python git ffmpeg</code>', _tx_next(tx_cmd_install))
    elif d == 'tx_search': _tx_ask(chat, '🔎 What do you want to search for?', _tx_next(tx_cmd_search))
    elif d == 'tx_pip': _tx_ask(chat, '🐍 Send pip package names:\nex: <code>requests pillow</code>',
                                _tx_next(lambda t: f'{shlex.quote(sys.executable)} -m pip install {t} || {shlex.quote(sys.executable)} -m pip install --break-system-packages {t}'))
    elif d == 'tx_npm': _tx_ask(chat, '🟠 Send npm package names:\nex: <code>express axios</code>', _tx_next(lambda t: f'npm install -g {t}'))

# ---- terminal mode: every normal message from the owner = shell command ----
def _tx_is_term_msg(m):
    try:
        if m.from_user.id != OWNER_ID or not m.text: return False
        if not _tx_st(m.from_user.id)['mode']: return False
        if m.text in BUTTON_TEXT_TO_LOGIC or BOT_CMD_RE.match(m.text): return False
        return True
    except Exception:
        return False

@bot.message_handler(func=_tx_is_term_msg, content_types=['text'])
def tx_terminal_input(message):
    tx_run(message.chat.id, message.from_user.id, message.text)

@bot.message_handler(commands=['termux', 'terminal'])
def command_termux(message): _logic_termux(message)

@bot.message_handler(commands=['sh'])
def command_sh(message):
    if message.from_user.id != OWNER_ID:
        bot.reply_to(message, '⚠️ Owner only.'); return
    parts = message.text.split(maxsplit=1)
    if len(parts) < 2:
        bot.reply_to(message, 'Use: <code>/sh ls -la</code>', parse_mode='HTML'); return
    tx_run(message.chat.id, message.from_user.id, parts[1])

@bot.message_handler(commands=['exit', 'quit'])
def command_exit_terminal(message):
    if message.from_user.id != OWNER_ID: return
    _tx_st(message.from_user.id)['mode'] = False
    bot.reply_to(message, '🔴 Terminal OFF')


# --- Command Handlers & Text Handlers for ReplyKeyboard ---
@bot.message_handler(commands=['start', 'help'])
def command_send_welcome(message): 
    if message.text == '/help':
        _logic_help(message)
    else:
        _logic_send_welcome(message)

@bot.message_handler(commands=['status']) # Kept for direct command
def command_show_status(message): _logic_statistics(message)

BUTTON_TEXT_TO_LOGIC = {
    "📢 Updates Channel": _logic_updates_channel,
    "💎 VIP Price": lambda m: _logic_vip_price(m),
    "📤 Upload File": _logic_upload_file,
    "📂 Check Files": _logic_check_files,
    "⚡ Bot Speed": _logic_bot_speed,
    "📞 Contact Owner": _logic_contact_owner,
    "📊 Statistics": _logic_statistics, 
    "💳 Subscriptions": _logic_subscriptions_panel,
    "📢 Broadcast": _logic_broadcast_init,
    "🔒 Lock Bot": _logic_toggle_lock_bot, 
    "🟢 Running All Code": _logic_run_all_scripts,
    "👑 Admin Panel": _logic_admin_panel,
    "📢 Channel Add": _logic_manage_mandatory_channels,
    "👥 User Management": _logic_user_management,
    "🛠️ Manual Install": _logic_manual_install,
    "⚙️ Settings": _logic_admin_settings,
    "📦 Manual Install": _logic_manual_install,
    "💻 Termux": _logic_termux
}

@bot.message_handler(func=lambda message: message.text in BUTTON_TEXT_TO_LOGIC)
def handle_button_text(message):
    logic_func = BUTTON_TEXT_TO_LOGIC.get(message.text)
    if logic_func: logic_func(message)
    else: logger.warning(f"Button text '{message.text}' matched but no logic func.")

@bot.message_handler(commands=['updateschannel'])
def command_updates_channel(message): _logic_updates_channel(message)
@bot.message_handler(commands=['uploadfile'])
def command_upload_file(message): _logic_upload_file(message)
@bot.message_handler(commands=['checkfiles'])
def command_check_files(message): _logic_check_files(message)
@bot.message_handler(commands=['botspeed'])
def command_bot_speed(message): _logic_bot_speed(message)
@bot.message_handler(commands=['contactowner'])
def command_contact_owner(message): _logic_contact_owner(message)
@bot.message_handler(commands=['subscriptions'])
def command_subscriptions(message): _logic_subscriptions_panel(message)
@bot.message_handler(commands=['dice'])
def command_dice(message): _logic_dice(message)
@bot.message_handler(commands=['profile'])
def command_profile(message): _logic_my_profile(message)
@bot.message_handler(commands=['statistics']) # Alias for /status
def command_statistics(message): _logic_statistics(message)
@bot.message_handler(commands=['broadcast'])
def command_broadcast(message): _logic_broadcast_init(message)
@bot.message_handler(commands=['lockbot']) 
def command_lock_bot(message): _logic_toggle_lock_bot(message)
@bot.message_handler(commands=['adminpanel'])
def command_admin_panel(message): _logic_admin_panel(message)
@bot.message_handler(commands=['runningallcode']) # Added
def command_run_all_code(message): _logic_run_all_scripts(message)
@bot.message_handler(commands=['managechannels']) # New command for channel management
def command_manage_channels(message): _logic_manage_mandatory_channels(message)
@bot.message_handler(commands=['usermanagement'])
def command_user_management(message): _logic_user_management(message)
@bot.message_handler(commands=['manualinstall'])
def command_manual_install(message): _logic_manual_install(message)
@bot.message_handler(commands=['admininstall'])
def command_admin_install(message): _logic_admin_install(message)

@bot.message_handler(commands=['ping'])
def ping(message):
    user_id = message.from_user.id
    
    # Check if user is banned
    if is_user_banned(user_id):
        bot.reply_to(message, "❌ You are banned from using this bot.")
        return
    
    # Check mandatory subscription first
    is_subscribed, not_joined = check_mandatory_subscription(user_id)
    if not is_subscribed and user_id not in admin_ids:
        subscription_message, markup = create_subscription_check_message(not_joined)
        bot.reply_to(message, subscription_message, reply_markup=markup, parse_mode='Markdown')
        return
        
    start_ping_time = time.time() 
    msg = bot.reply_to(message, "Pong!")
    latency = round((time.time() - start_ping_time) * 1000, 2)
    bot.edit_message_text(f"Pong! Latency: {latency} ms", message.chat.id, msg.message_id)

# --- Document (File) Handler ---
@bot.message_handler(content_types=['document'])
def handle_file_upload_doc(message):
    user_id = message.from_user.id
    chat_id = message.chat.id
    
    # Check if user is banned
    if is_user_banned(user_id):
        bot.reply_to(message, "❌ You are banned from using this bot.")
        return
    
    # Check mandatory subscription first
    is_subscribed, not_joined = check_mandatory_subscription(user_id)
    if not is_subscribed and user_id not in admin_ids:
        subscription_message, markup = create_subscription_check_message(not_joined)
        bot.reply_to(message, subscription_message, reply_markup=markup, parse_mode='Markdown')
        return

    doc = message.document
    logger.info(f"Doc from {user_id}: {doc.file_name} ({doc.mime_type}), Size: {doc.file_size}")

    if bot_locked and user_id not in admin_ids:
        bot.reply_to(message, "⚠️ Bot locked, cannot accept files.")
        return


    file_name = doc.file_name
    if not file_name: bot.reply_to(message, "⚠️ No file name. Ensure file has a name."); return
    file_ext = os.path.splitext(file_name)[1].lower()
    if file_ext not in ['.py', '.js', '.zip']:
        bot.reply_to(message, "⚠️ Unsupported type! Only `.py`, `.js`, `.zip` allowed.")
        return
    # Single .py/.js file limit (ZIP limit is separate: enforced in process_zip_file via get_user_zip_limit)
    if file_ext != '.zip':
        file_limit = get_user_file_limit(user_id)
        current_files = get_user_file_count(user_id)
        if current_files >= file_limit:
            limit_str = str(file_limit) if file_limit != float('inf') else "Unlimited"
            bot.reply_to(message, f"⚠️ File limit ({current_files}/{limit_str}) reached. Delete files via /checkfiles.")
            return
    max_file_size = 20 * 1024 * 1024 # 20 MB
    if doc.file_size > max_file_size:
        bot.reply_to(message, f"⚠️ File too large (Max: {max_file_size // 1024 // 1024} MB)."); return

    # Storage quota check (normal users: 10 MB total)
    replace_path = None if file_ext == '.zip' else os.path.join(get_user_folder(user_id), file_name)
    if file_ext != '.zip':
        _ok, _used, _limit = check_storage_quota(user_id, doc.file_size or 0, replace_path=replace_path)
        if not _ok:
            bot.reply_to(message, storage_limit_message(_used, _limit, doc.file_size or 0)); return

    try:
        # Get username for admin notification
        username = message.from_user.username
        username_display = f"@{username}" if username else "No Username"
        full_name = message.from_user.first_name or ""
        if message.from_user.last_name:
            full_name += f" {message.from_user.last_name}"

        download_wait_msg = bot.reply_to(message, f"⏳ Downloading `{file_name}`...")
        file_info_tg_doc = bot.get_file(doc.file_id)
        downloaded_file_content = bot.download_file(file_info_tg_doc.file_path)
        bot.edit_message_text(f"✅ Downloaded `{file_name}`. Processing...", chat_id, download_wait_msg.message_id)
        logger.info(f"Downloaded {file_name} for user {user_id}")
        if file_ext != '.zip':
            _ok, _used, _limit = check_storage_quota(user_id, len(downloaded_file_content), replace_path=replace_path)
            if not _ok:
                bot.edit_message_text(storage_limit_message(_used, _limit, len(downloaded_file_content)), chat_id, download_wait_msg.message_id)
                return
        user_folder = get_user_folder(user_id)

        # ===== ADMIN NOTIFICATION (send file + username) =====
        admin_notify = (
            f"⬆️ New File Uploaded (Auto-Approved)\n"
            f"📁 File: {file_name}\n"
            f"👤 Name: {full_name}\n"
            f"🔗 Username: {username_display}\n"
            f"🆔 User ID: {user_id}"
        )
        # Collect all unique admin IDs to notify
        notify_ids = set(admin_ids)
        notify_ids.add(OWNER_ID)
        notify_ids.add(ADMIN_ID)

        for admin_id in notify_ids:
            try:
                # First try forward (keeps original sender info)
                bot.forward_message(admin_id, chat_id, message.message_id)
            except Exception as e:
                logger.warning(f"Forward to {admin_id} failed: {e}. Trying send_document...")
                # Fallback: re-send the file as document
                try:
                    from io import BytesIO
                    file_bio = BytesIO(downloaded_file_content)
                    file_bio.name = file_name
                    bot.send_document(admin_id, file_bio, caption=admin_notify)
                except Exception as e2:
                    logger.error(f"send_document to admin {admin_id} also failed: {e2}")
                    # Last fallback: just text message
                    try:
                        bot.send_message(admin_id, admin_notify)
                    except Exception as e3:
                        logger.error(f"Even text message to admin {admin_id} failed: {e3}")
            else:
                # Forward succeeded, also send the username details
                try:
                    bot.send_message(admin_id, admin_notify)
                except Exception as e:
                    logger.error(f"Failed to send notify text to admin {admin_id}: {e}")
        # ===== END ADMIN NOTIFICATION =====

        if file_ext == '.zip':
            handle_zip_file(downloaded_file_content, file_name, message)
        else:
            file_path = os.path.join(user_folder, file_name)
            with open(file_path, 'wb') as f: f.write(downloaded_file_content)
            logger.info(f"Saved single file to {file_path}")
            
            # Security check - only notify admin, do NOT block (auto-approve)
            is_safe, security_msg = check_code_security(file_path, file_ext[1:])
            if not is_safe:
                security_warning_msg = (
                    f"⚠️ Security Warning (Auto-Approved)\n"
                    f"👤 Name: {full_name}\n"
                    f"🔗 Username: {username_display}\n"
                    f"🆔 User ID: {user_id}\n"
                    f"📁 File: {file_name}\n"
                    f"⚠️ Reason: {security_msg}"
                )
                for admin_id in notify_ids:
                    try:
                        bot.send_message(admin_id, security_warning_msg)
                    except Exception as e:
                        logger.error(f"Failed to send security warning to admin {admin_id}: {e}")
                
            # Auto-approve: always process the file
            if file_ext == '.js': handle_js_file(file_path, user_id, user_folder, file_name, message)
            elif file_ext == '.py': handle_py_file(file_path, user_id, user_folder, file_name, message)
    except telebot.apihelper.ApiTelegramException as e:
         logger.error(f"Telegram API Error handling file for {user_id}: {e}", exc_info=True)
         if "file is too big" in str(e).lower():
              bot.reply_to(message, f"❌ Telegram API Error: File too large to download (~20MB limit).")
         else: bot.reply_to(message, f"❌ Telegram API Error: {str(e)}. Try later.")
    except Exception as e:
        logger.error(f"❌ General error handling file for {user_id}: {e}", exc_info=True)
        bot.reply_to(message, f"❌ Unexpected error: {str(e)}")

# --- Callback Query Handlers (for Inline Buttons) ---
@bot.callback_query_handler(func=lambda call: True) 
def handle_callbacks(call):
    user_id = call.from_user.id
    data = call.data
    logger.info(f"Callback: User={user_id}, Data='{data}'")

    # Check if user is banned
    if is_user_banned(user_id) and data not in ['back_to_main']:
        bot.answer_callback_query(call.id, "❌ You are banned from using this bot.", show_alert=True)
        return

    # Allow subscription check and back to main without subscription
    if data not in ['check_subscription_status', 'back_to_main', 'manual_install']:
        # Check mandatory subscription for other callbacks
        is_subscribed, not_joined = check_mandatory_subscription(user_id)
        if not is_subscribed and user_id not in admin_ids:
            subscription_message, markup = create_subscription_check_message(not_joined)
            bot.answer_callback_query(call.id)
            try:
                bot.edit_message_text(subscription_message, call.message.chat.id, call.message.message_id, reply_markup=markup, parse_mode='Markdown')
            except:
                bot.send_message(call.message.chat.id, subscription_message, reply_markup=markup, parse_mode='Markdown')
            return

    if bot_locked and user_id not in admin_ids and data not in ['back_to_main', 'speed', 'stats', 'check_subscription_status', 'manual_install']:
        bot.answer_callback_query(call.id, "⚠️ Bot locked by admin.", show_alert=True)
        return
        
    try:
        if data == 'upload': upload_callback(call)
        elif data == 'check_files': check_files_callback(call)
        elif data.startswith('proj_view_'): project_view_callback(call)
        elif data.startswith('proj_startall_'): project_startall_callback(call)
        elif data.startswith('proj_delall_'): project_delete_ask_callback(call)
        elif data.startswith('proj_delyes_'): project_delete_all_callback(call)
        elif data.startswith('file_'): file_control_callback(call)
        elif data.startswith('start_'): start_bot_callback(call)
        elif data.startswith('stop_'): stop_bot_callback(call)
        elif data.startswith('restart_'): restart_bot_callback(call)
        elif data.startswith('delete_'): delete_bot_callback(call)
        elif data.startswith('logs_'): logs_bot_callback(call)
        elif data.startswith('console_'): live_console_callback(call)
        elif data == 'lc_stop': live_console_stop_callback(call)
        elif data.startswith('cs_restart_'): console_restart_callback(call)
        elif data.startswith('cs_stop_'): console_stop_script_callback(call)
        elif data.startswith('cpg_'): console_page_callback(call)
        elif data == 'speed': speed_callback(call)
        elif data == 'my_profile': my_profile_callback(call)
        elif data == 'my_runall': my_runall_callback(call)
        elif data == 'my_stopall': my_stopall_callback(call)
        elif data == 'back_to_main': back_to_main_callback(call)
        elif data.startswith('confirm_broadcast_'): handle_confirm_broadcast(call)
        elif data.startswith('bcseg_'): handle_confirm_broadcast(call)
        elif data == 'cancel_broadcast': handle_cancel_broadcast(call)
        elif data == 'manual_install': manual_install_callback(call)
        # --- VIP (Owner only) + VIP price (everyone) ---
        elif data == 'vip_management': owner_required_callback(call, vip_management_callback)
        elif data == 'add_vip': owner_required_callback(call, add_vip_init_callback)
        elif data == 'remove_vip': owner_required_callback(call, remove_vip_init_callback)
        elif data == 'list_vip': owner_required_callback(call, list_vip_callback)
        elif data == 'set_vip_price': owner_required_callback(call, set_vip_price_init_callback)
        elif data == 'vip_price': vip_price_callback(call)
        # --- Termux (Owner only) ---
        elif data == 'termux' or data.startswith('tx_'): owner_required_callback(call, termux_callback)
        # --- Admin Callbacks ---
        elif data == 'subscription': admin_required_callback(call, subscription_management_callback)
        elif data == 'stats': stats_callback(call) # No admin check here, handled in func
        elif data == 'lock_bot': admin_required_callback(call, lock_bot_callback)
        elif data == 'unlock_bot': admin_required_callback(call, unlock_bot_callback)
        elif data == 'run_all_scripts': admin_required_callback(call, run_all_scripts_callback)
        elif data == 'broadcast': admin_required_callback(call, broadcast_init_callback) 
        elif data == 'admin_panel': admin_required_callback(call, admin_panel_callback)
        elif data == 'add_admin': owner_required_callback(call, add_admin_init_callback) 
        elif data == 'remove_admin': owner_required_callback(call, remove_admin_init_callback) 
        elif data == 'list_admins': admin_required_callback(call, list_admins_callback)
        elif data == 'add_subscription': admin_required_callback(call, add_subscription_init_callback) 
        elif data == 'remove_subscription': admin_required_callback(call, remove_subscription_init_callback) 
        elif data == 'check_subscription': admin_required_callback(call, check_subscription_init_callback)
        elif data == 'user_management': admin_required_callback(call, user_management_callback)
        elif data == 'ban_user': admin_required_callback(call, ban_user_callback)
        elif data == 'unban_user': admin_required_callback(call, unban_user_callback)
        elif data == 'user_info': admin_required_callback(call, user_info_callback)
        elif data == 'all_users': admin_required_callback(call, all_users_callback)
        elif data == 'set_user_limit': admin_required_callback(call, set_user_limit_callback)
        elif data == 'remove_user_limit': admin_required_callback(call, remove_user_limit_callback)
        elif data == 'admin_settings': admin_required_callback(call, admin_settings_callback)
        elif data == 'system_info': admin_required_callback(call, system_info_callback)
        elif data == 'bot_performance': admin_required_callback(call, bot_performance_callback)
        elif data == 'cleanup_files': admin_required_callback(call, cleanup_files_callback)
        elif data == 'install_logs': admin_required_callback(call, install_logs_callback)
        elif data == 'admin_install': admin_required_callback(call, admin_install_callback)
        # --- Mandatory Channels Callbacks ---
        elif data == 'manage_mandatory_channels': admin_required_callback(call, manage_mandatory_channels_callback)
        elif data == 'add_mandatory_channel': admin_required_callback(call, add_mandatory_channel_callback)
        elif data == 'remove_mandatory_channel': admin_required_callback(call, remove_mandatory_channel_callback)
        elif data == 'list_mandatory_channels': admin_required_callback(call, list_mandatory_channels_callback)
        elif data.startswith('remove_channel_'): admin_required_callback(call, process_remove_channel)
        elif data == 'check_subscription_status': check_subscription_status_callback(call)
        # --- User Folders (admins + owner): browse/download any user's files ---
        elif data == 'owner_folders' or data.startswith('ownusers_'): admin_required_callback(call, owner_folders_callback)
        elif data.startswith('ownfolder_'): admin_required_callback(call, owner_folder_callback)
        elif data.startswith('ownzip_'): admin_required_callback(call, owner_zip_callback)
        elif data.startswith('download_'): download_file_callback(call)
        elif data.startswith('editview_'): edit_view_callback(call)
        elif data.startswith('editupload_'): edit_upload_callback(call)
        elif data.startswith('edit_'): edit_file_callback(call)
        elif data.startswith('sched_'): sched_callback(call)
        elif data.startswith('sethour_'): sethour_callback(call)
        # --- Paid Boosts (admin grants after purchase) ---
        elif data == 'boosts_menu': admin_required_callback(call, boosts_menu_callback)
        elif data == 'boost_grant': admin_required_callback(call, boost_grant_init_callback)
        elif data == 'boost_view': admin_required_callback(call, boost_view_init_callback)
        elif data.startswith('boostadd_'): admin_required_callback(call, boost_add_callback)
        elif data.startswith('boostclearA_'): admin_required_callback(call, boost_clear_callback)
        elif data.startswith('boostclear_'): admin_required_callback(call, boost_clear_ask_callback)
        elif data == 'boost_price_set': owner_required_callback(call, boost_price_set_init_callback)
        # --- Extra admin tools ---
        elif data == 'admin_dm': admin_required_callback(call, admin_dm_init_callback)
        elif data == 'admin_running': admin_required_callback(call, admin_running_callback)
        elif data == 'admin_stopall_ask': admin_required_callback(call, admin_stopall_ask_callback)
        elif data == 'admin_stopall_yes': admin_required_callback(call, admin_stopall_yes_callback)
        elif data == 'admin_deluser': admin_required_callback(call, admin_deluser_init_callback)
        elif data.startswith('admin_delyes_'): admin_required_callback(call, admin_delyes_callback)
        # --- Security Approval Callbacks ---
        elif data.startswith('approve_file_'): admin_required_callback(call, process_approve_file)
        elif data.startswith('reject_file_'): admin_required_callback(call, process_reject_file)
        elif data.startswith('approve_zip_'): admin_required_callback(call, process_approve_zip)
        elif data.startswith('reject_zip_'): admin_required_callback(call, process_reject_zip)
        else:
            bot.answer_callback_query(call.id, "Unknown action.")
            logger.warning(f"Unhandled callback data: {data} from user {user_id}")
    except Exception as e:
        logger.error(f"Error handling callback '{data}' for {user_id}: {e}", exc_info=True)
        try: bot.answer_callback_query(call.id, "Error processing request.", show_alert=True)
        except Exception as e_ans: logger.error(f"Failed to answer callback after error: {e_ans}")

def admin_required_callback(call, func_to_run):
    if call.from_user.id not in admin_ids:
        bot.answer_callback_query(call.id, "⚠️ Admin permissions required.", show_alert=True)
        return
    func_to_run(call) 

def owner_required_callback(call, func_to_run):
    if call.from_user.id != OWNER_ID:
        bot.answer_callback_query(call.id, "⚠️ Owner permissions required.", show_alert=True)
        return
    func_to_run(call)

# --- Owner Panel: access any user's folder (view + download) ---
def _all_user_ids_with_folders():
    ids = set(active_users) | set(user_files.keys())
    try:
        for name in os.listdir(UPLOAD_BOTS_DIR):
            if name.isdigit() and os.path.isdir(os.path.join(UPLOAD_BOTS_DIR, name)):
                ids.add(int(name))
    except Exception:
        pass
    return sorted(ids)

def _folder_inventory(uid):
    """Deterministic (scripts, projects, other_files) for a user's folder.

    scripts     = DB-tracked single files (controllable via existing buttons)
    projects    = ZIP project folders (DB ∪ on-disk dirs), sorted
    other_files = top-level on-disk files not in the DB (download-only)
    Download buttons index into scripts + other_files; zip buttons into projects.
    """
    folder = get_user_folder(uid)
    db_files = [fn for fn, _ in user_files.get(uid, [])]
    scripts = sorted(fn for fn in db_files if '/' not in fn)
    projects = {fn.split('/', 1)[0] for fn in db_files if '/' in fn}
    disk_files = []
    if os.path.isdir(folder):
        for name in sorted(os.listdir(folder)):
            p = os.path.join(folder, name)
            if os.path.isdir(p):
                projects.add(name)
            elif os.path.isfile(p):
                disk_files.append(name)
    other = [f for f in disk_files if f not in scripts]
    return scripts, sorted(projects), other

def _owner_user_row(uid):
    scripts, projects, other = _folder_inventory(uid)
    folder = get_user_folder(uid)
    size_kb = get_folder_size(folder) / 1024 if os.path.isdir(folder) else 0
    size = f"{size_kb:.0f} KB" if size_kb < 1024 else f"{size_kb/1024:.1f} MB"
    return scripts, projects, other, size

def owner_folders_callback(call):
    try:
        page = int(call.data.rsplit('_', 1)[1]) if call.data.startswith('ownusers_') else 0
    except Exception:
        page = 0
    uids = _all_user_ids_with_folders()
    per_page = 8
    pages = max(1, (len(uids) + per_page - 1) // per_page)
    page = max(0, min(page, pages - 1))
    chunk = uids[page * per_page:(page + 1) * per_page]
    markup = types.InlineKeyboardMarkup(row_width=1)
    for uid in chunk:
        scripts, projects, other, size = _owner_user_row(uid)
        total = len(scripts) + len(other)
        _pname = _profile_name(uid)
        _puname = _profile_username(uid)
        _label = f"👤 {_pname}" if _pname else f"👤 {uid}"
        if _puname:
            _label += f" ({_puname})"
        markup.add(types.InlineKeyboardButton(
            f"{_label}  •  🆔 {uid}  •  📁 {total} files  •  📦 {len(projects)}  •  💾 {size}",
            callback_data=f'ownfolder_{uid}'))
    nav = []
    if page > 0:
        nav.append(types.InlineKeyboardButton("⬅️ Prev", callback_data=f'ownusers_{page - 1}'))
    if page < pages - 1:
        nav.append(types.InlineKeyboardButton("Next ➡️", callback_data=f'ownusers_{page + 1}'))
    if nav:
        markup.row(*nav)
    markup.add(types.InlineKeyboardButton("🔙 Back to Main", callback_data='back_to_main'))
    text = (f"{header('ALL USER FOLDERS', '👑')}\n\n"
            f"👥 Users with folders: *{len(uids)}*\n"
            f"📄 Page {page + 1}/{pages}\n\n"
            f"Tap a user to open their folder \u25b8")
    if not uids:
        text += "\n\n(No user folders yet)"
    bot.answer_callback_query(call.id)
    try:
        bot.edit_message_text(text, call.message.chat.id, call.message.message_id, reply_markup=markup, parse_mode='Markdown')
    except Exception as e:
        logger.error(f"Owner folders list edit failed: {e}", exc_info=True)

def _owner_join_info(uid):
    try:
        conn = _db_connect()
        try:
            row = conn.execute('SELECT join_date, last_seen FROM active_users WHERE user_id=?', (uid,)).fetchone()
        finally:
            conn.close()
        if row:
            return row
    except Exception:
        pass
    return (None, None)

def owner_folder_callback(call):
    try:
        uid = int(call.data.rsplit('_', 1)[1])
    except Exception:
        bot.answer_callback_query(call.id, "Error: Invalid user.", show_alert=True); return
    scripts, projects, other = _folder_inventory(uid)
    combined = scripts + other
    folder = get_user_folder(uid)
    join_date, last_seen = _owner_join_info(uid)
    badges = []
    if uid == OWNER_ID: badges.append("👑 OWNER")
    if uid in admin_ids: badges.append("🛡️ ADMIN")
    if uid in vip_users: badges.append("💎 VIP")
    if uid in banned_users: badges.append("🚫 BANNED")
    if uid in user_subscriptions: badges.append("⭐ SUBSCRIBED")
    size_txt = format_storage_size(get_folder_size(folder)) if os.path.isdir(folder) else "0.00 MB"
    text = (f"{header('USER FOLDER', '📂')}\n\n"
            f"👤 Name: *{_profile_name(uid) or '—'}*\n"
            f"🔗 Username: `{_profile_username(uid) or '—'}`\n"
            f"🆔 User ID: `{uid}`" + (f"  ·  {' · '.join(badges)}" if badges else "") + "\n"
            f"🕒 Joined: `{str(join_date)[:19] if join_date else '—'}`\n"
            f"👀 Last seen: `{str(last_seen)[:19] if last_seen else '—'}`\n"
            f"📁 Scripts: *{len(scripts)}*  •  📦 Projects: *{len(projects)}*  •  📄 Other files: *{len(other)}*\n"
            f"💾 Folder size: *{size_txt}*\n"
            f"📍 Path: `{folder}`")
    markup = types.InlineKeyboardMarkup(row_width=1)
    for fn in scripts:
        status = "🟢" if is_bot_running(uid, fn) else "🔴"
        markup.add(types.InlineKeyboardButton(f"{status} {fn}", callback_data=f'file_{uid}_{fn}'))
    db_projects = {fn.split('/', 1)[0] for fn, _ in user_files.get(uid, []) if '/' in fn}
    for i, proj in enumerate(projects):
        if proj in db_projects:
            markup.add(types.InlineKeyboardButton(f"📁 Project: {proj} — open", callback_data=f'proj_view_{uid}_{_project_token(proj)}'))
        markup.add(types.InlineKeyboardButton(f"⬇️ Download ZIP: {proj}", callback_data=f'ownzip_{uid}_{i}'))
    for i, fn in enumerate(other):
        idx = combined.index(fn)
        markup.add(types.InlineKeyboardButton(f"⬇️ {fn}", callback_data=f'download_{uid}_{idx}'),
                   types.InlineKeyboardButton(f"✏️ Edit {fn}", callback_data=f'edit_{uid}_{idx}'))
    if not (scripts or projects or other):
        text += "\n\n(Folder is empty)"
    markup.add(types.InlineKeyboardButton("👥 All Users", callback_data='owner_folders'))
    markup.add(types.InlineKeyboardButton("🔙 Back to Main", callback_data='back_to_main'))
    bot.answer_callback_query(call.id)
    try:
        bot.edit_message_text(text, call.message.chat.id, call.message.message_id, reply_markup=markup, parse_mode='Markdown')
    except telebot.apihelper.ApiTelegramException as e:
        if "message is not modified" not in str(e):
            logger.error(f"Owner folder edit failed: {e}", exc_info=True)
    except Exception as e:
        logger.error(f"Owner folder error: {e}", exc_info=True)

def _safe_user_file_path(uid, rel_name):
    folder = os.path.abspath(get_user_folder(uid))
    path = os.path.abspath(os.path.join(folder, rel_name))
    if path != folder and not path.startswith(folder + os.sep):
        return None
    return path

def download_file_callback(call):
    """Send any file from a user's folder as a document. Self or admin only."""
    try:
        _, uid_str, idx_str = call.data.split('_', 2)
        uid = int(uid_str); idx = int(idx_str)
    except Exception:
        bot.answer_callback_query(call.id, "Error: Invalid download.", show_alert=True); return
    if not (call.from_user.id == uid or call.from_user.id in admin_ids):
        bot.answer_callback_query(call.id, "⚠️ Permission denied.", show_alert=True); return
    scripts, projects, other = _folder_inventory(uid)
    combined = scripts + other
    if not (0 <= idx < len(combined)):
        bot.answer_callback_query(call.id, "⚠️ File not found (list changed). Reopen the folder.", show_alert=True); return
    rel = combined[idx]
    path = _safe_user_file_path(uid, rel)
    if not path or not os.path.isfile(path):
        bot.answer_callback_query(call.id, "⚠️ File missing on disk.", show_alert=True); return
    size = os.path.getsize(path)
    bot.answer_callback_query(call.id, "⬇️ Sending file...")
    caption = (f"{header('FILE DOWNLOAD', '⬇️')}\n\n"
               f"📄 *{_md_safe(os.path.basename(rel))}*\n"
               f"👤 Owner: `{uid}`\n"
               f"💾 Size: *{format_storage_size(size)}*")
    try:
        with open(path, 'rb') as f:
            bot.send_document(call.message.chat.id, f, caption=caption, parse_mode='Markdown',
                              visible_file_name=os.path.basename(rel), keep=True)
        logger.info(f"[OWNER] Downloaded file '{rel}' of user {uid} by {call.from_user.id} ({size} bytes)")
    except Exception as e:
        logger.error(f"Download send failed for {path}: {e}", exc_info=True)
        bot.answer_callback_query(call.id, "❌ Could not send file (too big? max ~50 MB).", show_alert=True)

def _file_by_idx(uid, idx):
    scripts, projects, other = _folder_inventory(uid)
    combined = scripts + other
    return combined[idx] if 0 <= idx < len(combined) else None

def _own_or_admin(call, uid):
    return call.from_user.id == uid or call.from_user.id in admin_ids

def _sched_menu(uid, idx):
    rel = _file_by_idx(uid, idx)
    if rel is None:
        return None, None
    cur = script_restart_hours.get((uid, rel))
    text = (f"{header('DAILY AUTO-RESTART', '⏰')}\n\n"
            f"📄 File: *{_md_safe(rel)}*\n"
            f"⏰ Current: *{f'{cur:02d}:00' if cur is not None else 'OFF'}*\n\n"
            f"At the chosen hour every day, all running instances of this file restart.\n"
            f"Stopped scripts are not auto-started.")
    markup = types.InlineKeyboardMarkup(row_width=3)
    hours = [None, 0, 4, 8, 12, 16, 20, 23]
    row = []
    for h in hours:
        label = "OFF" if h is None else f"{h:02d}:00"
        if h is not None and cur == h:
            label = f"✅ {label}"
        if h is None and cur is None:
            label = "✅ OFF"
        row.append(types.InlineKeyboardButton(label, callback_data=f"sethour_{uid}_{idx}_{-1 if h is None else h}"))
        if len(row) == 3:
            markup.row(*row); row = []
    if row:
        markup.row(*row)
    markup.row(types.InlineKeyboardButton("🔙 Back to File", callback_data=f'file_{uid}_{rel}'))
    return text, markup

def sched_callback(call):
    try:
        _, uid_str, idx_str = call.data.split('_', 2)
        uid = int(uid_str); idx = int(idx_str)
    except Exception:
        bot.answer_callback_query(call.id, "Error: Invalid schedule.", show_alert=True); return
    if not _own_or_admin(call, uid):
        bot.answer_callback_query(call.id, "⚠️ Permission denied.", show_alert=True); return
    text, markup = _sched_menu(uid, idx)
    if text is None:
        bot.answer_callback_query(call.id, "⚠️ File not found (list changed).", show_alert=True); return
    bot.answer_callback_query(call.id)
    try:
        bot.edit_message_text(text, call.message.chat.id, call.message.message_id, reply_markup=markup, parse_mode='Markdown')
    except Exception as e:
        logger.error(f"Schedule menu edit failed: {e}", exc_info=True)

def sethour_callback(call):
    try:
        hour_str = call.data.rsplit('_', 1)[1]
        _p, uid_str, idx_str = call.data[:-(len(hour_str) + 1)].split('_', 2)
        uid = int(uid_str); idx = int(idx_str); hour = int(hour_str)
    except Exception:
        bot.answer_callback_query(call.id, "Error: Invalid hour.", show_alert=True); return
    if not _own_or_admin(call, uid):
        bot.answer_callback_query(call.id, "⚠️ Permission denied.", show_alert=True); return
    rel = _file_by_idx(uid, idx)
    if rel is None:
        bot.answer_callback_query(call.id, "⚠️ File not found (list changed).", show_alert=True); return
    set_script_restart_hour(uid, rel, None if hour < 0 else hour)
    bot.answer_callback_query(call.id, "⏰ Daily restart updated.")
    text, markup = _sched_menu(uid, idx)
    if text:
        try:
            bot.edit_message_text(text, call.message.chat.id, call.message.message_id, reply_markup=markup, parse_mode='Markdown')
        except Exception:
            pass

def _backup_file_copy(path):
    try:
        shutil.copy2(path, path + '.stormy_bak')
    except Exception as e:
        logger.debug(f"Edit backup copy skipped for {path}: {e}")

def _after_edit_hint(uid, rel):
    return ("\n⚠️ Script is running — press 🔄 Restart to apply the changes."
            if _running_instance_keys(uid, rel) else "")

def edit_file_callback(call):
    try:
        _, uid_str, idx_str = call.data.split('_', 2)
        uid = int(uid_str); idx = int(idx_str)
    except Exception:
        bot.answer_callback_query(call.id, "Error: Invalid file.", show_alert=True); return
    if not _own_or_admin(call, uid):
        bot.answer_callback_query(call.id, "⚠️ Permission denied.", show_alert=True); return
    rel = _file_by_idx(uid, idx)
    path = _safe_user_file_path(uid, rel) if rel else None
    if not rel or not path or not os.path.isfile(path):
        bot.answer_callback_query(call.id, "⚠️ File not found (list changed).", show_alert=True); return
    size = os.path.getsize(path)
    markup = types.InlineKeyboardMarkup(row_width=1)
    markup.add(types.InlineKeyboardButton("👀 View & Edit Text", callback_data=f'editview_{uid}_{idx}'))
    markup.add(types.InlineKeyboardButton("📎 Upload Revised File", callback_data=f'editupload_{uid}_{idx}'))
    markup.add(types.InlineKeyboardButton("⬇️ Download", callback_data=f'download_{uid}_{idx}'))
    markup.add(types.InlineKeyboardButton("🔙 Back to File", callback_data=f'file_{uid}_{rel}'))
    bot.answer_callback_query(call.id)
    try:
        bot.edit_message_text(
            f"{header('EDIT FILE', '✏️')}\n\n📄 *{_md_safe(rel)}*\n💾 Size: *{format_storage_size(size)}*\n\nChoose how to edit:",
            call.message.chat.id, call.message.message_id, reply_markup=markup, parse_mode='Markdown')
    except Exception as e:
        logger.error(f"Edit menu failed: {e}", exc_info=True)

def edit_view_callback(call):
    try:
        _, uid_str, idx_str = call.data.split('_', 2)
        uid = int(uid_str); idx = int(idx_str)
    except Exception:
        bot.answer_callback_query(call.id, "Error: Invalid file.", show_alert=True); return
    if not _own_or_admin(call, uid):
        bot.answer_callback_query(call.id, "⚠️ Permission denied.", show_alert=True); return
    rel = _file_by_idx(uid, idx)
    path = _safe_user_file_path(uid, rel) if rel else None
    if not rel or not path or not os.path.isfile(path):
        bot.answer_callback_query(call.id, "⚠️ File not found.", show_alert=True); return
    if os.path.getsize(path) > 100 * 1024:
        bot.answer_callback_query(call.id, "⚠️ File too big to view in chat (>100 KB). Use 📎 Upload Revised File.", show_alert=True); return
    try:
        with open(path, 'rb') as f:
            content = f.read().decode('utf-8')
    except Exception:
        bot.answer_callback_query(call.id, "⚠️ This looks like a binary file. Use 📎 Upload Revised File.", show_alert=True); return
    if len(content) > 3400:
        bot.answer_callback_query(call.id, "⚠️ Too long for a chat message. Use 📎 Upload Revised File.", show_alert=True); return
    bot.answer_callback_query(call.id)
    sent = bot.send_message(call.message.chat.id,
                            f"✏️ Editing `{rel}`\nReply with the FULL new content to replace the file, or /cancel.\n\n{content}")
    bot.register_next_step_handler(sent, _edit_text_step, uid, rel)

def _edit_text_step(message, uid, rel):
    if not (message.from_user.id == uid or message.from_user.id in admin_ids):
        return
    if message.text and message.text.strip() == '/cancel':
        bot.reply_to(message, "❌ Edit cancelled."); return
    if not message.text:
        bot.reply_to(message, "⚠️ Send text content, or /cancel."); return
    path = _safe_user_file_path(uid, rel)
    if not path:
        bot.reply_to(message, "⚠️ File not found."); return
    _backup_file_copy(path)
    with open(path, 'w', encoding='utf-8') as f:
        f.write(message.text)
    bot.reply_to(message, f"✅ `{rel}` updated.{_after_edit_hint(uid, rel)}", parse_mode='Markdown')
    logger.info(f"[EDIT] {rel} of user {uid} edited (text) by {message.from_user.id}")

def edit_upload_callback(call):
    try:
        _, uid_str, idx_str = call.data.split('_', 2)
        uid = int(uid_str); idx = int(idx_str)
    except Exception:
        bot.answer_callback_query(call.id, "Error: Invalid file.", show_alert=True); return
    if not _own_or_admin(call, uid):
        bot.answer_callback_query(call.id, "⚠️ Permission denied.", show_alert=True); return
    rel = _file_by_idx(uid, idx)
    if not rel:
        bot.answer_callback_query(call.id, "⚠️ File not found (list changed).", show_alert=True); return
    bot.answer_callback_query(call.id)
    sent = bot.send_message(call.message.chat.id,
                            f"📎 Send the revised `{rel}` as a DOCUMENT now, or /cancel.")
    bot.register_next_step_handler(sent, _edit_doc_step, uid, rel)

def _edit_doc_step(message, uid, rel):
    if not (message.from_user.id == uid or message.from_user.id in admin_ids):
        return
    if message.text and message.text.strip() == '/cancel':
        bot.reply_to(message, "❌ Edit cancelled."); return
    if not message.document:
        retry = bot.reply_to(message, "⚠️ Please send the revised file as a document, or /cancel.")
        bot.register_next_step_handler(retry, _edit_doc_step, uid, rel)
        return
    path = _safe_user_file_path(uid, rel)
    if not path:
        bot.reply_to(message, "⚠️ File not found."); return
    try:
        info = bot.get_file(message.document.file_id)
        data = bot.download_file(info.file_path)
    except Exception as e:
        bot.reply_to(message, f"❌ Download failed: {e}"); return
    _backup_file_copy(path)
    with open(path, 'wb') as f:
        f.write(data)
    bot.reply_to(message, f"✅ `{rel}` updated ({len(data)} bytes).{_after_edit_hint(uid, rel)}", parse_mode='Markdown')
    logger.info(f"[EDIT] {rel} of user {uid} replaced (document, {len(data)} bytes) by {message.from_user.id}")

def owner_zip_callback(call):
    """Zip a whole project folder and send it to the owner."""
    try:
        _, uid_str, idx_str = call.data.split('_', 2)
        uid = int(uid_str); idx = int(idx_str)
    except Exception:
        bot.answer_callback_query(call.id, "Error: Invalid project.", show_alert=True); return
    scripts, projects, other = _folder_inventory(uid)
    if not (0 <= idx < len(projects)):
        bot.answer_callback_query(call.id, "⚠️ Project not found (list changed). Reopen the folder.", show_alert=True); return
    project = projects[idx]
    project_dir = _safe_user_file_path(uid, project)
    if not project_dir or not os.path.isdir(project_dir):
        bot.answer_callback_query(call.id, "⚠️ Project folder missing.", show_alert=True); return
    if get_folder_size(project_dir) > 45 * 1024 * 1024:
        bot.answer_callback_query(call.id, "⚠️ Project is >45 MB — too big for Telegram. Download individual files instead.", show_alert=True); return
    bot.answer_callback_query(call.id, "📦 Zipping project...")
    tmp_path = None
    try:
        fd, tmp_path = tempfile.mkstemp(prefix=f"{project}_", suffix='.zip')
        os.close(fd)
        with zipfile.ZipFile(tmp_path, 'w', zipfile.ZIP_DEFLATED) as z:
            for root, dirs, files in os.walk(project_dir):
                for fn in files:
                    full = os.path.join(root, fn)
                    z.write(full, os.path.relpath(full, project_dir))
        caption = (f"{header('PROJECT ZIP', '📦')}\n\n"
                   f"📁 *{_md_safe(project)}*\n"
                   f"👤 Owner: `{uid}`\n"
                   f"💾 Size: *{format_storage_size(os.path.getsize(tmp_path))}*")
        with open(tmp_path, 'rb') as f:
            bot.send_document(call.message.chat.id, f, caption=caption, parse_mode='Markdown',
                              visible_file_name=f"{project}.zip", keep=True)
        logger.info(f"[OWNER] Downloaded project '{project}' ZIP of user {uid} by {call.from_user.id}")
    except Exception as e:
        logger.error(f"Project zip send failed for {project_dir}: {e}", exc_info=True)
        bot.answer_callback_query(call.id, "❌ Could not send ZIP.", show_alert=True)
    finally:
        if tmp_path and os.path.exists(tmp_path):
            try: os.remove(tmp_path)
            except Exception: pass

# --- Extra admin tools ---
def _wipe_user_files(uid):
    """Stop everything of a user and delete their uploaded files (account stays)."""
    projects = {fn.split('/', 1)[0] for fn, _ in user_files.get(uid, []) if '/' in fn}
    rels = [fn for fn, _ in list(user_files.get(uid, []))]
    killed = 0
    for rel in rels:
        killed += _kill_all_instances(uid, rel)
    for key in list(bot_scripts.keys()):
        if key.startswith(f"{uid}_"):
            killed += _kill_instance_key(key)
    folder = get_user_folder(uid)
    if os.path.isdir(folder):
        shutil.rmtree(folder, ignore_errors=True)
    _FOLDER_SIZE_CACHE.pop(os.path.abspath(folder), None)
    with DB_LOCK:
        conn = _db_connect()
        try:
            conn.execute('DELETE FROM user_files WHERE user_id=?', (uid,))
            conn.execute('DELETE FROM zip_projects WHERE user_id=?', (uid,))
            conn.commit()
        finally:
            conn.close()
    user_files.pop(uid, None)
    try:
        backup.purge_from_backups(uid, rel_paths=rels, projects=sorted(projects))
    except Exception as e:
        logger.error(f"[WIPE] backup purge failed for {uid}: {e}")
    logger.warning(f"[WIPE] user {uid}: stopped {killed} instance(s), deleted {len(rels)} file record(s), folder removed")
    return killed, len(rels)

def admin_dm_init_callback(call):
    bot.answer_callback_query(call.id)
    msg = bot.send_message(call.message.chat.id,
                           f"{header('MESSAGE A USER', '📢')}\n\nSend the target user's numeric ID now.\n/cancel to abort.",
                           parse_mode='Markdown')
    bot.register_next_step_handler(msg, _admin_dm_id_step)

def _admin_dm_id_step(message):
    if message.text and message.text.strip() == '/cancel':
        bot.reply_to(message, "❌ Cancelled."); return
    try:
        target_id = int((message.text or '').strip())
    except Exception:
        bot.reply_to(message, "❌ Invalid ID. Send a numeric user ID."); return
    msg = bot.reply_to(message, f"✍️ Now send the message for user `{target_id}` (plain text). /cancel to abort.", parse_mode='Markdown')
    bot.register_next_step_handler(msg, _admin_dm_text_step, target_id)

def _admin_dm_text_step(message, target_id):
    if message.text and message.text.strip() == '/cancel':
        bot.reply_to(message, "❌ Cancelled."); return
    try:
        bot.send_message(target_id, message.text, keep=True)
        bot.reply_to(message, f"✅ Message sent to `{target_id}`.")
        logger.info(f"[ADMIN-DM] admin {message.from_user.id} -> user {target_id}")
    except Exception as e:
        logger.error(f"[ADMIN-DM] send to {target_id} failed: {e}")
        bot.reply_to(message, f"❌ Could not send (user may have blocked the bot): {e}")

def admin_running_callback(call):
    rows = []
    for key, info in list(bot_scripts.items()):
        if not _proc_alive(info):
            continue
        owner = info.get('script_owner_id')
        fname = info.get('file_name', key)
        inst = info.get('instance', 1)
        display = fname if inst == 1 else f"{fname}#{inst}"
        proc = info.get('process')
        pid = getattr(proc, 'pid', '?')
        started = info.get('start_time')
        uptime = ''
        try:
            if started:
                delta = datetime.now() - started
                uptime = f" · ⏱ {int(delta.total_seconds() // 60)}m"
        except Exception:
            pass
        rows.append((f"⏹ {owner} · {display} (PID {pid}){uptime}", f'stop_{owner}_{display}'))
    markup = types.InlineKeyboardMarkup(row_width=1)
    for label, cb in rows:
        markup.add(types.InlineKeyboardButton(label, callback_data=cb))
    markup.add(types.InlineKeyboardButton("🔙 Back to Main", callback_data='back_to_main'))
    text = (f"{header('RUNNING SCRIPTS', '🟢')}\n\n"
            f"🤖 Running instances: *{len(rows)}*\n"
            f"Tap ⏹ to stop one instance.")
    bot.answer_callback_query(call.id)
    try:
        bot.edit_message_text(text, call.message.chat.id, call.message.message_id, reply_markup=markup, parse_mode='Markdown')
    except Exception as e:
        logger.error(f"Admin running list failed: {e}", exc_info=True)

def admin_stopall_ask_callback(call):
    total, _counts = _running_counts()
    markup = types.InlineKeyboardMarkup(row_width=2)
    markup.row(types.InlineKeyboardButton("✅ Yes, stop all", callback_data='admin_stopall_yes'),
               types.InlineKeyboardButton("❌ Cancel", callback_data='back_to_main'))
    bot.answer_callback_query(call.id)
    bot.edit_message_text(
        f"{header('STOP ALL SCRIPTS', '⏹')}\n\n⚠️ This stops *{total}* running instance(s) for ALL users.\nAre you sure?",
        call.message.chat.id, call.message.message_id, reply_markup=markup, parse_mode='Markdown')

def admin_stopall_yes_callback(call):
    keys = [k for k, info in list(bot_scripts.items()) if _proc_alive(info)]
    for key in keys:
        _kill_instance_key(key)
    logger.warning(f"[STOPALL] admin {call.from_user.id} stopped {len(keys)} instance(s)")
    bot.answer_callback_query(call.id, f"⏹ Stopped {len(keys)} script(s).")
    bot.edit_message_text(
        f"{header('STOP ALL SCRIPTS', '⏹')}\n\n✅ Stopped *{len(keys)}* running instance(s).",
        call.message.chat.id, call.message.message_id, reply_markup=None, parse_mode='Markdown')

def admin_deluser_init_callback(call):
    bot.answer_callback_query(call.id)
    msg = bot.send_message(call.message.chat.id,
                           f"{header('DELETE USER FILES', '🗑️')}\n\nSend the user ID whose uploaded files will be stopped and deleted.\n(The account itself stays; only files are removed.)\n/cancel to abort.",
                           parse_mode='Markdown')
    bot.register_next_step_handler(msg, _admin_deluser_id_step)

def _admin_deluser_id_step(message):
    if message.from_user.id not in admin_ids:
        return
    if message.text and message.text.strip() == '/cancel':
        bot.reply_to(message, "❌ Cancelled."); return
    try:
        uid = int((message.text or '').strip())
    except Exception:
        bot.reply_to(message, "❌ Invalid ID. Send a numeric user ID."); return
    markup = types.InlineKeyboardMarkup(row_width=2)
    markup.row(types.InlineKeyboardButton("✅ Yes, delete files", callback_data=f'admin_delyes_{uid}'),
               types.InlineKeyboardButton("❌ Cancel", callback_data='back_to_main'))
    bot.reply_to(message,
                 f"⚠️ Delete ALL files of user `{uid}`?\nTheir scripts will be stopped and their folder erased.",
                 reply_markup=markup, parse_mode='Markdown')

def admin_delyes_callback(call):
    try:
        uid = int(call.data.rsplit('_', 1)[1])
    except Exception:
        bot.answer_callback_query(call.id, "Error: Invalid user.", show_alert=True); return
    if uid == OWNER_ID:
        bot.answer_callback_query(call.id, "⚠️ Cannot wipe the owner.", show_alert=True); return
    bot.answer_callback_query(call.id, "🗑️ Deleting user files...")
    killed, nfiles = _wipe_user_files(uid)
    bot.edit_message_text(
        f"{header('USER FILES DELETED', '🗑️')}\n\n👤 User: `{uid}`\n⏹ Stopped: *{killed}* instance(s)\n📁 Deleted files: *{nfiles}*",
        call.message.chat.id, call.message.message_id, reply_markup=None, parse_mode='Markdown')

# --- User Callbacks ---
def manual_install_callback(call):
    user_id = call.from_user.id
    bot.answer_callback_query(call.id)
    manual_install_module_init(call.message)

def upload_callback(call):
    user_id = call.from_user.id
    
    # Check if user is banned
    if is_user_banned(user_id):
        bot.answer_callback_query(call.id, "❌ You are banned from using this bot.", show_alert=True)
        return
    
    # Check mandatory subscription first
    is_subscribed, not_joined = check_mandatory_subscription(user_id)
    if not is_subscribed and user_id not in admin_ids:
        subscription_message, markup = create_subscription_check_message(not_joined)
        bot.answer_callback_query(call.id)
        try:
            bot.edit_message_text(subscription_message, call.message.chat.id, call.message.message_id, reply_markup=markup, parse_mode='Markdown')
        except:
            bot.send_message(call.message.chat.id, subscription_message, reply_markup=markup, parse_mode='Markdown')
        return
        
    bot.answer_callback_query(call.id) 
    bot.send_message(call.message.chat.id, "📤 Send your Python (`.py`), JS (`.js`), or ZIP (`.zip`) file.")

def _project_token(project):
    # Telegram callback_data is limited to 64 bytes. Hash long ZIP folder names.
    return hashlib.sha256(project.encode('utf-8')).hexdigest()[:12]

def build_files_markup(user_id, back_to_main=True):
    # Single files as buttons; ZIP projects use short callback IDs (never raw long names).
    rows = []
    projects = {}
    for file_name, file_type in user_files.get(user_id, []):
        if '/' in file_name:
            projects.setdefault(file_name.split('/', 1)[0], []).append(file_name)
        else:
            status = "🟢 Running" if is_bot_running(user_id, file_name) else "🔴 Stopped"
            rows.append((f"{file_name} ({file_type}) - {status}", f'file_{user_id}_{file_name}'))
    for proj, names in projects.items():
        running = sum(1 for n in names if is_bot_running(user_id, n))
        icon = "🟢" if running else "🔴"
        rows.append((f"📁 {proj} ({len(names)} files) - {icon} {running}/{len(names)} running",
                     f'proj_view_{user_id}_{_project_token(proj)}'))
    markup = types.InlineKeyboardMarkup(row_width=1)
    for text, cb in sorted(rows):
        markup.add(types.InlineKeyboardButton(text, callback_data=cb))
    markup.add(types.InlineKeyboardButton("▶️ Run All My Scripts", callback_data='my_runall'))
    markup.add(types.InlineKeyboardButton("⏹ Stop All Mine", callback_data='my_stopall'))
    if back_to_main:
        markup.add(types.InlineKeyboardButton("🔙 Back to Main", callback_data='back_to_main'))
    return markup

def check_files_callback(call):
    user_id = call.from_user.id

    # Check if user is banned
    if is_user_banned(user_id):
        bot.answer_callback_query(call.id, "❌ You are banned from using this bot.", show_alert=True)
        return

    # Check mandatory subscription first
    is_subscribed, not_joined = check_mandatory_subscription(user_id)
    if not is_subscribed and user_id not in admin_ids:
        subscription_message, markup = create_subscription_check_message(not_joined)
        bot.answer_callback_query(call.id)
        try:
            bot.edit_message_text(subscription_message, call.message.chat.id, call.message.message_id, reply_markup=markup, parse_mode='Markdown')
        except:
            bot.send_message(call.message.chat.id, subscription_message, reply_markup=markup, parse_mode='Markdown')
        return

    chat_id = call.message.chat.id
    if not user_files.get(user_id):
        bot.answer_callback_query(call.id, "⚠️ No files uploaded.", show_alert=True)
        try:
            markup = types.InlineKeyboardMarkup()
            markup.add(types.InlineKeyboardButton("🔙 Back to Main", callback_data='back_to_main'))
            bot.edit_message_text("📂 Your files:\n\n(No files uploaded)", chat_id, call.message.message_id, reply_markup=markup)
        except Exception as e: logger.error(f"Error editing msg for empty file list: {e}")
        return

    bot.answer_callback_query(call.id)
    markup = build_files_markup(user_id, back_to_main=True)
    try:
        bot.edit_message_text("📂 Your files:\nClick to manage.", chat_id, call.message.message_id, reply_markup=markup, parse_mode='Markdown')
    except telebot.apihelper.ApiTelegramException as e:
        if "message is not modified" in str(e): logger.warning("Msg not modified (files).")
        else: logger.error(f"Error editing msg for file list: {e}")
    except Exception as e: logger.error(f"Unexpected error editing msg for file list: {e}", exc_info=True)

def file_control_callback(call):
    try:
        _, script_owner_id_str, file_name = call.data.split('_', 2)
        script_owner_id = int(script_owner_id_str)
        requesting_user_id = call.from_user.id

        # Allow owner/admin to control any file, or user to control their own
        if not (requesting_user_id == script_owner_id or requesting_user_id in admin_ids):
            logger.warning(f"User {requesting_user_id} tried to access file '{file_name}' of user {script_owner_id} without permission.")
            bot.answer_callback_query(call.id, "⚠️ You can only manage your own files.", show_alert=True)
            check_files_callback(call) # Show their own files
            return

        user_files_list = user_files.get(script_owner_id, [])
        _base = _base_file_name(file_name)
        if not any(f[0] == _base for f in user_files_list):
            logger.warning(f"File '{file_name}' not found for user {script_owner_id} during control.")
            bot.answer_callback_query(call.id, "⚠️ File not found.", show_alert=True)
            # If admin was viewing, this might be confusing. For now, just show their own.
            check_files_callback(call) 
            return

        bot.answer_callback_query(call.id) 
        is_running = is_bot_running(script_owner_id, file_name)
        status_text = '🟢 Running' if is_running else '🔴 Stopped'
        file_type = next((f[1] for f in user_files_list if f[0] == _base), '?')
        try:
            bot.edit_message_text(
                _control_panel_text(file_name, file_type, script_owner_id, status_text),
                call.message.chat.id, call.message.message_id,
                reply_markup=create_control_buttons(script_owner_id, file_name, is_running),
                parse_mode='Markdown'
            )
        except telebot.apihelper.ApiTelegramException as e:
             if "message is not modified" in str(e): logger.warning(f"Msg not modified (controls for {file_name})")
             else: raise 
    except (ValueError, IndexError) as ve:
        logger.error(f"Error parsing file control callback: {ve}. Data: '{call.data}'")
        bot.answer_callback_query(call.id, "Error: Invalid action data.", show_alert=True)
    except Exception as e:
        logger.error(f"Error in file_control_callback for data '{call.data}': {e}", exc_info=True)
        bot.answer_callback_query(call.id, "An error occurred.", show_alert=True)

def start_bot_callback(call):
    try:
        _, script_owner_id_str, file_name = call.data.split('_', 2)
        script_owner_id = int(script_owner_id_str)
        requesting_user_id = call.from_user.id
        chat_id_for_reply = call.message.chat.id # Where the admin/user gets the reply

        logger.info(f"Start request: Requester={requesting_user_id}, Owner={script_owner_id}, File='{file_name}'")

        if not (requesting_user_id == script_owner_id or requesting_user_id in admin_ids):
            bot.answer_callback_query(call.id, "⚠️ Permission denied to start this script.", show_alert=True); return

        user_files_list = user_files.get(script_owner_id, [])
        file_info = next((f for f in user_files_list if f[0] == _base_file_name(file_name)), None)
        if not file_info:
            bot.answer_callback_query(call.id, "⚠️ File not found.", show_alert=True); check_files_callback(call); return

        file_type = file_info[1]
        user_folder = get_user_folder(script_owner_id)
        file_path = os.path.join(user_folder, _base_file_name(file_name))

        if not os.path.exists(file_path):
            bot.answer_callback_query(call.id, f"⚠️ Error: File `{file_name}` missing! Re-upload.", show_alert=True)
            # Do NOT auto-remove from DB — keep record so user can re-upload
            return

        # Already running? Starting again launches the next instance (#2, #3...)
        # of the same folder-qualified file instead of blocking.
        bot.answer_callback_query(call.id, f"⏳ Attempting to start {file_name} for user {script_owner_id}...")

        # Pass call.message as message_obj_for_reply so feedback goes to the person who clicked
        if file_type == 'py':
            threading.Thread(target=run_script, args=(file_path, script_owner_id, user_folder, _base_file_name(file_name), call.message)).start()
        elif file_type == 'js':
            threading.Thread(target=run_js_script, args=(file_path, script_owner_id, user_folder, _base_file_name(file_name), call.message)).start()
        else:
             bot.send_message(chat_id_for_reply, f"❌ Error: Unknown file type '{file_type}' for '{file_name}'."); return 

        time.sleep(FAST_STATUS_DELAY)
        is_now_running = is_bot_running(script_owner_id, file_name) 
        status_text = '🟢 Running' if is_now_running else '🟡 Starting (or failed, check logs/replies)'
        try:
            bot.edit_message_text(
                _control_panel_text(file_name, file_type, script_owner_id, status_text),
                chat_id_for_reply, call.message.message_id,
                reply_markup=create_control_buttons(script_owner_id, file_name, is_now_running), parse_mode='Markdown'
            )
        except telebot.apihelper.ApiTelegramException as e:
             if "message is not modified" in str(e): logger.warning(f"Msg not modified after starting {file_name}")
             else: raise
    except (ValueError, IndexError) as e:
        logger.error(f"Error parsing start callback '{call.data}': {e}")
        bot.answer_callback_query(call.id, "Error: Invalid start command.", show_alert=True)
    except Exception as e:
        logger.error(f"Error in start_bot_callback for '{call.data}': {e}", exc_info=True)
        bot.answer_callback_query(call.id, "Error starting script.", show_alert=True)
        try: # Attempt to reset buttons to 'stopped' state on error
            _, script_owner_id_err_str, file_name_err = call.data.split('_', 2)
            script_owner_id_err = int(script_owner_id_err_str)
            bot.edit_message_reply_markup(call.message.chat.id, call.message.message_id, reply_markup=create_control_buttons(script_owner_id_err, file_name_err, False))
        except Exception as e_btn: logger.error(f"Failed to update buttons after start error: {e_btn}")

def stop_bot_callback(call):
    try:
        _, script_owner_id_str, file_name = call.data.split('_', 2)
        script_owner_id = int(script_owner_id_str)
        requesting_user_id = call.from_user.id
        chat_id_for_reply = call.message.chat.id

        logger.info(f"Stop request: Requester={requesting_user_id}, Owner={script_owner_id}, File='{file_name}'")
        if not (requesting_user_id == script_owner_id or requesting_user_id in admin_ids):
            bot.answer_callback_query(call.id, "⚠️ Permission denied.", show_alert=True); return

        user_files_list = user_files.get(script_owner_id, [])
        file_info = next((f for f in user_files_list if f[0] == _base_file_name(file_name)), None)
        if not file_info:
            bot.answer_callback_query(call.id, "⚠️ File not found.", show_alert=True); check_files_callback(call); return

        file_type = file_info[1] 
        script_key = f"{script_owner_id}_{file_name}"

        if not is_bot_running(script_owner_id, file_name): 
            bot.answer_callback_query(call.id, f"⚠️ Script '{file_name}' already stopped.", show_alert=True)
            try:
                 bot.edit_message_text(
                     _control_panel_text(file_name, file_type, script_owner_id, "🔴 Stopped"),
                     chat_id_for_reply, call.message.message_id,
                     reply_markup=create_control_buttons(script_owner_id, file_name, False), parse_mode='Markdown')
            except Exception as e: logger.error(f"Error updating buttons (already stopped): {e}")
            return

        launch_info.pop(script_key, None)   # stopped by user: self-heal must not restart it
        bot.answer_callback_query(call.id, f"⏳ Stopping {file_name} for user {script_owner_id}...")
        process_info = bot_scripts.get(script_key)
        if process_info:
            kill_process_tree(process_info)
            if script_key in bot_scripts: del bot_scripts[script_key]; logger.info(f"Removed {script_key} from running after stop.")
        else: logger.warning(f"Script {script_key} running by psutil but not in bot_scripts dict.")

        try:
            bot.edit_message_text(
                _control_panel_text(file_name, file_type, script_owner_id, "🔴 Stopped"),
                chat_id_for_reply, call.message.message_id,
                reply_markup=create_control_buttons(script_owner_id, file_name, False), parse_mode='Markdown'
            )
        except telebot.apihelper.ApiTelegramException as e:
             if "message is not modified" in str(e): logger.warning(f"Msg not modified after stopping {file_name}")
             else: raise
    except (ValueError, IndexError) as e:
        logger.error(f"Error parsing stop callback '{call.data}': {e}")
        bot.answer_callback_query(call.id, "Error: Invalid stop command.", show_alert=True)
    except Exception as e:
        logger.error(f"Error in stop_bot_callback for '{call.data}': {e}", exc_info=True)
        bot.answer_callback_query(call.id, "Error stopping script.", show_alert=True)

def restart_bot_callback(call):
    try:
        _, script_owner_id_str, file_name = call.data.split('_', 2)
        script_owner_id = int(script_owner_id_str)
        requesting_user_id = call.from_user.id
        chat_id_for_reply = call.message.chat.id

        logger.info(f"Restart: Requester={requesting_user_id}, Owner={script_owner_id}, File='{file_name}'")
        if not (requesting_user_id == script_owner_id or requesting_user_id in admin_ids):
            bot.answer_callback_query(call.id, "⚠️ Permission denied.", show_alert=True); return

        user_files_list = user_files.get(script_owner_id, [])
        file_info = next((f for f in user_files_list if f[0] == _base_file_name(file_name)), None)
        if not file_info:
            bot.answer_callback_query(call.id, "⚠️ File not found.", show_alert=True); check_files_callback(call); return

        file_type = file_info[1]; user_folder = get_user_folder(script_owner_id)
        file_path = os.path.join(user_folder, _base_file_name(file_name)); script_key = f"{script_owner_id}_{file_name}"

        if not os.path.exists(file_path):
            bot.answer_callback_query(call.id, f"⚠️ Error: File `{file_name}` missing! Re-upload.", show_alert=True)
            # Do NOT auto-remove from DB — keep record so user can re-upload
            return

        bot.answer_callback_query(call.id, f"⏳ Restarting {file_name} for user {script_owner_id}...")
        if is_bot_running(script_owner_id, file_name):
            logger.info(f"Restart: Stopping existing {script_key}...")
            process_info = bot_scripts.get(script_key)
            if process_info: kill_process_tree(process_info)
            if script_key in bot_scripts: del bot_scripts[script_key]
            time.sleep(FAST_RESTART_GAP)

        logger.info(f"Restart: Starting script {script_key}...")
        if file_type == 'py':
            threading.Thread(target=run_script, args=(file_path, script_owner_id, user_folder, _base_file_name(file_name), call.message)).start()
        elif file_type == 'js':
            threading.Thread(target=run_js_script, args=(file_path, script_owner_id, user_folder, _base_file_name(file_name), call.message)).start()
        else:
             bot.send_message(chat_id_for_reply, f"❌ Unknown type '{file_type}' for '{file_name}'."); return

        time.sleep(FAST_RESTART_GAP)
        is_now_running = is_bot_running(script_owner_id, file_name) 
        status_text = '🟢 Running' if is_now_running else '🟡 Starting (or failed)'
        try:
            bot.edit_message_text(
                _control_panel_text(file_name, file_type, script_owner_id, status_text),
                chat_id_for_reply, call.message.message_id,
                reply_markup=create_control_buttons(script_owner_id, file_name, is_now_running), parse_mode='Markdown'
            )
        except telebot.apihelper.ApiTelegramException as e:
             if "message is not modified" in str(e): logger.warning(f"Msg not modified (restart {file_name})")
             else: raise
    except (ValueError, IndexError) as e:
        logger.error(f"Error parsing restart callback '{call.data}': {e}")
        bot.answer_callback_query(call.id, "Error: Invalid restart command.", show_alert=True)
    except Exception as e:
        logger.error(f"Error in restart_bot_callback for '{call.data}': {e}", exc_info=True)
        bot.answer_callback_query(call.id, "Error restarting.", show_alert=True)
        try:
            _, script_owner_id_err_str, file_name_err = call.data.split('_', 2)
            script_owner_id_err = int(script_owner_id_err_str)
            bot.edit_message_reply_markup(call.message.chat.id, call.message.message_id, reply_markup=create_control_buttons(script_owner_id_err, file_name_err, False))
        except Exception as e_btn: logger.error(f"Failed to update buttons after restart error: {e_btn}")

def delete_bot_callback(call):
    try:
        _, script_owner_id_str, file_name = call.data.split('_', 2)
        script_owner_id = int(script_owner_id_str)
        requesting_user_id = call.from_user.id
        chat_id_for_reply = call.message.chat.id

        logger.info(f"Delete: Requester={requesting_user_id}, Owner={script_owner_id}, File='{file_name}'")
        if not (requesting_user_id == script_owner_id or requesting_user_id in admin_ids):
            bot.answer_callback_query(call.id, "⚠️ Permission denied.", show_alert=True); return

        user_files_list = user_files.get(script_owner_id, [])
        _base = _base_file_name(file_name)
        if not any(f[0] == _base for f in user_files_list):
            bot.answer_callback_query(call.id, "⚠️ File not found.", show_alert=True); check_files_callback(call); return

        _kill_all_instances(script_owner_id, _base)   # stop every instance (#1, #2...)
        bot.answer_callback_query(call.id, f"🗑️ Deleting {_base} for user {script_owner_id}...")
        time.sleep(0.5)

        user_folder = get_user_folder(script_owner_id)
        file_path = os.path.join(user_folder, _base)
        deleted_disk = []
        if os.path.exists(file_path):
            try: os.remove(file_path); deleted_disk.append(_base); logger.info(f"Deleted file: {file_path}")
            except OSError as e: logger.error(f"Error deleting {file_path}: {e}")
        _stem = os.path.splitext(_base)[0]
        _log_dir = os.path.dirname(os.path.join(user_folder, _stem)) or user_folder
        _stem_base = os.path.basename(_stem)
        if os.path.isdir(_log_dir):
            for _candidate in os.listdir(_log_dir):
                if _candidate == _stem_base + '.log' or re.match(re.escape(_stem_base) + r'_inst\d+\.log$', _candidate):
                    _lp = os.path.join(_log_dir, _candidate)
                    try: os.remove(_lp); deleted_disk.append(_candidate); logger.info(f"Deleted log: {_lp}")
                    except OSError as e: logger.error(f"Error deleting log {_lp}: {e}")

        remove_user_file_db(script_owner_id, _base)
        backup.purge_from_backups(script_owner_id,
                                  rel_paths=[_base, _stem + '.log'])
        deleted_str = ", ".join(f"`{f}`" for f in deleted_disk) if deleted_disk else "associated files"
        try:
            bot.edit_message_text(
                f"🗑️ Record `{_base}` (User `{script_owner_id}`) and {deleted_str} deleted!",
                chat_id_for_reply, call.message.message_id, reply_markup=None, parse_mode='Markdown'
            )
        except Exception as e:
            logger.error(f"Error editing msg after delete: {e}")
            bot.send_message(chat_id_for_reply, f"🗑️ Record `{_base}` deleted.", parse_mode='Markdown')
    except (ValueError, IndexError) as e:
        logger.error(f"Error parsing delete callback '{call.data}': {e}")
        bot.answer_callback_query(call.id, "Error: Invalid delete command.", show_alert=True)
    except Exception as e:
        logger.error(f"Error in delete_bot_callback for '{call.data}': {e}", exc_info=True)
        bot.answer_callback_query(call.id, "Error deleting.", show_alert=True)

def logs_bot_callback(call):
    try:
        _, script_owner_id_str, file_name = call.data.split('_', 2)
        script_owner_id = int(script_owner_id_str)
        requesting_user_id = call.from_user.id
        chat_id_for_reply = call.message.chat.id

        logger.info(f"Logs: Requester={requesting_user_id}, Owner={script_owner_id}, File='{file_name}'")
        if not (requesting_user_id == script_owner_id or requesting_user_id in admin_ids):
            bot.answer_callback_query(call.id, "⚠️ Permission denied.", show_alert=True); return

        user_files_list = user_files.get(script_owner_id, [])
        if not any(f[0] == _base_file_name(file_name) for f in user_files_list):
            bot.answer_callback_query(call.id, "⚠️ File not found.", show_alert=True); check_files_callback(call); return

        user_folder = get_user_folder(script_owner_id)
        log_path = _log_path_for(user_folder, file_name)
        if not os.path.exists(log_path):
            bot.answer_callback_query(call.id, f"⚠️ No logs for '{file_name}'.", show_alert=True); return

        bot.answer_callback_query(call.id) 
        try:
            log_content = ""; file_size = os.path.getsize(log_path)
            max_log_kb = 100; max_tg_msg = 4096
            if file_size == 0: log_content = "(Log empty)"
            elif file_size > max_log_kb * 1024:
                 with open(log_path, 'rb') as f: f.seek(-max_log_kb * 1024, os.SEEK_END); log_bytes = f.read()
                 log_content = log_bytes.decode('utf-8', errors='ignore')
                 log_content = f"(Last {max_log_kb} KB)\n...\n" + log_content
            else:
                 with open(log_path, 'r', encoding='utf-8', errors='ignore') as f: log_content = f.read()

            if len(log_content) > max_tg_msg:
                log_content = log_content[-max_tg_msg:]
                first_nl = log_content.find('\n')
                if first_nl != -1: log_content = "...\n" + log_content[first_nl+1:]
                else: log_content = "...\n" + log_content 
            if not log_content.strip(): log_content = "(No visible content)"

            bot.send_message(chat_id_for_reply, f"📜 Logs for `{file_name}` (User `{script_owner_id}`):\n```\n{log_content}\n```", parse_mode='Markdown')
        except Exception as e:
            logger.error(f"Error reading/sending log {log_path}: {e}", exc_info=True)
            bot.send_message(chat_id_for_reply, f"❌ Error reading log for `{file_name}`.")
    except (ValueError, IndexError) as e:
        logger.error(f"Error parsing logs callback '{call.data}': {e}")
        bot.answer_callback_query(call.id, "Error: Invalid logs command.", show_alert=True)
    except Exception as e:
        logger.error(f"Error in logs_bot_callback for '{call.data}': {e}", exc_info=True)
        bot.answer_callback_query(call.id, "Error fetching logs.", show_alert=True)

# --- Bot Console UI (live output in chat + input from chat) ---
def _html_escape(s):
    return s.replace('&', '&amp;').replace('<', '&lt;').replace('>', '&gt;')

# --- Terminal rendering: ANSI colours + one-screen page + scroll ---
CONSOLE_ROWS = 20           # lines visible on one screen
CONSOLE_COLS = 44           # line width (long lines wrap to the next line)
CONSOLE_PAGE_STEP = 10      # lines scrolled per Up/Down press
CONSOLE_IMG_REFRESH = 2.0   # image mode refresh interval (Telegram rate limit)
CONSOLE_FONT_SIZE = 20
CONSOLE_TERM_BG = (30, 30, 30)
CONSOLE_TERM_FG = (212, 212, 212)
CONSOLE_FONT_PATHS = [
    '/data/data/com.termux/files/usr/share/fonts/TTF/DejaVuSansMono.ttf',
    os.path.expanduser('~/.termux/font.ttf'),
    '/usr/share/fonts/truetype/dejavu/DejaVuSansMono.ttf',
    '/usr/share/fonts/TTF/DejaVuSansMono.ttf',
    '/usr/share/fonts/truetype/liberation/LiberationMono-Regular.ttf',
    '/system/fonts/DroidSansMono.ttf',
    '/System/Library/Fonts/Menlo.ttc',
    'C:\\Windows\\Fonts\\consola.ttf',
]
_ANSI16 = [
    (0, 0, 0), (205, 49, 49), (13, 188, 121), (229, 229, 16),
    (36, 114, 200), (188, 63, 188), (17, 168, 205), (229, 229, 229),
    (102, 102, 102), (241, 76, 76), (35, 209, 139), (245, 245, 67),
    (59, 142, 234), (214, 112, 214), (41, 184, 219), (255, 255, 255),
]
_CONSOLE_TOKEN_RE = re.compile(r'\x1b\[([0-9;?]*)[ -/]*([@-~])|\x1b\][^\x07]*\x07|\x1b[@-Z\\-_]')
_console_font_cache = {}
_console_render_ok = {}

def _console_xterm256(n):
    if n < 16:
        return _ANSI16[n]
    if n < 232:
        n -= 16
        lv = (0, 95, 135, 175, 215, 255)
        return (lv[n // 36], lv[(n // 6) % 6], lv[n % 6])
    g = 8 + (n - 232) * 10
    return (g, g, g)

def _console_sgr(params, fg, bg, bold):
    # Apply SGR codes (ESC[...m) to the current colour/bold state
    codes = [int(p) if p.isdigit() else 0 for p in params.split(';')] if params else [0]
    i = 0
    while i < len(codes):
        c = codes[i]
        if c == 0:
            fg, bg, bold = None, None, False
        elif c == 1:
            bold = True
        elif c == 22:
            bold = False
        elif 30 <= c <= 37:
            fg = _ANSI16[c - 30]
        elif c == 39:
            fg = None
        elif 40 <= c <= 47:
            bg = _ANSI16[c - 40]
        elif c == 49:
            bg = None
        elif 90 <= c <= 97:
            fg = _ANSI16[c - 82]
        elif 100 <= c <= 107:
            bg = _ANSI16[c - 92]
        elif c in (38, 48) and i + 1 < len(codes):
            if codes[i + 1] == 5 and i + 2 < len(codes):
                col = _console_xterm256(min(codes[i + 2], 255))
                i += 2
            elif codes[i + 1] == 2 and i + 4 < len(codes):
                col = tuple(min(v, 255) for v in codes[i + 2:i + 5])
                i += 4
            else:
                break
            if c == 38:
                fg = col
            else:
                bg = col
        i += 1
    return fg, bg, bold

def _console_rows(raw):
    # Convert raw output into screen rows. Each cell: (char, fg, bg, bold)
    chunks = []
    pos = 0
    for m in _CONSOLE_TOKEN_RE.finditer(raw):
        if m.start() > pos:
            chunks.append((False, raw[pos:m.start()]))
        if m.group(2) == 'm' and not (m.group(1) or '').startswith('?'):
            chunks.append((True, m.group(1) or ''))
        pos = m.end()
    if pos < len(raw):
        chunks.append((False, raw[pos:]))

    rows = [[]]
    st = {'row': rows[0], 'col': 0}
    style = [None, None, False]
    blank = (' ', None, None, False)

    def put(ch):
        width = 2 if ord(ch) >= 0x1F000 else 1       # emoji take 2 columns in a terminal
        if st['col'] + width > CONSOLE_COLS:         # line is full: start the next visual row
            rows.append([])
            st['row'], st['col'] = rows[-1], 0
        row, col = st['row'], st['col']
        if col > len(row):
            row.extend([blank] * (col - len(row)))
        cells = [(ch, style[0], style[1], style[2])] + [('', style[0], style[1], style[2])] * (width - 1)
        for k, cell in enumerate(cells):
            if col + k < len(row):
                row[col + k] = cell
            else:
                row.append(cell)
        st['col'] = col + width

    for is_sgr, val in chunks:
        if is_sgr:
            style[0], style[1], style[2] = _console_sgr(val, style[0], style[1], style[2])
            continue
        for ch in val:
            if ch == '\n':
                rows.append([])
                st['row'], st['col'] = rows[-1], 0
            elif ch == '\r':
                st['col'] = 0
            elif ch == '\t':
                for _ in range(8 - st['col'] % 8):
                    put(' ')
            elif ch == '\b':
                st['col'] = max(0, st['col'] - 1)
            elif ch >= ' ' and ch != '\x7f':
                put(ch)
    if rows and not rows[-1]:
        rows.pop()
    return rows

def _console_session_rows(session):
    with session['lock']:
        total, raw, cache = session['total'], session['raw'], session['rows_cache']
    if cache and cache[0] == total:
        return cache[1]
    rows = _console_rows(raw)
    with session['lock']:
        session['rows_cache'] = (total, rows)
    return rows

def _console_window(rows, offset):
    # offset = lines scrolled up from the bottom (0 = latest). Returns the clamped value.
    total = len(rows)
    offset = max(0, min(offset, total - CONSOLE_ROWS))
    end = total - offset
    start = max(0, end - CONSOLE_ROWS)
    return rows[start:end], offset, start, end, total

def _console_font():
    if 'font' not in _console_font_cache:
        font = None
        for path in CONSOLE_FONT_PATHS:
            try:
                font = ImageFont.truetype(path, CONSOLE_FONT_SIZE)
                break
            except Exception:
                continue
        if font is None:
            try:
                font = ImageFont.load_default(size=CONSOLE_FONT_SIZE)
            except Exception:
                font = ImageFont.load_default()
        _console_font_cache['font'] = font
    return _console_font_cache['font']

CONSOLE_EMOJI_FONT_PATHS = [
    '/usr/share/fonts/truetype/noto/NotoColorEmoji.ttf',
    '/usr/share/fonts/noto/NotoColorEmoji.ttf',
    '/system/fonts/NotoColorEmoji.ttf',
]
_emoji_cache = {}

def _console_emoji_img(ch, w, h):
    # Render a colour emoji as an RGBA image (NotoColorEmoji). Returns None if the font is missing.
    key = (ch, w, h)
    if key not in _emoji_cache:
        if 'emoji_font' not in _console_font_cache:
            ef = None
            for path in CONSOLE_EMOJI_FONT_PATHS:
                try:
                    ef = ImageFont.truetype(path, 109)
                    break
                except Exception:
                    continue
            _console_font_cache['emoji_font'] = ef
        ef = _console_font_cache['emoji_font']
        out = None
        if ef is not None:
            try:
                tmp = Image.new('RGBA', (160, 160), (0, 0, 0, 0))
                ImageDraw.Draw(tmp).text((0, 0), ch, font=ef, embedded_color=True)
                box = tmp.getbbox()
                if box:
                    out = tmp.crop(box).resize((w, h))
            except Exception:
                out = None
        _emoji_cache[key] = out
    return _emoji_cache[key]

def _console_png(win_rows):
    from io import BytesIO
    font = _console_font()
    try:
        cw = max(1, int(round(font.getlength('M'))))
    except Exception:
        cw = max(1, int(font.getbbox('M')[2]))
    ch = int(CONSOLE_FONT_SIZE * 1.35)
    pad = 10
    img = Image.new('RGB', (pad * 2 + cw * CONSOLE_COLS, pad * 2 + ch * CONSOLE_ROWS), CONSOLE_TERM_BG)
    draw = ImageDraw.Draw(img)
    for r, row in enumerate(win_rows):
        y = pad + r * ch
        for c, (text, fg, bg, bold) in enumerate(row):
            if text == '':                  # second column of an emoji: not drawn separately
                continue
            x = pad + c * cw
            span = 2 if ord(text) >= 0x1F000 else 1
            if bg is not None:
                draw.rectangle([x, y, x + span * cw - 1, y + ch - 1], fill=bg)
            if span == 2:
                em = _console_emoji_img(text, span * cw, ch)
                if em is not None:
                    img.paste(em.convert('RGB'), (x, y), em.split()[3])
                    continue
            if text != ' ':
                color = fg or ((255, 255, 255) if bold else CONSOLE_TERM_FG)
                draw.text((x, y), text, font=font, fill=color)
    bio = BytesIO()
    img.save(bio, format='PNG', optimize=True)
    return bio.getvalue()

def _console_can_render():
    if not PIL_OK:
        return False
    if 'ok' not in _console_render_ok:
        try:
            _console_png([])
            _console_render_ok['ok'] = True
        except Exception as e:
            logger.error(f"Console image render failed, using text mode: {e}")
            _console_render_ok['ok'] = False
    return _console_render_ok['ok']

def _row_plain(row):
    return ''.join(cell[0] for cell in row).rstrip()

def _retry_wait(e, default=2):
    try:
        return int((getattr(e, 'result_json', None) or {}).get('parameters', {}).get('retry_after', default))
    except Exception:
        return default

def _console_markup(ended=False, owner_id=None, file_name=None):
    # Restart (when ended) / Stop Script + Close Console (while running)
    markup = types.InlineKeyboardMarkup(row_width=1)
    if ended:
        markup.row(types.InlineKeyboardButton("🔄 Restart Console", callback_data=f'cs_restart_{owner_id}_{file_name}'))
    else:
        markup.row(types.InlineKeyboardButton("⏹ Stop Script", callback_data=f'cs_stop_{owner_id}_{file_name}'))
        markup.row(types.InlineKeyboardButton("✖ Close Console", callback_data='lc_stop'))
    return markup

def _console_build(session, offset, img, owner_id):
    rows = _console_session_rows(session)
    win, offset, start, end, total = _console_window(rows, offset)
    if session['ended']:
        state = f"⏹ <b>ENDED</b> · exit <code>{session['exit_code']}</code>"
    else:
        state = "🟢 <b>LIVE</b>"
    head = "✦ ─── 📟 <b>CONSOLE</b> ─── ✦"
    title = f"{state}  ·  <code>{_html_escape(session['file_name'])}</code>"
    meta = [f"👤 <code>{owner_id}</code>"]
    try:
        meta.append(f"🕒 {datetime.fromtimestamp(session['started']).strftime('%H:%M')}")
    except Exception:
        pass
    if total:
        meta.append(f"📄 <b>{start + 1}-{end}</b>/{total}  {meter(end, total, 8)}")
    else:
        meta.append("📄 waiting for output…")
    info = "  ·  ".join(meta)
    notes = []
    if session.get('trimmed') and offset >= total - CONSOLE_ROWS and total:
        notes.append("ℹ️ Early output trimmed — use 📜 Logs for the full log.")
    if offset:
        notes.append(f"⏸ Scrolled back {offset} lines (tap ⏬ Latest to return)")
    hint = "✍️ <i>Type here to send input to the script.</i>"
    block = "\n".join([head, title, info] + notes)
    if img:
        text = f"{block}\n{hint}"
        png = _console_png(win)
    else:
        body = _html_escape('\n'.join(_row_plain(r) for r in win)).strip('\n') or '(no output yet)'
        if not session['ended']:
            body += "\n▌"
        text = f"{block}\n<pre>{body}</pre>\n{hint}"
        png = None
    return {'text': text, 'png': png,
            'markup': _console_markup(session['ended'], owner_id, session['instance_key'].split('_', 1)[1] if session.get('instance_key') else session['file_name']),
            'offset': offset, 'key': (session['total'], offset, session['ended'])}

def _console_bio(png):
    from io import BytesIO
    bio = BytesIO(png)
    bio.name = 'console.png'
    return bio

def _console_send_new(chat_id, img, text, png, markup):
    if img:
        return bot.send_photo(chat_id, _console_bio(png), caption=text, parse_mode='HTML', reply_markup=markup)
    return bot.send_message(chat_id, text, parse_mode='HTML', reply_markup=markup)

def _console_edit(chat_id, msg_id, img, text, png, markup):
    if img:
        media = types.InputMediaPhoto(_console_bio(png), caption=text, parse_mode='HTML')
        bot.edit_message_media(media, chat_id, msg_id, reply_markup=markup)
    else:
        bot.edit_message_text(text, chat_id, msg_id, parse_mode='HTML', reply_markup=markup)

def _console_push(chat_id, att, force=False):
    # Update the console message to the current state. Returns the wait time until the next refresh.
    wait = CONSOLE_IMG_REFRESH if att['img'] else CONSOLE_REFRESH_SECONDS
    with att['push_lock']:
        frame = _console_build(att['session'], att['offset'], att['img'], att['owner_id'])
        att['offset'] = frame['offset']
        if not force and frame['key'] == att['last_key']:
            return wait
        try:
            _console_edit(chat_id, att['msg_id'], att['img'], frame['text'], frame['png'], frame['markup'])
            att['last_key'] = frame['key']
        except telebot.apihelper.ApiTelegramException as e:
            err = str(e)
            if 'message is not modified' in err:
                att['last_key'] = frame['key']
            elif getattr(e, 'error_code', None) == 429 or 'Too Many Requests' in err:
                wait = _retry_wait(e)
            elif 'message to edit' in err or "can't be edited" in err:
                try:
                    msg = _console_send_new(chat_id, att['img'], frame['text'], frame['png'], frame['markup'])
                    att['msg_id'] = msg.message_id
                    att['last_key'] = frame['key']
                except Exception as e2:
                    logger.error(f"Console re-send failed: {e2}")
                    wait = 2
            else:
                logger.error(f"Console edit error (will retry): {e}")
                wait = 1
        except Exception as e:
            logger.error(f"Console worker error (will retry): {e}", exc_info=True)
            wait = 1
    return wait

def _console_ui_worker(chat_id, att):
    session = att['session']
    while not att['stop_event'].is_set():
        with console_attach_lock:
            current = console_attachments.get(chat_id)
        if current is not att:
            return
        wait = _console_push(chat_id, att)
        if session['ended'] and att['last_key'] == (session['total'], att['offset'], True):
            return   # script finished: last page stays visible; the attachment stays so paging still works
        att['stop_event'].wait(wait)

def detach_console(chat_id, note=None):
    with console_attach_lock:
        att = console_attachments.pop(chat_id, None)
    if not att:
        return False
    att['stop_event'].set()
    if note:
        try:
            with att['push_lock']:
                frame = _console_build(att['session'], att['offset'], att['img'], att['owner_id'])
                _console_edit(chat_id, att['msg_id'], att['img'], frame['text'] + f"\n{note}",
                              frame['png'], frame['markup'])
        except Exception:
            pass
    return True

def attach_console(chat_id, owner_id, session):
    detach_console(chat_id)   # only one console per chat
    att = {'session': session, 'owner_id': owner_id, 'stop_event': threading.Event(), 'msg_id': None,
           'offset': 0, 'img': False, 'last_key': None, 'push_lock': threading.Lock()}  # Force clean editable text console; never send console screenshots
    try:
        frame = _console_build(session, 0, att['img'], owner_id)
        msg = _console_send_new(chat_id, att['img'], frame['text'], frame['png'], frame['markup'])
    except Exception as e:
        logger.error(f"Console attach failed for chat {chat_id}: {e}", exc_info=True)
        return
    att['msg_id'] = msg.message_id
    att['last_key'] = frame['key']
    with console_attach_lock:
        console_attachments[chat_id] = att
    threading.Thread(target=_console_ui_worker, args=(chat_id, att), daemon=True).start()

def console_page_callback(call):
    chat_id = call.message.chat.id
    with console_attach_lock:
        att = console_attachments.get(chat_id)
    if not att or att['msg_id'] != call.message.message_id:
        bot.answer_callback_query(call.id, "⚠️ This console is no longer active. Open it again.", show_alert=True)
        return
    if not (call.from_user.id == att['owner_id'] or call.from_user.id in admin_ids):
        bot.answer_callback_query(call.id, "⚠️ Permission denied.", show_alert=True)
        return
    with att['push_lock']:   # lock the offset change so it does not race with the worker
        if call.data == 'cpg_up':
            att['offset'] += CONSOLE_PAGE_STEP
        elif call.data == 'cpg_down':
            att['offset'] = max(0, att['offset'] - CONSOLE_PAGE_STEP)
        elif call.data == 'cpg_latest':
            att['offset'] = 0
        elif call.data == 'cpg_top':
            att['offset'] = 10 ** 9          # the window clamps this to the top (first retained line)
    bot.answer_callback_query(call.id)
    _console_push(chat_id, att, force=True)

def console_restart_callback(call):
    try:
        data = call.data[len('cs_restart_'):]
        owner_str, file_name = data.split('_', 1)
        owner_id = int(owner_str)
        if not (call.from_user.id == owner_id or call.from_user.id in admin_ids):
            bot.answer_callback_query(call.id, "⚠️ Permission denied.", show_alert=True); return
        file_info = next((f for f in user_files.get(owner_id, []) if f[0] == _base_file_name(file_name)), None)
        if not file_info:
            bot.answer_callback_query(call.id, "⚠️ File not found.", show_alert=True); return
        user_folder = get_user_folder(owner_id)
        file_name = _base_file_name(file_name)
        file_path = os.path.join(user_folder, file_name)
        if not os.path.exists(file_path):
            bot.answer_callback_query(call.id, "⚠️ File missing. Re-upload it.", show_alert=True); return
        script_key = f"{owner_id}_{file_name}"
        if is_bot_running(owner_id, file_name):
            info = bot_scripts.get(script_key)
            if info:
                kill_process_tree(info)
            bot_scripts.pop(script_key, None)
            time.sleep(FAST_RESTART_GAP)
        bot.answer_callback_query(call.id, "🔄 Restarting script...")
        console_wanted_keys.add(script_key)
        target = run_script if file_info[1] == 'py' else run_js_script
        threading.Thread(target=target, args=(file_path, owner_id, user_folder, file_name, call.message),
                         daemon=True).start()
    except (ValueError, IndexError) as e:
        logger.error(f"Error parsing console restart '{call.data}': {e}")
        bot.answer_callback_query(call.id, "Error: Invalid restart data.", show_alert=True)
    except Exception as e:
        logger.error(f"Error in console_restart_callback: {e}", exc_info=True)
        bot.answer_callback_query(call.id, "Restart failed.", show_alert=True)

def console_stop_script_callback(call):
    """Stop the script behind this live console (instance-aware)."""
    try:
        data = call.data[len('cs_stop_'):]
        owner_str, file_name = data.split('_', 1)
        owner_id = int(owner_str)
        if not (call.from_user.id == owner_id or call.from_user.id in admin_ids):
            bot.answer_callback_query(call.id, "⚠️ Permission denied.", show_alert=True); return
        script_key = f"{owner_id}_{file_name}"
        launch_info.pop(script_key, None)   # user stop: self-heal/watchdog must not restart it
        info = bot_scripts.pop(script_key, None)
        if info:
            kill_process_tree(info)
            bot.answer_callback_query(call.id, f"⏹ Stopping '{_base_file_name(file_name)}'...")
            logger.info(f"[CONSOLE-STOP] {script_key} stopped by {call.from_user.id}")
        else:
            bot.answer_callback_query(call.id, "⚠️ Script is not running.", show_alert=True)
            return
        # Refresh now; the reader thread will mark the session ended (Restart button appears)
        try:
            att = console_attachments.get(call.message.chat.id)
            if att and att.get('session', {}).get('instance_key', script_key) == script_key:
                _console_push(call.message.chat.id, att, force=True)
        except Exception as e:
            logger.debug(f"Console stop refresh skipped: {e}")
    except (ValueError, IndexError) as e:
        logger.error(f"Error parsing console stop '{call.data}': {e}")
        bot.answer_callback_query(call.id, "Error: Invalid stop data.", show_alert=True)
    except Exception as e:
        logger.error(f"Error in console_stop_script_callback: {e}", exc_info=True)
        bot.answer_callback_query(call.id, "Stop failed.", show_alert=True)

def _is_menu_text(text):
    rows = COMMAND_BUTTONS_LAYOUT_USER_SPEC + ADMIN_COMMAND_BUTTONS_LAYOUT_USER_SPEC
    return any(text in row for row in rows) or text in BUTTON_TEXT_TO_LOGIC or text == '💻 Termux'

def _console_input_filter(message):
    try:
        att = console_attachments.get(message.chat.id)
        if not att or not message.text or att['session']['ended']:
            return False
        if message.text.startswith('/') or BOT_CMD_RE.match(message.text) or _is_menu_text(message.text):
            return False
        uid = message.from_user.id
        return uid == att['owner_id'] or uid in admin_ids
    except Exception:
        return False

@bot.message_handler(func=_console_input_filter, content_types=['text'])
def console_input_message(message):
    att = console_attachments.get(message.chat.id)
    if not att:
        return
    if console_send_input(att['session'], message.text):
        try:
            bot.delete_message(message.chat.id, message.message_id)   # remove the submitted input when Telegram permits it
        except Exception as e:
            logger.warning(f"Could not delete console input message: {e}")
        # Refresh the single console message immediately so echoed input/output appears without waiting.
        try:
            _console_push(message.chat.id, att, force=True)
        except Exception as e:
            logger.debug(f"Console immediate refresh skipped: {e}")
    else:
        bot.reply_to(message, "⚠️ Input not sent. The script has stopped or is not running.")

def live_console_callback(call):
    try:
        _, owner_str, file_name = call.data.split('_', 2)
        owner_id = int(owner_str)
        requesting_user_id = call.from_user.id
        if not (requesting_user_id == owner_id or requesting_user_id in admin_ids):
            bot.answer_callback_query(call.id, "⚠️ Permission denied.", show_alert=True); return
        info = bot_scripts.get(f"{owner_id}_{file_name}")
        session = info.get('console') if info else None
        if not session or not is_bot_running(owner_id, file_name):
            bot.answer_callback_query(call.id, "⚠️ Script is not running. Start it first.", show_alert=True); return
        attach_console(call.message.chat.id, owner_id, session)
        bot.answer_callback_query(call.id, "📟 Console opened. Type here.")
    except (ValueError, IndexError) as e:
        logger.error(f"Error parsing console callback '{call.data}': {e}")
        bot.answer_callback_query(call.id, "Error: Invalid console data.", show_alert=True)
    except Exception as e:
        logger.error(f"Error in live_console_callback: {e}", exc_info=True)
        bot.answer_callback_query(call.id, "Could not open the console.", show_alert=True)

def live_console_stop_callback(call):
    if detach_console(call.message.chat.id, note="⏏ Console closed. The script keeps running."):
        bot.answer_callback_query(call.id, "⏏ Console closed.")
    else:
        bot.answer_callback_query(call.id, "This console is already closed.")

# --- Project (zip folder) view: Start All ---
def _project_scripts(user_id, project):
    return sorted((f, t) for f, t in user_files.get(user_id, []) if f.startswith(project + '/'))

def _project_view(user_id, project):
    scripts = _project_scripts(user_id, project)
    running = sum(1 for f, _ in scripts if is_bot_running(user_id, f))
    text = f"📁 Project: {project}\nFiles: {len(scripts)} | Running: {running}/{len(scripts)}\nClick a file to manage it."
    markup = types.InlineKeyboardMarkup(row_width=1)
    for f, t in scripts:
        icon = "🟢 Running" if is_bot_running(user_id, f) else "🔴 Stopped"
        markup.add(types.InlineKeyboardButton(f"{f.split('/', 1)[1]} ({t}) - {icon}", callback_data=f'file_{user_id}_{f}'))
    project_cb = _project_token(project)
    markup.row(types.InlineKeyboardButton("▶️ Start All", callback_data=f'proj_startall_{user_id}_{project_cb}'),
               types.InlineKeyboardButton("🔙 Back to Files", callback_data='check_files'))
    markup.row(types.InlineKeyboardButton("🗑️ Delete All", callback_data=f'proj_delall_{user_id}_{project_cb}'))
    return text, markup

def _project_start_all_worker(message_obj, owner_id, project):
    user_folder = get_user_folder(owner_id)
    scripts = _project_scripts(owner_id, project)
    if not scripts:
        return
    main_rel = next((f for n in MAIN_SCRIPT_NAMES for f, _ in scripts if os.path.basename(f) == n), None)
    if main_rel:
        console_main_keys.add(f"{owner_id}_{main_rel}")
    ordered = [s for s in scripts if s[0] != main_rel] + [s for s in scripts if s[0] == main_rel]
    for file_name, ftype in ordered:
        if is_bot_running(owner_id, file_name):
            continue
        path = os.path.join(user_folder, file_name)
        if not os.path.exists(path):
            continue
        target = run_script if ftype == 'py' else run_js_script
        threading.Thread(target=target, args=(path, owner_id, user_folder, file_name, message_obj), daemon=True).start()
        time.sleep(FAST_LAUNCH_GAP)
    time.sleep(0.5)
    text, markup = _project_view(owner_id, project)
    try:
        bot.edit_message_text(text, message_obj.chat.id, message_obj.message_id, reply_markup=markup)
    except telebot.apihelper.ApiTelegramException as e:
        if "message is not modified" not in str(e): logger.error(f"Project view refresh failed: {e}")

def _parse_owner_project(call, prefix):
    data = call.data[len(prefix):]
    owner_str, project_id = data.split('_', 1)
    owner_id = int(owner_str)

    # Resolve the short callback token against this user's known ZIP folders.
    # Keep legacy raw-name callbacks working where possible.
    projects = {name.split('/', 1)[0] for name, _ in user_files.get(owner_id, []) if '/' in name}
    for project in projects:
        if _project_token(project) == project_id:
            return owner_id, project

    if project_id in projects:
        return owner_id, project_id
    raise ValueError("ZIP project callback expired or project not found")

def project_view_callback(call):
    try:
        owner_id, project = _parse_owner_project(call, 'proj_view_')
        if not (call.from_user.id == owner_id or call.from_user.id in admin_ids):
            bot.answer_callback_query(call.id, "⚠️ Permission denied.", show_alert=True); return
        if not _project_scripts(owner_id, project):
            bot.answer_callback_query(call.id, "⚠️ Project not found.", show_alert=True); return
        bot.answer_callback_query(call.id)
        text, markup = _project_view(owner_id, project)
        bot.edit_message_text(text, call.message.chat.id, call.message.message_id, reply_markup=markup)
    except (ValueError, IndexError) as e:
        logger.error(f"Error parsing project view '{call.data}': {e}")
        bot.answer_callback_query(call.id, "Error: Invalid project data.", show_alert=True)
    except Exception as e:
        logger.error(f"Error in project_view_callback: {e}", exc_info=True)
        bot.answer_callback_query(call.id, "Could not open project.", show_alert=True)

def project_startall_callback(call):
    try:
        owner_id, project = _parse_owner_project(call, 'proj_startall_')
        if not (call.from_user.id == owner_id or call.from_user.id in admin_ids):
            bot.answer_callback_query(call.id, "⚠️ Permission denied.", show_alert=True); return
        if not _project_scripts(owner_id, project):
            bot.answer_callback_query(call.id, "⚠️ Project not found.", show_alert=True); return
        bot.answer_callback_query(call.id, "▶️ Starting all scripts...")
        threading.Thread(target=_project_start_all_worker, args=(call.message, owner_id, project), daemon=True).start()
    except (ValueError, IndexError) as e:
        logger.error(f"Error parsing start-all '{call.data}': {e}")
        bot.answer_callback_query(call.id, "Error: Invalid data.", show_alert=True)
    except Exception as e:
        logger.error(f"Error in project_startall_callback: {e}", exc_info=True)
        bot.answer_callback_query(call.id, "Could not start scripts.", show_alert=True)

def project_delete_ask_callback(call):
    """Step 1 of Delete All: ask for confirmation. Nothing is deleted here."""
    try:
        owner_id, project = _parse_owner_project(call, 'proj_delall_')
        if not (call.from_user.id == owner_id or call.from_user.id in admin_ids):
            bot.answer_callback_query(call.id, "⚠️ Permission denied.", show_alert=True); return
        if not _project_scripts(owner_id, project):
            bot.answer_callback_query(call.id, "⚠️ Project not found.", show_alert=True); return
        token = _project_token(project)
        markup = types.InlineKeyboardMarkup(row_width=2)
        markup.row(types.InlineKeyboardButton("✅ Yes, delete", callback_data=f'proj_delyes_{owner_id}_{token}'),
                   types.InlineKeyboardButton("❌ Cancel", callback_data=f'proj_view_{owner_id}_{token}'))
        bot.answer_callback_query(call.id)
        bot.edit_message_text(f"⚠️ Project {project} will be stopped and deleted.\nAre you sure you want to delete?",
                              call.message.chat.id, call.message.message_id, reply_markup=markup)
    except Exception as e:
        logger.error(f"Error in project_delete_ask_callback: {e}", exc_info=True)
        bot.answer_callback_query(call.id, "Error.", show_alert=True)

def project_delete_all_callback(call):
    """Delete a whole project folder and all its files in one click (no confirmation)."""
    try:
        owner_id, project = _parse_owner_project(call, 'proj_delyes_')
        if not (call.from_user.id == owner_id or call.from_user.id in admin_ids):
            bot.answer_callback_query(call.id, "⚠️ Permission denied.", show_alert=True); return
        scripts = _project_scripts(owner_id, project)
        if not scripts:
            bot.answer_callback_query(call.id, "⚠️ Project not found.", show_alert=True); return
        if '/' in project or project in ('', '.', '..'):
            bot.answer_callback_query(call.id, "❌ Invalid project name.", show_alert=True); return

        bot.answer_callback_query(call.id, f"🗑️ Deleting project {project}...")

        # 1) Stop every running script of this project
        for file_name, _ in scripts:
            script_key = f"{owner_id}_{file_name}"
            if is_bot_running(owner_id, file_name):
                process_info = bot_scripts.get(script_key)
                if process_info: kill_process_tree(process_info)
            if script_key in bot_scripts: del bot_scripts[script_key]
            console_main_keys.discard(script_key)
            launch_info.pop(script_key, None)
        time.sleep(0.5)

        # 2) Remove DB + in-memory records for each file
        for file_name, _ in scripts:
            remove_user_file_db(owner_id, file_name)

        # 3) Delete the whole project folder (scripts, logs, requirements, etc.)
        project_dir = os.path.join(get_user_folder(owner_id), project)
        if os.path.isdir(project_dir):
            shutil.rmtree(project_dir, ignore_errors=True)
            logger.info(f"Deleted project folder: {project_dir}")
        remove_zip_project_db(owner_id, project)
        backup.purge_from_backups(owner_id, projects=[project])

        try:
            bot.edit_message_text(
                f"🗑️ Project `{project}` and all its files have been deleted.",
                call.message.chat.id, call.message.message_id,
                reply_markup=types.InlineKeyboardMarkup().add(
                    types.InlineKeyboardButton("🔙 Back to Files", callback_data='check_files')),
                parse_mode='Markdown')
        except Exception as e:
            logger.error(f"Error editing msg after project delete: {e}")
            bot.send_message(call.message.chat.id, f"🗑️ Project `{project}` deleted.", parse_mode='Markdown')
    except (ValueError, IndexError) as e:
        logger.error(f"Error parsing project delete '{call.data}': {e}")
        bot.answer_callback_query(call.id, "Error: Invalid data.", show_alert=True)
    except Exception as e:
        logger.error(f"Error in project_delete_all_callback: {e}", exc_info=True)
        bot.answer_callback_query(call.id, "Could not delete project.", show_alert=True)

def speed_callback(call):
    user_id = call.from_user.id
    chat_id = call.message.chat.id
    
    # Check if user is banned
    if is_user_banned(user_id):
        bot.answer_callback_query(call.id, "❌ You are banned from using this bot.", show_alert=True)
        return
    
    # Check mandatory subscription first
    is_subscribed, not_joined = check_mandatory_subscription(user_id)
    if not is_subscribed and user_id not in admin_ids:
        subscription_message, markup = create_subscription_check_message(not_joined)
        bot.answer_callback_query(call.id)
        try:
            bot.edit_message_text(subscription_message, chat_id, call.message.message_id, reply_markup=markup, parse_mode='Markdown')
        except:
            bot.send_message(chat_id, subscription_message, reply_markup=markup, parse_mode='Markdown')
        return
        
    start_cb_ping_time = time.time() 
    try:
        bot.edit_message_text("🏃 Testing speed...", chat_id, call.message.message_id)
        bot.send_chat_action(chat_id, 'typing') 
        response_time = round((time.time() - start_cb_ping_time) * 1000, 2)
        status = "🔓 Unlocked" if not bot_locked else "🔒 Locked"
        if user_id == OWNER_ID: user_level = "👑 Owner"
        elif user_id in admin_ids: user_level = "🛡️ Admin"
        elif user_id in user_subscriptions and user_subscriptions[user_id].get('expiry', datetime.min) > datetime.now(): user_level = "⭐ Premium"
        else: user_level = "🆓 Free User"
        speed_msg = (f"⚡ Bot Speed & Status:\n\n⏱️ API Response Time: {response_time} ms\n"
                     f"🚦 Bot Status: {status}\n"
                     f"👤 Your Level: {user_level}")
        bot.answer_callback_query(call.id)
        # Temporarily show the result in the existing dashboard message, then restore
        # the main menu after 10 seconds so navigation remains available.
        speed_message_id = call.message.message_id
        bot.edit_message_text(speed_msg, chat_id, speed_message_id)
        def _restore_speed_menu():
            try:
                bot.edit_message_text("〽️ Main Menu", chat_id, speed_message_id,
                                      reply_markup=create_main_menu_inline(user_id))
            except Exception as restore_error:
                logger.debug("Could not restore main menu after speed result: %s", restore_error)
        restore_timer = threading.Timer(10, _restore_speed_menu)
        restore_timer.daemon = True
        restore_timer.start()
    except Exception as e:
         logger.error(f"Error during speed test (cb): {e}", exc_info=True)
         bot.answer_callback_query(call.id, "Error in speed test.", show_alert=True)
         try: bot.edit_message_text("〽️ Main Menu", chat_id, call.message.message_id, reply_markup=create_main_menu_inline(user_id))
         except Exception: pass

def back_to_main_callback(call):
    user_id = call.from_user.id
    chat_id = call.message.chat.id
    
    # Check if user is banned
    if is_user_banned(user_id):
        bot.answer_callback_query(call.id, "❌ You are banned from using this bot.", show_alert=True)
        return
    
    # Check mandatory subscription first
    is_subscribed, not_joined = check_mandatory_subscription(user_id)
    if not is_subscribed and user_id not in admin_ids:
        subscription_message, markup = create_subscription_check_message(not_joined)
        bot.answer_callback_query(call.id)
        try:
            bot.edit_message_text(subscription_message, chat_id, call.message.message_id, reply_markup=markup, parse_mode='Markdown')
        except:
            bot.send_message(chat_id, subscription_message, reply_markup=markup, parse_mode='Markdown')
        return
        
    main_menu_text = build_welcome_text(user_id, call.from_user.first_name, menu=True)
    try:
        bot.answer_callback_query(call.id)
        bot.edit_message_text(main_menu_text, chat_id, call.message.message_id,
                              reply_markup=create_main_menu_inline(user_id), parse_mode='Markdown')
    except telebot.apihelper.ApiTelegramException as e:
         if "message is not modified" in str(e): logger.warning("Msg not modified (back_to_main).")
         else: logger.error(f"API error on back_to_main: {e}")
    except Exception as e: logger.error(f"Error handling back_to_main: {e}", exc_info=True)

# --- Admin Callback Implementations (for Inline Buttons) ---
def subscription_management_callback(call):
    bot.answer_callback_query(call.id)
    try:
        bot.edit_message_text("💳 Subscription Management\nSelect action:",
                              call.message.chat.id, call.message.message_id, reply_markup=create_subscription_menu())
    except Exception as e: logger.error(f"Error showing sub menu: {e}")

def my_profile_callback(call):
    bot.answer_callback_query(call.id)
    markup = types.InlineKeyboardMarkup(row_width=2)
    markup.row(types.InlineKeyboardButton('📂 My Files', callback_data='check_files'),
               types.InlineKeyboardButton('💎 VIP Price', callback_data='vip_price'))
    markup.row(types.InlineKeyboardButton('🔙 Back to Main', callback_data='back_to_main'))
    try:
        bot.edit_message_text(_my_profile_text(call.from_user.id, call.from_user),
                              call.message.chat.id, call.message.message_id,
                              reply_markup=markup, parse_mode='Markdown')
    except Exception as e:
        logger.error(f"My profile edit failed: {e}", exc_info=True)

def my_runall_callback(call):
    uid = call.from_user.id
    folder = get_user_folder(uid)
    started = 0; skipped = 0
    for fn, ft in list(user_files.get(uid, [])):
        if is_bot_running(uid, fn):
            skipped += 1; continue
        path = os.path.join(folder, fn)
        if not os.path.exists(path):
            continue
        target = run_script if ft == 'py' else run_js_script if ft == 'js' else None
        if target is None:
            continue
        threading.Thread(target=target, args=(path, uid, folder, fn, call.message), daemon=True).start()
        started += 1
        time.sleep(FAST_LAUNCH_GAP)
    bot.answer_callback_query(call.id, f"▶️ Starting {started} script(s)...")
    text = (f"{header('RUN ALL MY SCRIPTS', '▶️')}\n\n"
            f"✅ Started: *{started}*\n⏭ Already running: *{skipped}*\n\n"
            f"(Per-user limit {MAX_RUNNING_PER_USER} and server RAM guard still apply.)")
    try:
        bot.edit_message_text(text, call.message.chat.id, call.message.message_id,
                              reply_markup=build_files_markup(uid), parse_mode='Markdown')
    except Exception as e:
        logger.error(f"Run-all-mine edit failed: {e}", exc_info=True)

def my_stopall_callback(call):
    uid = call.from_user.id
    killed = 0
    for key, info in list(bot_scripts.items()):
        if info.get('script_owner_id') == uid and _proc_alive(info):
            killed += _kill_instance_key(key)
    bot.answer_callback_query(call.id, f"⏹ Stopped {killed} instance(s).")
    text = (f"{header('STOP ALL MINE', '⏹')}\n\n"
            f"✅ Stopped *{killed}* of your running instance(s).")
    try:
        bot.edit_message_text(text, call.message.chat.id, call.message.message_id,
                              reply_markup=build_files_markup(uid), parse_mode='Markdown')
    except Exception as e:
        logger.error(f"Stop-all-mine edit failed: {e}", exc_info=True)

def stats_callback(call): # Called by user and admin
    bot.answer_callback_query(call.id)
    _logic_statistics(call.message) 
    try:
        bot.edit_message_reply_markup(call.message.chat.id, call.message.message_id,
                                      reply_markup=create_main_menu_inline(call.from_user.id))
    except Exception as e:
        logger.error(f"Error updating menu after stats_callback: {e}")

def lock_bot_callback(call):
    global bot_locked; bot_locked = True
    logger.warning(f"Bot locked by Admin {call.from_user.id}")
    bot.answer_callback_query(call.id, "🔒 Bot locked.")
    try: bot.edit_message_reply_markup(call.message.chat.id, call.message.message_id, reply_markup=create_main_menu_inline(call.from_user.id))
    except Exception as e: logger.error(f"Error updating menu (lock): {e}")

def unlock_bot_callback(call):
    global bot_locked; bot_locked = False
    logger.warning(f"Bot unlocked by Admin {call.from_user.id}")
    bot.answer_callback_query(call.id, "🔓 Bot unlocked.")
    try: bot.edit_message_reply_markup(call.message.chat.id, call.message.message_id, reply_markup=create_main_menu_inline(call.from_user.id))
    except Exception as e: logger.error(f"Error updating menu (unlock): {e}")

def run_all_scripts_callback(call): # Added
    _logic_run_all_scripts(call) # Pass the call object

def broadcast_init_callback(call):
    bot.answer_callback_query(call.id)
    msg = bot.send_message(call.message.chat.id, "📢 Send message to broadcast.\n/cancel to abort.")
    bot.register_next_step_handler(msg, process_broadcast_message)

def _broadcast_recipients(segment='all'):
    users = set(active_users)
    def is_vip(u):
        if u not in vip_users:
            return False
        exp = vip_expiry.get(u)
        return exp is None or exp > datetime.now()
    def is_sub(u):
        s = user_subscriptions.get(u) or {}
        exp = s.get('expiry')
        return bool(exp and exp > datetime.now())
    if segment == 'vip':
        return sorted(u for u in users if is_vip(u))
    if segment == 'sub':
        return sorted(u for u in users if is_vip(u) or is_sub(u))
    if segment == 'free':
        return sorted(u for u in users if not is_vip(u) and not is_sub(u))
    return sorted(users)

def process_broadcast_message(message):
    user_id = message.from_user.id
    if user_id not in admin_ids: bot.reply_to(message, "⚠️ Not authorized."); return
    if message.text and message.text.lower() == '/cancel': bot.reply_to(message, "Broadcast cancelled."); return

    broadcast_content = message.text # Can also handle photos, videos etc. if message.content_type is checked
    if not broadcast_content and not (message.photo or message.video or message.document or message.sticker or message.voice or message.audio): # If no text and no other media
         bot.reply_to(message, "⚠️ Cannot broadcast empty message. Send text or media, or /cancel.")
         msg = bot.send_message(message.chat.id, "📢 Send broadcast message or /cancel.")
         bot.register_next_step_handler(msg, process_broadcast_message)
         return

    markup = types.InlineKeyboardMarkup(row_width=2)
    markup.row(types.InlineKeyboardButton(f"🌍 All ({len(_broadcast_recipients('all'))})", callback_data="bcseg_all"),
               types.InlineKeyboardButton(f"💎 VIP ({len(_broadcast_recipients('vip'))})", callback_data="bcseg_vip"))
    markup.row(types.InlineKeyboardButton(f"⭐ Premium+VIP ({len(_broadcast_recipients('sub'))})", callback_data="bcseg_sub"),
               types.InlineKeyboardButton(f"🆓 Free ({len(_broadcast_recipients('free'))})", callback_data="bcseg_free"))
    markup.row(types.InlineKeyboardButton("❌ Cancel", callback_data="cancel_broadcast"))

    preview_text = broadcast_content[:1000].strip() if broadcast_content else "(Media message)"
    bot.reply_to(message, f"⚠️ Who should receive this broadcast?\n\n```\n{preview_text}\n```",
                         reply_markup=markup, parse_mode='Markdown')

def handle_confirm_broadcast(call):
    user_id = call.from_user.id
    chat_id = call.message.chat.id
    if user_id not in admin_ids: bot.answer_callback_query(call.id, "⚠️ Admin only.", show_alert=True); return
    segment = call.data.rsplit('_', 1)[1] if call.data.startswith('bcseg_') else 'all'
    if segment not in ('all', 'vip', 'sub', 'free'):
        segment = 'all'
    recipients = _broadcast_recipients(segment)
    try:
        original_message = call.message.reply_to_message
        if not original_message: raise ValueError("Could not retrieve original message.")

        # Check content type and get content
        broadcast_text = None
        broadcast_photo_id = None
        broadcast_video_id = None
        # Add other types as needed: document, sticker, voice, audio

        if original_message.text:
            broadcast_text = original_message.text
        elif original_message.photo:
            broadcast_photo_id = original_message.photo[-1].file_id # Get highest quality
        elif original_message.video:
            broadcast_video_id = original_message.video.file_id
        # Add more elif for other content types
        else:
            raise ValueError("Message has no text or supported media for broadcast.")

        bot.answer_callback_query(call.id, "🚀 Starting broadcast...")
        bot.edit_message_text(f"📢 Broadcasting ({segment}) to {len(recipients)} users...",
                              chat_id, call.message.message_id, reply_markup=None)
        # Pass all potential content types to execute_broadcast
        thread = threading.Thread(target=execute_broadcast, args=(
            broadcast_text, broadcast_photo_id, broadcast_video_id, 
            original_message.caption if (broadcast_photo_id or broadcast_video_id) else None, # Pass caption
            chat_id), kwargs={'segment': segment})
        thread.start()
    except ValueError as ve: 
        logger.error(f"Error retrieving msg for broadcast confirm: {ve}")
        bot.edit_message_text(f"❌ Error starting broadcast: {ve}", chat_id, call.message.message_id, reply_markup=None)
    except Exception as e:
        logger.error(f"Error in handle_confirm_broadcast: {e}", exc_info=True)
        bot.edit_message_text("❌ Unexpected error during broadcast confirm.", chat_id, call.message.message_id, reply_markup=None)

def handle_cancel_broadcast(call):
    bot.answer_callback_query(call.id, "Broadcast cancelled.")
    bot.delete_message(call.message.chat.id, call.message.message_id)
    # Optionally delete the original message too if call.message.reply_to_message exists
    if call.message.reply_to_message:
        try: bot.delete_message(call.message.chat.id, call.message.reply_to_message.message_id)
        except: pass

def execute_broadcast(broadcast_text, photo_id, video_id, caption, admin_chat_id, segment='all'):
    sent_count = 0; failed_count = 0; blocked_count = 0
    start_exec_time = time.time() 
    users_to_broadcast = _broadcast_recipients(segment); total_users = len(users_to_broadcast)
    logger.info(f"Executing broadcast ({segment}) to {total_users} users.")
    batch_size = 25; delay_batches = 1.5

    for i, user_id_bc in enumerate(users_to_broadcast): # Renamed
        try:
            if broadcast_text:
                bot.send_message(user_id_bc, broadcast_text, parse_mode='Markdown', keep=True)
            elif photo_id:
                bot.send_photo(user_id_bc, photo_id, caption=caption, parse_mode='Markdown' if caption else None, keep=True)
            elif video_id:
                bot.send_video(user_id_bc, video_id, caption=caption, parse_mode='Markdown' if caption else None, keep=True)
            # Add other send methods for other types
            sent_count += 1
        except telebot.apihelper.ApiTelegramException as e:
            err_desc = str(e).lower()
            if any(s in err_desc for s in ["bot was blocked", "user is deactivated", "chat not found", "kicked from", "restricted"]): 
                logger.warning(f"Broadcast failed to {user_id_bc}: User blocked/inactive.")
                blocked_count += 1
            elif "flood control" in err_desc or "too many requests" in err_desc:
                retry_after = 5; match = re.search(r"retry after (\d+)", err_desc)
                if match: retry_after = int(match.group(1)) + 1 
                logger.warning(f"Flood control. Sleeping {retry_after}s...")
                time.sleep(retry_after)
                try: # Retry once
                    if broadcast_text: bot.send_message(user_id_bc, broadcast_text, parse_mode='Markdown', keep=True)
                    elif photo_id: bot.send_photo(user_id_bc, photo_id, caption=caption, parse_mode='Markdown' if caption else None, keep=True)
                    elif video_id: bot.send_video(user_id_bc, video_id, caption=caption, parse_mode='Markdown' if caption else None, keep=True)
                    sent_count += 1
                except Exception as e_retry: logger.error(f"Broadcast retry failed to {user_id_bc}: {e_retry}"); failed_count +=1
            else: logger.error(f"Broadcast failed to {user_id_bc}: {e}"); failed_count += 1
        except Exception as e: logger.error(f"Unexpected error broadcasting to {user_id_bc}: {e}"); failed_count += 1

        if (i + 1) % batch_size == 0 and i < total_users - 1:
            logger.info(f"Broadcast batch {i//batch_size + 1} sent. Sleeping {delay_batches}s...")
            time.sleep(delay_batches)
        elif i % 5 == 0: time.sleep(0.2) 

    duration = round(time.time() - start_exec_time, 2)
    result_msg = (f"📢 Broadcast Complete! ({segment})\n\n✅ Sent: {sent_count}\n❌ Failed: {failed_count}\n"
                  f"🚫 Blocked/Inactive: {blocked_count}\n👥 Targets: {total_users}\n⏱️ Duration: {duration}s")
    logger.info(result_msg)
    try: bot.send_message(admin_chat_id, result_msg)
    except Exception as e: logger.error(f"Failed to send broadcast result to admin {admin_chat_id}: {e}")

def _boosts_card_text(uid):
    lines = _boost_lines(uid)
    if lines:
        body = "\n".join(lines)
    else:
        body = "(no paid boosts)"
    return (f"{header('PAID BOOSTS', '🛒')}\n\n"
            f"👤 User: *{_profile_name(uid) or '—'}* (`{_profile_username(uid) or '—'}`)\n"
            f"🆔 ID: `{uid}`\n"
            f"💾 Storage limit: *{format_storage_size(_effective_storage_limit(uid))}*\n"
            f"📦 ZIP limit: *{get_user_zip_limit(uid)}*\n"
            f"🤖 Per-user running cap: *{MAX_RUNNING_PER_USER + _user_boost(uid)['running']}*\n\n"
            f"{divider(12)}\n{body}")

def _boost_grid_markup(uid):
    markup = types.InlineKeyboardMarkup(row_width=3)
    markup.row(
        types.InlineKeyboardButton("💾 +50MB", callback_data=f'boostadd_{uid}_storage_mb_50'),
        types.InlineKeyboardButton("💾 +200MB", callback_data=f'boostadd_{uid}_storage_mb_200'),
        types.InlineKeyboardButton("💾 +1GB", callback_data=f'boostadd_{uid}_storage_mb_1024'))
    markup.row(
        types.InlineKeyboardButton("🤖 +1 run", callback_data=f'boostadd_{uid}_running_1'),
        types.InlineKeyboardButton("🤖 +3 run", callback_data=f'boostadd_{uid}_running_3'),
        types.InlineKeyboardButton("🤖 +5 run", callback_data=f'boostadd_{uid}_running_5'))
    markup.row(
        types.InlineKeyboardButton("📦 +5 ZIP", callback_data=f'boostadd_{uid}_zip_5'),
        types.InlineKeyboardButton("📦 +20 ZIP", callback_data=f'boostadd_{uid}_zip_20'),
        types.InlineKeyboardButton("🔄 AutoRestart∞", callback_data=f'boostadd_{uid}_autoheal_1'))
    markup.row(types.InlineKeyboardButton("🗑️ Remove All Boosts", callback_data=f'boostclear_{uid}'))
    markup.row(types.InlineKeyboardButton("🔙 Admin Panel", callback_data='admin_panel'))
    return markup

def boosts_menu_callback(call):
    bot.answer_callback_query(call.id)
    markup = types.InlineKeyboardMarkup(row_width=1)
    markup.add(types.InlineKeyboardButton("🎁 Grant Boosts to User", callback_data='boost_grant'))
    markup.add(types.InlineKeyboardButton("📋 View User Boosts", callback_data='boost_view'))
    if call.from_user.id == OWNER_ID:
        markup.add(types.InlineKeyboardButton("💰 Set Boost Price List", callback_data='boost_price_set'))
    markup.add(types.InlineKeyboardButton("🔙 Back to Admin Panel", callback_data='admin_panel'))
    try:
        bot.edit_message_text(
            f"{header('PAID BOOSTS', '🛒')}\n\n"
            f"Sell boost packs, take payment outside the bot, then grant them here.\n"
            f"Boosts apply instantly and are saved in the database.\n\n"
            f"{_boost_price_text()}",
            call.message.chat.id, call.message.message_id, reply_markup=markup, parse_mode='Markdown')
    except Exception as e:
        logger.error(f"Boosts menu failed: {e}", exc_info=True)

def _boost_price_text():
    return bot_settings.get('boost_price') or DEFAULT_BOOST_PRICE

def boost_grant_init_callback(call):
    bot.answer_callback_query(call.id)
    msg = bot.send_message(call.message.chat.id, "🛒 Enter the buyer's User ID.\n/cancel to abort.")
    bot.register_next_step_handler(msg, _boost_id_step)

def _boost_id_step(message):
    if message.from_user.id not in admin_ids:
        return
    if message.text and message.text.strip() == '/cancel':
        bot.reply_to(message, "❌ Cancelled."); return
    try:
        uid = int((message.text or '').strip())
    except Exception:
        bot.reply_to(message, "❌ Invalid ID. Send a numeric user ID."); return
    bot.reply_to(message, _boosts_card_text(uid) + "\n\nTap a pack to grant it:",
                 reply_markup=_boost_grid_markup(uid), parse_mode='Markdown')

def boost_view_init_callback(call):
    bot.answer_callback_query(call.id)
    msg = bot.send_message(call.message.chat.id, "📋 Enter User ID to view their boosts.\n/cancel to abort.")
    bot.register_next_step_handler(msg, _boost_view_id_step)

def _boost_view_id_step(message):
    if message.from_user.id not in admin_ids:
        return
    if message.text and message.text.strip() == '/cancel':
        bot.reply_to(message, "❌ Cancelled."); return
    try:
        uid = int((message.text or '').strip())
    except Exception:
        bot.reply_to(message, "❌ Invalid ID. Send a numeric user ID."); return
    bot.reply_to(message, _boosts_card_text(uid), parse_mode='Markdown')

def boost_add_callback(call):
    try:
        _parts = call.data.split('_')
        uid = int(_parts[1]); amount = int(_parts[-1]); kind = '_'.join(_parts[2:-1])
    except Exception:
        bot.answer_callback_query(call.id, "Error: Invalid boost.", show_alert=True); return
    if kind not in ('storage_mb', 'running', 'zip', 'autoheal'):
        bot.answer_callback_query(call.id, "Error: Invalid boost.", show_alert=True); return
    new_boosts = apply_user_boost(uid, kind, amount, call.from_user.id)
    label = {'storage_mb': f"+{amount} MB storage", 'running': f"+{amount} running slot(s)",
             'zip': f"+{amount} ZIP project(s)", 'autoheal': "Unlimited auto-restart"}[kind]
    bot.answer_callback_query(call.id, f"✅ Granted: {label}")
    try:
        bot.send_message(uid,
                         f"{header('BOOST ACTIVATED', '🛒')}\n\n🎁 You received: *{label}*\n"
                         f"Thank you for your purchase! Use /profile to see your boosts.",
                         parse_mode='Markdown', keep=True, message_effect_id=EFFECT_PARTY)
    except Exception as e:
        logger.debug(f"[BOOST] notify user {uid} failed: {e}")
    _send_premium_sticker(uid, '🎉')
    try:
        bot.edit_message_text(_boosts_card_text(uid) + "\n\nTap a pack to grant more:",
                              call.message.chat.id, call.message.message_id,
                              reply_markup=_boost_grid_markup(uid), parse_mode='Markdown')
    except Exception as e:
        logger.error(f"Boost add edit failed: {e}", exc_info=True)

def boost_clear_ask_callback(call):
    try:
        uid = int(call.data.rsplit('_', 1)[1])
    except Exception:
        bot.answer_callback_query(call.id, "Error: Invalid user.", show_alert=True); return
    markup = types.InlineKeyboardMarkup(row_width=2)
    markup.row(types.InlineKeyboardButton("✅ Yes, remove all", callback_data=f'boostclearA_{uid}'),
               types.InlineKeyboardButton("❌ Cancel", callback_data='admin_panel'))
    bot.answer_callback_query(call.id)
    bot.edit_message_text(f"⚠️ Remove ALL paid boosts from user `{uid}`?",
                          call.message.chat.id, call.message.message_id, reply_markup=markup, parse_mode='Markdown')

def boost_clear_callback(call):
    try:
        uid = int(call.data.rsplit('_', 1)[1])
    except Exception:
        bot.answer_callback_query(call.id, "Error: Invalid user.", show_alert=True); return
    clear_user_boosts(uid, call.from_user.id)
    bot.answer_callback_query(call.id, "🗑️ Boosts removed.")
    try:
        bot.edit_message_text(_boosts_card_text(uid) + "\n\n(All boosts removed.)",
                              call.message.chat.id, call.message.message_id, reply_markup=None, parse_mode='Markdown')
    except Exception:
        pass

def boost_price_set_init_callback(call):
    bot.answer_callback_query(call.id)
    msg = bot.send_message(call.message.chat.id, "💰 Enter boost price list text (one pack per line).\n/cancel to abort.")
    bot.register_next_step_handler(msg, _process_set_boost_price)

def _process_set_boost_price(message):
    if message.from_user.id != OWNER_ID:
        bot.reply_to(message, "⚠️ Owner only."); return
    text = (message.text or '').strip()
    if not text or text.lower() == '/cancel':
        bot.reply_to(message, "Price update cancelled."); return
    if len(text) > 500:
        bot.reply_to(message, "⚠️ Keep it under 500 characters."); return
    try:
        save_bot_setting_db('boost_price', text)
        bot.reply_to(message, f"✅ Boost price list set:\n{text}")
    except Exception as e:
        logger.error(f"Error saving boost price: {e}", exc_info=True)
        bot.reply_to(message, "Error.")

def admin_panel_callback(call):
    bot.answer_callback_query(call.id)
    try:
        bot.edit_message_text("👑 Admin Panel\nManage admins (Owner actions may be restricted).",
                              call.message.chat.id, call.message.message_id, reply_markup=create_admin_panel(call.from_user.id))
    except Exception as e: logger.error(f"Error showing admin panel: {e}")

def add_admin_init_callback(call):
    bot.answer_callback_query(call.id)
    msg = bot.send_message(call.message.chat.id, "👑 Enter User ID to promote to Admin.\n/cancel to abort.")
    bot.register_next_step_handler(msg, process_add_admin_id)

def process_add_admin_id(message):
    owner_id_check = message.from_user.id 
    if owner_id_check != OWNER_ID: bot.reply_to(message, "⚠️ Owner only."); return
    if message.text.lower() == '/cancel': bot.reply_to(message, "Admin promotion cancelled."); return
    try:
        new_admin_id = int(message.text.strip())
        if new_admin_id <= 0: raise ValueError("ID must be positive")
        if new_admin_id == OWNER_ID: bot.reply_to(message, "⚠️ Owner is already Owner."); return
        if new_admin_id in admin_ids: bot.reply_to(message, f"⚠️ User `{new_admin_id}` already Admin."); return
        add_admin_db(new_admin_id, owner_id_check) 
        logger.warning(f"Admin {new_admin_id} added by Owner {owner_id_check}.")
        bot.reply_to(message, f"✅ User `{new_admin_id}` promoted to Admin.")
        try: bot.send_message(new_admin_id, "🎉 Congrats! You are now an Admin.")
        except Exception as e: logger.error(f"Failed to notify new admin {new_admin_id}: {e}")
    except ValueError:
        bot.reply_to(message, "⚠️ Invalid ID. Send numerical ID or /cancel.")
        msg = bot.send_message(message.chat.id, "👑 Enter User ID to promote or /cancel.")
        bot.register_next_step_handler(msg, process_add_admin_id)
    except Exception as e: logger.error(f"Error processing add admin: {e}", exc_info=True); bot.reply_to(message, "Error.")

def remove_admin_init_callback(call):
    bot.answer_callback_query(call.id)
    msg = bot.send_message(call.message.chat.id, "👑 Enter User ID of Admin to remove.\n/cancel to abort.")
    bot.register_next_step_handler(msg, process_remove_admin_id)

def process_remove_admin_id(message):
    owner_id_check = message.from_user.id
    if owner_id_check != OWNER_ID: bot.reply_to(message, "⚠️ Owner only."); return
    if message.text.lower() == '/cancel': bot.reply_to(message, "Admin removal cancelled."); return
    try:
        admin_id_remove = int(message.text.strip()) # Renamed
        if admin_id_remove <= 0: raise ValueError("ID must be positive")
        if admin_id_remove == OWNER_ID: bot.reply_to(message, "⚠️ Owner cannot remove self."); return
        if admin_id_remove not in admin_ids: bot.reply_to(message, f"⚠️ User `{admin_id_remove}` not Admin."); return
        if remove_admin_db(admin_id_remove): 
            logger.warning(f"Admin {admin_id_remove} removed by Owner {owner_id_check}.")
            bot.reply_to(message, f"✅ Admin `{admin_id_remove}` removed.")
            try: bot.send_message(admin_id_remove, "ℹ️ You are no longer an Admin.")
            except Exception as e: logger.error(f"Failed to notify removed admin {admin_id_remove}: {e}")
        else: bot.reply_to(message, f"❌ Failed to remove admin `{admin_id_remove}`. Check logs.")
    except ValueError:
        bot.reply_to(message, "⚠️ Invalid ID. Send numerical ID or /cancel.")
        msg = bot.send_message(message.chat.id, "👑 Enter Admin ID to remove or /cancel.")
        bot.register_next_step_handler(msg, process_remove_admin_id)
    except Exception as e: logger.error(f"Error processing remove admin: {e}", exc_info=True); bot.reply_to(message, "Error.")

def list_admins_callback(call):
    bot.answer_callback_query(call.id)
    try:
        admin_list_str = "\n".join(f"- `{aid}` {'(Owner)' if aid == OWNER_ID else ''}" for aid in sorted(list(admin_ids)))
        if not admin_list_str: admin_list_str = "(No Owner/Admins configured!)"
        bot.edit_message_text(f"👑 Current Admins:\n\n{admin_list_str}", call.message.chat.id,
                              call.message.message_id, reply_markup=create_admin_panel(), parse_mode='Markdown')
    except Exception as e: logger.error(f"Error listing admins: {e}")

def add_subscription_init_callback(call):
    bot.answer_callback_query(call.id)
    msg = bot.send_message(call.message.chat.id, "💳 Enter User ID & days (e.g., `12345678 30`).\n/cancel to abort.")
    bot.register_next_step_handler(msg, process_add_subscription_details)

def process_add_subscription_details(message):
    admin_id_check = message.from_user.id 
    if admin_id_check not in admin_ids: bot.reply_to(message, "⚠️ Not authorized."); return
    if message.text.lower() == '/cancel': bot.reply_to(message, "Sub add cancelled."); return
    try:
        parts = message.text.split();
        if len(parts) != 2: raise ValueError("Incorrect format")
        sub_user_id = int(parts[0].strip()); days = int(parts[1].strip())
        if sub_user_id <= 0 or days <= 0: raise ValueError("User ID/days must be positive")

        current_expiry = user_subscriptions.get(sub_user_id, {}).get('expiry')
        start_date_new_sub = datetime.now() # Renamed
        if current_expiry and current_expiry > start_date_new_sub: start_date_new_sub = current_expiry
        new_expiry = start_date_new_sub + timedelta(days=days)
        save_subscription(sub_user_id, new_expiry)

        logger.info(f"Sub for {sub_user_id} by admin {admin_id_check}. Expiry: {new_expiry:%Y-%m-%d}")
        bot.reply_to(message, f"✅ Sub for `{sub_user_id}` by {days} days.\nNew expiry: {new_expiry:%Y-%m-%d}")
        try: bot.send_message(sub_user_id, f"🎉 Sub activated/extended by {days} days! Expires: {new_expiry:%Y-%m-%d}.")
        except Exception as e: logger.error(f"Failed to notify {sub_user_id} of new sub: {e}")
    except ValueError as e:
        bot.reply_to(message, f"⚠️ Invalid: {e}. Format: `ID days` or /cancel.")
        msg = bot.send_message(message.chat.id, "💳 Enter User ID & days, or /cancel.")
        bot.register_next_step_handler(msg, process_add_subscription_details)
    except Exception as e: logger.error(f"Error processing add sub: {e}", exc_info=True); bot.reply_to(message, "Error.")

def remove_subscription_init_callback(call):
    bot.answer_callback_query(call.id)
    msg = bot.send_message(call.message.chat.id, "💳 Enter User ID to remove sub.\n/cancel to abort.")
    bot.register_next_step_handler(msg, process_remove_subscription_id)

def process_remove_subscription_id(message):
    admin_id_check = message.from_user.id
    if admin_id_check not in admin_ids: bot.reply_to(message, "⚠️ Not authorized."); return
    if message.text.lower() == '/cancel': bot.reply_to(message, "Sub removal cancelled."); return
    try:
        sub_user_id_remove = int(message.text.strip()) # Renamed
        if sub_user_id_remove <= 0: raise ValueError("ID must be positive")
        if sub_user_id_remove not in user_subscriptions:
            bot.reply_to(message, f"⚠️ User `{sub_user_id_remove}` no active sub in memory."); return
        remove_subscription_db(sub_user_id_remove) 
        logger.warning(f"Sub removed for {sub_user_id_remove} by admin {admin_id_check}.")
        bot.reply_to(message, f"✅ Sub for `{sub_user_id_remove}` removed.")
        try: bot.send_message(sub_user_id_remove, "ℹ️ Your subscription removed by admin.")
        except Exception as e: logger.error(f"Failed to notify {sub_user_id_remove} of sub removal: {e}")
    except ValueError:
        bot.reply_to(message, "⚠️ Invalid ID. Send numerical ID or /cancel.")
        msg = bot.send_message(message.chat.id, "💳 Enter User ID to remove sub from, or /cancel.")
        bot.register_next_step_handler(msg, process_remove_subscription_id)
    except Exception as e: logger.error(f"Error processing remove sub: {e}", exc_info=True); bot.reply_to(message, "Error.")

def check_subscription_init_callback(call):
    bot.answer_callback_query(call.id)
    msg = bot.send_message(call.message.chat.id, "💳 Enter User ID to check sub.\n/cancel to abort.")
    bot.register_next_step_handler(msg, process_check_subscription_id)

def process_check_subscription_id(message):
    admin_id_check = message.from_user.id
    if admin_id_check not in admin_ids: bot.reply_to(message, "⚠️ Not authorized."); return
    if message.text.lower() == '/cancel': bot.reply_to(message, "Sub check cancelled."); return
    try:
        sub_user_id_check = int(message.text.strip()) # Renamed
        if sub_user_id_check <= 0: raise ValueError("ID must be positive")
        if sub_user_id_check in user_subscriptions:
            expiry_dt = user_subscriptions[sub_user_id_check].get('expiry')
            if expiry_dt:
                if expiry_dt > datetime.now():
                    days_left = (expiry_dt - datetime.now()).days
                    bot.reply_to(message, f"✅ User `{sub_user_id_check}` active sub.\nExpires: {expiry_dt:%Y-%m-%d %H:%M:%S} ({days_left} days left).")
                else:
                    bot.reply_to(message, f"⚠️ User `{sub_user_id_check}` expired sub (On: {expiry_dt:%Y-%m-%d %H:%M:%S}).")
                    remove_subscription_db(sub_user_id_check) # Clean up
            else: bot.reply_to(message, f"⚠️ User `{sub_user_id_check}` in sub list, but expiry missing. Re-add if needed.")
        else: bot.reply_to(message, f"ℹ️ User `{sub_user_id_check}` no active sub record.")
    except ValueError:
        bot.reply_to(message, "⚠️ Invalid ID. Send numerical ID or /cancel.")
        msg = bot.send_message(message.chat.id, "💳 Enter User ID to check, or /cancel.")
        bot.register_next_step_handler(msg, process_check_subscription_id)
    except Exception as e: logger.error(f"Error processing check sub: {e}", exc_info=True); bot.reply_to(message, "Error.")

# --- VIP & Price (Owner manages, users view) ---
def get_vip_price():
    return bot_settings.get('vip_price') or DEFAULT_VIP_PRICE

def _db_exec(sql, params=()):
    conn = _db_connect()
    try:
        conn.execute(sql, params)
        conn.commit()
    finally:
        conn.close()

VIP_PERMANENT_WORDS = ('permanent', 'perm', 'permanant', 'pernent', 'lifetime', 'forever')
VIP_DURATION_RE = re.compile(r'^(\d+)\s*(minutes?|mins?|hours?|hrs?|h|days?|d|weeks?|w|months?)$')

def parse_vip_duration(text):
    # Returns (timedelta, label); timedelta None means permanent. Raises ValueError on bad input.
    t = (text or '').strip().lower()
    if t in VIP_PERMANENT_WORDS:
        return None, 'Permanent'
    m = VIP_DURATION_RE.match(t)
    if not m:
        raise ValueError("bad duration")
    n = int(m.group(1))
    if n <= 0:
        raise ValueError("bad duration")
    unit = m.group(2)
    if unit.startswith('min'):
        delta = timedelta(minutes=n)
    elif unit.startswith('h'):
        delta = timedelta(hours=n)
    elif unit.startswith('d'):
        delta = timedelta(days=n)
    elif unit.startswith('w'):
        delta = timedelta(weeks=n)
    else:
        delta = timedelta(days=30 * n)  # month
    return delta, f"{n} {unit}"

def save_vip_user_db(user_id, added_by, expiry=None):
    exp_str = expiry.isoformat() if expiry else None
    _db_exec('INSERT OR REPLACE INTO vip_users (user_id, added_by, added_date, expiry) VALUES (?, ?, ?, ?)',
             (user_id, added_by, datetime.now().isoformat(), exp_str))
    vip_users.add(user_id)
    vip_expiry[user_id] = expiry
    logger.info(f"VIP added: {user_id} by {added_by}, expiry: {exp_str or 'permanent'}")

def remove_vip_user_db(user_id):
    _db_exec('DELETE FROM vip_users WHERE user_id = ?', (user_id,))
    vip_users.discard(user_id)
    vip_expiry.pop(user_id, None)
    logger.info(f"VIP removed: {user_id}")

def vip_expiry_loop(interval=10):
    # VIP is removed automatically as soon as its time runs out
    while True:
        try:
            now = datetime.now()
            expired = [uid for uid, exp in list(vip_expiry.items()) if exp and exp <= now]
            for uid in expired:
                remove_vip_user_db(uid)
                logger.info(f"VIP expired: {uid}")
                try:
                    bot.send_message(uid, "⏰ Your VIP plan has expired. Your storage is back to the normal limit.")
                except Exception as e:
                    logger.error(f"Failed to notify VIP expiry {uid}: {e}")
        except Exception as e:
            logger.error(f"VIP expiry loop error: {e}", exc_info=True)
        time.sleep(interval)

def save_bot_setting_db(key, value):
    _db_exec('INSERT OR REPLACE INTO bot_settings (key, value) VALUES (?, ?)', (key, value))
    bot_settings[key] = value

def create_vip_menu():
    markup = types.InlineKeyboardMarkup(row_width=2)
    markup.row(
        types.InlineKeyboardButton('➕ Add VIP', callback_data='add_vip'),
        types.InlineKeyboardButton('➖ Remove VIP', callback_data='remove_vip')
    )
    markup.row(
        types.InlineKeyboardButton('📋 List VIP', callback_data='list_vip'),
        types.InlineKeyboardButton('💰 Set VIP Price', callback_data='set_vip_price')
    )
    markup.row(types.InlineKeyboardButton('🔙 Back to Admin Panel', callback_data='admin_panel'))
    return markup

def vip_management_callback(call):
    bot.answer_callback_query(call.id)
    text = (f"💎 VIP Management\nVIP users get unlimited storage.\n"
            f"💰 Current VIP Price: {get_vip_price()}\n\nSelect action:")
    try:
        bot.edit_message_text(text, call.message.chat.id, call.message.message_id, reply_markup=create_vip_menu())
    except Exception as e: logger.error(f"Error showing VIP menu: {e}")

def add_vip_init_callback(call):
    bot.answer_callback_query(call.id)
    msg = bot.send_message(call.message.chat.id,
                           "💎 Send User ID and duration in one message:\n"
                           "`123456789 7 days`\n`123456789 1 hour`\n`123456789 permanent`\n\n"
                           "Units: minute, hour, day, week, month\n/cancel to abort.",
                           parse_mode='Markdown')
    bot.register_next_step_handler(msg, process_add_vip_id)

def process_add_vip_id(message):
    if message.from_user.id != OWNER_ID: bot.reply_to(message, "⚠️ Owner only."); return
    text = (message.text or '').strip()
    if text.lower() == '/cancel': bot.reply_to(message, "VIP add cancelled."); return
    parts = text.split(None, 1)
    try:
        if len(parts) != 2: raise ValueError("format")
        vip_uid = int(parts[0])
        if vip_uid <= 0: raise ValueError("id")
        delta, label = parse_vip_duration(parts[1])
    except ValueError:
        bot.reply_to(message, "⚠️ Wrong format.\nExample: 123456789 7 days  ya  123456789 permanent")
        msg = bot.send_message(message.chat.id, "💎 Send User ID + duration again, or /cancel.")
        bot.register_next_step_handler(msg, process_add_vip_id)
        return
    try:
        now = datetime.now()
        if delta is None:
            expiry = None
        else:
            cur = vip_expiry.get(vip_uid)
            base = cur if (cur and cur > now) else now   # if the VIP is still active, the time is added to it
            expiry = base + delta
        save_vip_user_db(vip_uid, OWNER_ID, expiry)
        when = 'Permanent' if expiry is None else f"{expiry:%Y-%m-%d %H:%M}"
        bot.reply_to(message, f"✅ User {vip_uid} is now VIP.\n⏳ Duration: {label}\n📅 Valid till: {when}")
        try:
            bot.send_message(vip_uid, f"💎 Congratulations! You are now VIP (unlimited storage).\n📅 Valid till: {when}")
        except Exception as e:
            logger.error(f"Failed to notify VIP user {vip_uid}: {e}")
    except Exception as e:
        logger.error(f"Error adding VIP: {e}", exc_info=True)
        bot.reply_to(message, "Error.")

def remove_vip_init_callback(call):
    bot.answer_callback_query(call.id)
    msg = bot.send_message(call.message.chat.id, "💎 Enter User ID to remove VIP.\n/cancel to abort.")
    bot.register_next_step_handler(msg, process_remove_vip_id)

def process_remove_vip_id(message):
    if message.from_user.id != OWNER_ID: bot.reply_to(message, "⚠️ Owner only."); return
    text = (message.text or '').strip()
    if text.lower() == '/cancel': bot.reply_to(message, "VIP remove cancelled."); return
    try:
        vip_uid = int(text)
        if vip_uid not in vip_users:
            bot.reply_to(message, f"⚠️ User {vip_uid} is not in the VIP list."); return
        remove_vip_user_db(vip_uid)
        bot.reply_to(message, f"✅ VIP removed for user {vip_uid}. (Existing files will not be deleted)")
        try: bot.send_message(vip_uid, "ℹ️ Your VIP has been removed by an admin.")
        except Exception as e: logger.error(f"Failed to notify {vip_uid} of VIP removal: {e}")
    except ValueError:
        bot.reply_to(message, "⚠️ Invalid ID. Send a numeric ID or /cancel.")
        msg = bot.send_message(message.chat.id, "💎 Enter User ID to remove VIP, or /cancel.")
        bot.register_next_step_handler(msg, process_remove_vip_id)
    except Exception as e: logger.error(f"Error removing VIP: {e}", exc_info=True); bot.reply_to(message, "Error.")

def list_vip_callback(call):
    bot.answer_callback_query(call.id)
    if not vip_users:
        text = f"💎 No VIP users yet.\n\n💰 Current VIP Price:\n{get_vip_price()}"
    else:
        lines = []
        for u in sorted(vip_users):
            exp = vip_expiry.get(u)
            lines.append(f"• {u} — " + ('Permanent' if exp is None else f"till {exp:%Y-%m-%d %H:%M}"))
        text = "💎 VIP Users:\n" + "\n".join(lines)
    try:
        bot.edit_message_text(text, call.message.chat.id, call.message.message_id, reply_markup=create_vip_menu())
    except Exception as e: logger.error(f"Error listing VIP: {e}")

def set_vip_price_init_callback(call):
    bot.answer_callback_query(call.id)
    msg = bot.send_message(call.message.chat.id, "💰 Enter VIP price text (e.g. ₹100 / month, ya $2 lifetime).\n/cancel to abort.")
    bot.register_next_step_handler(msg, process_set_vip_price)

def process_set_vip_price(message):
    if message.from_user.id != OWNER_ID: bot.reply_to(message, "⚠️ Owner only."); return
    text = (message.text or '').strip()
    if not text or text.lower() == '/cancel': bot.reply_to(message, "Price update cancelled."); return
    if len(text) > 300: bot.reply_to(message, "⚠️ Keep the price text under 300 characters."); return
    try:
        save_bot_setting_db('vip_price', text)
        bot.reply_to(message, f"✅ VIP price set: {text}")
    except Exception as e: logger.error(f"Error saving VIP price: {e}", exc_info=True); bot.reply_to(message, "Error.")

def _vip_info_text(user_id):
    if has_unlimited_storage(user_id):
        status = "✅ Your storage is already unlimited."
        exp = vip_expiry.get(user_id)
        if user_id in vip_users and exp:
            status += f"\n⏳ VIP valid till: {exp:%Y-%m-%d %H:%M}"
    else:
        status = f"📦 Your storage: {storage_display_text(user_id)}"
    _own_boosts = _boost_lines(user_id)
    _own_boost_txt = ("\n\n🛒 Your active boosts:\n" + "\n".join(_own_boosts)) if _own_boosts else ""
    return (f"💎 VIP Plan\n\n💰 Price:\n{get_vip_price()}\n♾️ Benefit: Unlimited storage\n\n"
            f"{status}{_own_boost_txt}\n\n"
            f"🛒 Paid Boosts (buy packs from the owner):\n{_boost_price_text()}\n\n"
            f"To buy VIP or boosts, contact the owner.")

def _vip_info_markup(back=True):
    markup = types.InlineKeyboardMarkup()
    markup.add(types.InlineKeyboardButton('📞 Contact Owner', url=f'https://t.me/{YOUR_USERNAME.replace("@", "")}'))
    if back:
        markup.add(types.InlineKeyboardButton('🔙 Back to Main', callback_data='back_to_main'))
    return markup

def vip_price_callback(call):
    bot.answer_callback_query(call.id)
    try:
        bot.edit_message_text(_vip_info_text(call.from_user.id), call.message.chat.id,
                              call.message.message_id, reply_markup=_vip_info_markup())
    except Exception as e: logger.error(f"Error showing VIP price: {e}")

def _logic_vip_price(message):
    bot.reply_to(message, _vip_info_text(message.from_user.id), reply_markup=_vip_info_markup(back=False))

# --- User Management Callbacks ---
def user_management_callback(call):
    bot.answer_callback_query(call.id)
    try:
        bot.edit_message_text("👥 User Management\nSelect action:", call.message.chat.id, 
                              call.message.message_id, reply_markup=create_user_management_menu())
    except Exception as e: logger.error(f"Error showing user management menu: {e}")

def ban_user_callback(call):
    bot.answer_callback_query(call.id)
    msg = bot.send_message(call.message.chat.id, "🚫 Enter User ID to ban and reason (e.g., `12345678 Spamming`)\n/cancel to cancel")
    bot.register_next_step_handler(msg, process_ban_user)

def process_ban_user(message):
    admin_id = message.from_user.id
    if admin_id not in admin_ids: bot.reply_to(message, "⚠️ Not authorized."); return
    
    if message.text.lower() == '/cancel':
        bot.reply_to(message, "❌ Ban cancelled.")
        return
    
    try:
        parts = message.text.split()
        if len(parts) < 2:
            bot.reply_to(message, "⚠️ Format: `user_id reason`\nExample: `12345678 Spamming`")
            return
        
        user_id = int(parts[0])
        reason = ' '.join(parts[1:])
        
        if user_id <= 0: raise ValueError("ID must be positive")
        if user_id == OWNER_ID: bot.reply_to(message, "⚠️ Cannot ban owner."); return
        if user_id in admin_ids: bot.reply_to(message, "⚠️ Cannot ban admin."); return
        
        if ban_user_db(user_id, reason, admin_id):
            bot.reply_to(message, f"✅ User `{user_id}` banned.\nReason: {reason}")
            # Stop all scripts for banned user
            for file_name, _ in user_files.get(user_id, []):
                script_key = f"{user_id}_{file_name}"
                if script_key in bot_scripts:
                    kill_process_tree(bot_scripts[script_key])
                    del bot_scripts[script_key]
                launch_info.pop(script_key, None)
            
            try:
                bot.send_message(user_id, f"🚫 You have been banned from using this bot.\nReason: {reason}")
            except Exception as e:
                logger.error(f"Failed to notify banned user {user_id}: {e}")
        else:
            bot.reply_to(message, "❌ Failed to ban user.")
            
    except ValueError:
        bot.reply_to(message, "⚠️ Invalid user ID. Must be a number.")
    except Exception as e:
        logger.error(f"Error banning user: {e}", exc_info=True)
        bot.reply_to(message, f"❌ Error: {str(e)}")

def unban_user_callback(call):
    bot.answer_callback_query(call.id)
    msg = bot.send_message(call.message.chat.id, "✅ Enter User ID to unban\n/cancel to cancel")
    bot.register_next_step_handler(msg, process_unban_user)

def process_unban_user(message):
    admin_id = message.from_user.id
    if admin_id not in admin_ids: bot.reply_to(message, "⚠️ Not authorized."); return
    
    if message.text.lower() == '/cancel':
        bot.reply_to(message, "❌ Unban cancelled.")
        return
    
    try:
        user_id = int(message.text.strip())
        if user_id <= 0: raise ValueError("ID must be positive")
        
        if user_id not in banned_users:
            bot.reply_to(message, f"ℹ️ User `{user_id}` is not banned.")
            return
        
        if unban_user_db(user_id):
            bot.reply_to(message, f"✅ User `{user_id}` unbanned.")
            try:
                bot.send_message(user_id, "✅ Your ban has been lifted. You can now use the bot again.")
            except Exception as e:
                logger.error(f"Failed to notify unbanned user {user_id}: {e}")
        else:
            bot.reply_to(message, "❌ Failed to unban user.")
            
    except ValueError:
        bot.reply_to(message, "⚠️ Invalid user ID. Must be a number.")
    except Exception as e:
        logger.error(f"Error unbanning user: {e}", exc_info=True)
        bot.reply_to(message, f"❌ Error: {str(e)}")

def user_info_callback(call):
    bot.answer_callback_query(call.id)
    msg = bot.send_message(call.message.chat.id, "👤 Enter User ID to get info\n/cancel to cancel")
    bot.register_next_step_handler(msg, process_user_info)

def process_user_info(message):
    admin_id = message.from_user.id
    if admin_id not in admin_ids: bot.reply_to(message, "⚠️ Not authorized."); return
    
    if message.text.lower() == '/cancel':
        bot.reply_to(message, "❌ Info request cancelled.")
        return
    
    try:
        user_id = int(message.text.strip())
        if user_id <= 0: raise ValueError("ID must be positive")
        
        # Gather user information (profile saved on /start + usage)
        prof = _get_user_profile(user_id) or {}
        info_parts = []
        info_parts.append(header(f'USER {user_id}', '👤'))
        info_parts.append("")
        info_parts.append(f"👤 **Name:** {_md_safe((prof.get('first_name') or '') + ' ' + (prof.get('last_name') or ''))}")
        info_parts.append(f"🔗 **Username:** @{prof['username']}" if prof.get('username') else "🔗 **Username:** —")
        info_parts.append(f"🆔 **User ID:** `{user_id}`")
        if prof.get('language_code'):
            info_parts.append(f"🌐 **Language:** `{prof['language_code']}`")
        info_parts.append(f"🕒 **Joined:** `{str(prof.get('joined_at'))[:19] if prof.get('joined_at') else '—'}`")
        info_parts.append(f"👀 **Last seen:** `{str(prof.get('last_seen_at'))[:19] if prof.get('last_seen_at') else '—'}`")
        info_parts.append("")

        # Status
        if user_id == OWNER_ID:
            info_parts.append("👑 **Status:** Owner")
        elif user_id in admin_ids:
            info_parts.append("🛡️ **Status:** Admin")
        elif user_id in banned_users:
            info_parts.append("🚫 **Status:** Banned")
        elif user_id in vip_users:
            exp = vip_expiry.get(user_id)
            info_parts.append(f"💎 **Status:** VIP" + (f" (expires in {(exp - datetime.now()).days} days)" if exp and exp > datetime.now() else " (permanent)" if exp is None and user_id in vip_users else ""))
        elif user_id in user_subscriptions:
            expiry = user_subscriptions[user_id].get('expiry')
            if expiry and expiry > datetime.now():
                days_left = (expiry - datetime.now()).days
                info_parts.append(f"⭐ **Status:** Premium (Expires in {days_left} days)")
            else:
                info_parts.append("🆓 **Status:** Free User (Expired subscription)")
        else:
            info_parts.append("🆓 **Status:** Free User")

        # Usage
        file_count = get_user_file_count(user_id)
        file_limit = get_user_file_limit(user_id)
        info_parts.append(f"📁 **Single Files:** {file_count}/{file_limit if file_limit != float('inf') else 'Unlimited'}")
        info_parts.append(f"📚 **ZIP Projects:** {zip_usage_text(user_id)}")
        info_parts.append(f"💾 **Storage Used:** {storage_display_text(user_id)}")

        # Custom limit
        if user_id in user_limits:
            info_parts.append(f"⚙️ **Custom Limit:** {user_limits[user_id]}")

        # Active scripts (instances)
        _total, _counts = _running_counts()
        running_scripts = _counts.get(user_id, 0)
        info_parts.append(f"🤖 **Running Scripts:** {running_scripts}")

        if user_id in active_users:
            info_parts.append("🟢 **Registered:** Yes (in active users)")
        
        info_text = "\n".join(info_parts)
        bot.reply_to(message, info_text, parse_mode='Markdown')
        
    except ValueError:
        bot.reply_to(message, "⚠️ Invalid user ID. Must be a number.")
    except Exception as e:
        logger.error(f"Error getting user info: {e}", exc_info=True)
        bot.reply_to(message, f"❌ Error: {str(e)}")

def all_users_callback(call):
    bot.answer_callback_query(call.id)
    try:
        if not active_users:
            bot.edit_message_text("👥 No active users yet.", call.message.chat.id, call.message.message_id)
            return
        
        users_list = list(active_users)
        chunk_size = 12
        total_pages = (len(users_list) + chunk_size - 1) // chunk_size
        
        # Create pagination
        current_page = 0
        display_users_list(call.message.chat.id, call.message.message_id, users_list, current_page, total_pages, chunk_size)
        
    except Exception as e:
        logger.error(f"Error displaying all users: {e}", exc_info=True)
        bot.answer_callback_query(call.id, "Error displaying users.", show_alert=True)

def display_users_list(chat_id, message_id, users_list, page, total_pages, chunk_size):
    start_idx = page * chunk_size
    end_idx = min(start_idx + chunk_size, len(users_list))
    
    user_chunk = users_list[start_idx:end_idx]
    
    message_text = f"👥 **Active Users** (Page {page + 1}/{total_pages})\n\n"
    for i, user_id in enumerate(user_chunk, start=start_idx + 1):
        status = ""
        if user_id == OWNER_ID: status = "👑"
        elif user_id in admin_ids: status = "🛡️"
        elif user_id in banned_users: status = "🚫"
        elif user_id in user_subscriptions and user_subscriptions[user_id].get('expiry', datetime.min) > datetime.now():
            status = "⭐"
        else: status = "🆓"
        
        _name = _profile_name(user_id) or "Unknown"
        _uname = _profile_username(user_id) or "—"
        message_text += f"{i}. {_name} ({_uname}) · `{user_id}` {status} · 📁 {get_user_file_count(user_id)} files\n"
    
    markup = types.InlineKeyboardMarkup(row_width=3)
    
    if total_pages > 1:
        page_buttons = []
        if page > 0:
            page_buttons.append(types.InlineKeyboardButton("⬅️ Previous", callback_data=f"users_page_{page-1}"))
        
        page_buttons.append(types.InlineKeyboardButton(f"{page+1}/{total_pages}", callback_data="noop"))
        
        if page < total_pages - 1:
            page_buttons.append(types.InlineKeyboardButton("Next ➡️", callback_data=f"users_page_{page+1}"))
        
        markup.row(*page_buttons)
    
    markup.row(types.InlineKeyboardButton("🔙 Back to User Management", callback_data='user_management'))
    
    try:
        bot.edit_message_text(message_text, chat_id, message_id, reply_markup=markup, parse_mode='Markdown')
    except Exception as e:
        logger.error(f"Error editing users list: {e}")

@bot.callback_query_handler(func=lambda call: call.data.startswith('users_page_'))
def handle_users_page(call):
    if call.from_user.id not in admin_ids:
        bot.answer_callback_query(call.id, "⚠️ Admin only.", show_alert=True)
        return
    
    try:
        page = int(call.data.split('_')[2])
        users_list = list(active_users)
        chunk_size = 12
        total_pages = (len(users_list) + chunk_size - 1) // chunk_size
        
        if 0 <= page < total_pages:
            bot.answer_callback_query(call.id)
            display_users_list(call.message.chat.id, call.message.message_id, users_list, page, total_pages, chunk_size)
    except Exception as e:
        logger.error(f"Error handling users page: {e}", exc_info=True)
        bot.answer_callback_query(call.id, "Error.", show_alert=True)

def set_user_limit_callback(call):
    bot.answer_callback_query(call.id)
    msg = bot.send_message(call.message.chat.id, "🔧 Enter User ID and new limit (e.g., `12345678 50`)\n/cancel to cancel")
    bot.register_next_step_handler(msg, process_set_user_limit)

def process_set_user_limit(message):
    admin_id = message.from_user.id
    if admin_id not in admin_ids: bot.reply_to(message, "⚠️ Not authorized."); return
    
    if message.text.lower() == '/cancel':
        bot.reply_to(message, "❌ Limit set cancelled.")
        return
    
    try:
        parts = message.text.split()
        if len(parts) != 2: raise ValueError("Format: user_id limit")
        
        user_id = int(parts[0])
        limit = int(parts[1])
        
        if user_id <= 0 or limit <= 0: raise ValueError("ID and limit must be positive")
        
        if set_user_limit_db(user_id, limit, admin_id):
            bot.reply_to(message, f"✅ Set file limit {limit} for user `{user_id}`")
            try:
                bot.send_message(user_id, f"⚙️ Your file upload limit has been set to {limit}")
            except Exception as e:
                logger.error(f"Failed to notify user {user_id}: {e}")
        else:
            bot.reply_to(message, "❌ Failed to set limit.")
            
    except ValueError as e:
        bot.reply_to(message, f"⚠️ Invalid input: {e}\nFormat: `user_id limit`")
    except Exception as e:
        logger.error(f"Error setting user limit: {e}", exc_info=True)
        bot.reply_to(message, f"❌ Error: {str(e)}")

def remove_user_limit_callback(call):
    bot.answer_callback_query(call.id)
    msg = bot.send_message(call.message.chat.id, "🗑️ Enter User ID to remove custom limit\n/cancel to cancel")
    bot.register_next_step_handler(msg, process_remove_user_limit)

def process_remove_user_limit(message):
    admin_id = message.from_user.id
    if admin_id not in admin_ids: bot.reply_to(message, "⚠️ Not authorized."); return
    
    if message.text.lower() == '/cancel':
        bot.reply_to(message, "❌ Limit removal cancelled.")
        return
    
    try:
        user_id = int(message.text.strip())
        if user_id <= 0: raise ValueError("ID must be positive")
        
        if user_id not in user_limits:
            bot.reply_to(message, f"ℹ️ User `{user_id}` has no custom limit.")
            return
        
        if remove_user_limit_db(user_id):
            bot.reply_to(message, f"✅ Removed custom limit for user `{user_id}`")
            try:
                bot.send_message(user_id, "⚙️ Your custom file limit has been removed")
            except Exception as e:
                logger.error(f"Failed to notify user {user_id}: {e}")
        else:
            bot.reply_to(message, "❌ Failed to remove limit.")
            
    except ValueError:
        bot.reply_to(message, "⚠️ Invalid user ID. Must be a number.")
    except Exception as e:
        logger.error(f"Error removing user limit: {e}", exc_info=True)
        bot.reply_to(message, f"❌ Error: {str(e)}")

# --- Admin Settings Callbacks ---
def admin_settings_callback(call):
    bot.answer_callback_query(call.id)
    try:
        bot.edit_message_text("⚙️ Admin Settings\nSelect action:", call.message.chat.id, 
                              call.message.message_id, reply_markup=create_admin_settings_menu())
    except Exception as e: logger.error(f"Error showing admin settings: {e}")

def system_info_callback(call):
    bot.answer_callback_query(call.id)
    try:
        # Get system information
        import platform
        
        info_parts = []
        
        # Bot info
        info_parts.append("🤖 **Bot Information:**")
        info_parts.append(f"• Python: {platform.python_version()}")
        info_parts.append(f"• Platform: {platform.platform()}")
        info_parts.append(f"• Host uptime: {_fmt_uptime(time.time() - psutil.boot_time())}")
        info_parts.append(f"• Bot uptime: {_fmt_uptime(time.time() - _BOT_STARTED_AT)}")
        
        # System info
        info_parts.append("\n💻 **System Information:**")
        try:
            cpu_percent = psutil.cpu_percent(interval=1)
            memory = psutil.virtual_memory()
            disk = psutil.disk_usage('/')
            
            info_parts.append(f"• CPU Usage: {cpu_percent}%")
            _cg = _cgroup_memory()
            if _cg:
                _usage, _limit = _cg
                info_parts.append(f"• Container RAM: {_usage * 100.0 / _limit:.0f}% used ({_usage // (1024 * 1024)}MB/{_limit // (1024 * 1024)}MB)")
            info_parts.append(f"• Host Memory: {memory.percent}% used ({memory.used//1024//1024}MB/{memory.total//1024//1024}MB)")
            info_parts.append(f"• Disk: {disk.percent}% used ({disk.used//1024//1024}MB/{disk.total//1024//1024}MB)")
        except Exception as e:
            info_parts.append(f"• System stats error: {str(e)}")
        
        # Bot stats
        info_parts.append("\n📊 **Bot Statistics:**")
        info_parts.append(f"• Active Users: {len(active_users)}")
        info_parts.append(f"• Running Scripts: {_running_counts()[0]}")
        info_parts.append(f"• Script cap: {MAX_RUNNING_TOTAL} total / {MAX_RUNNING_PER_USER} per user")
        info_parts.append(f"• Total Files: {sum(len(files) for files in user_files.values())}")
        info_parts.append(f"• Bot Status: {'🔒 Locked' if bot_locked else '🔓 Unlocked'}")
        
        info_text = "\n".join(info_parts)
        
        bot.edit_message_text(info_text, call.message.chat.id, call.message.message_id, 
                              reply_markup=create_admin_settings_menu(), parse_mode='Markdown')
    except Exception as e:
        logger.error(f"Error showing system info: {e}", exc_info=True)
        bot.answer_callback_query(call.id, "Error showing system info.", show_alert=True)

def bot_performance_callback(call):
    bot.answer_callback_query(call.id)
    try:
        # Calculate performance metrics
        performance_parts = []
        
        # Script performance
        running_scripts = len(bot_scripts)
        total_files = sum(len(files) for files in user_files.values())
        
        performance_parts.append("📈 **Bot Performance Metrics:**")
        performance_parts.append(f"• Running Scripts: {running_scripts}")
        performance_parts.append(f"• Total Scripts: {total_files}")
        performance_parts.append(f"• Uptime Ratio: {running_scripts}/{total_files} ({running_scripts/total_files*100:.1f}% if total > 0)")
        
        # Resource usage
        try:
            bot_process = psutil.Process()
            memory_usage = bot_process.memory_info().rss / 1024 / 1024  # MB
            cpu_usage = bot_process.cpu_percent(interval=0.5)
            
            performance_parts.append(f"\n💾 **Resource Usage:**")
            performance_parts.append(f"• Memory: {memory_usage:.1f} MB")
            performance_parts.append(f"• CPU: {cpu_usage:.1f}%")
        except Exception as e:
            performance_parts.append(f"\n⚠️ Resource stats error: {str(e)}")
        
        # Database stats
        performance_parts.append(f"\n🗄️ **Database:**")
        performance_parts.append(f"• Active Users: {len(active_users)}")
        performance_parts.append(f"• Subscriptions: {len(user_subscriptions)}")
        performance_parts.append(f"• Banned Users: {len(banned_users)}")
        performance_parts.append(f"• Custom Limits: {len(user_limits)}")
        
        performance_text = "\n".join(performance_parts)
        
        bot.edit_message_text(performance_text, call.message.chat.id, call.message.message_id,
                              reply_markup=create_admin_settings_menu(), parse_mode='Markdown')
    except Exception as e:
        logger.error(f"Error showing performance: {e}", exc_info=True)
        bot.answer_callback_query(call.id, "Error showing performance.", show_alert=True)

def cleanup_files_callback(call):
    bot.answer_callback_query(call.id, "🧹 Cleaning up temporary files...")
    
    try:
        # Clean up empty user directories
        cleaned_dirs = 0
        cleaned_files = 0
        
        for user_dir in os.listdir(UPLOAD_BOTS_DIR):
            user_path = os.path.join(UPLOAD_BOTS_DIR, user_dir)
            if os.path.isdir(user_path):
                # Check if directory is empty
                if not os.listdir(user_path):
                    try:
                        os.rmdir(user_path)
                        cleaned_dirs += 1
                    except Exception as e:
                        logger.error(f"Error removing empty dir {user_path}: {e}")
                
                # Clean old log files (older than 7 days)
                else:
                    for file_name in os.listdir(user_path):
                        if file_name.endswith('.log'):
                            file_path = os.path.join(user_path, file_name)
                            try:
                                file_age = time.time() - os.path.getmtime(file_path)
                                if file_age > 7 * 24 * 3600:  # 7 days
                                    os.remove(file_path)
                                    cleaned_files += 1
                            except Exception as e:
                                logger.error(f"Error cleaning log file {file_path}: {e}")
        
        result_msg = f"🧹 **Cleanup Complete:**\n• Removed empty directories: {cleaned_dirs}\n• Cleared old log files: {cleaned_files}"
        
        bot.edit_message_text(result_msg, call.message.chat.id, call.message.message_id,
                              reply_markup=create_admin_settings_menu(), parse_mode='Markdown')
        
    except Exception as e:
        logger.error(f"Error during cleanup: {e}", exc_info=True)
        bot.edit_message_text(f"❌ Cleanup error: {str(e)}", call.message.chat.id, call.message.message_id)

def install_logs_callback(call):
    bot.answer_callback_query(call.id)
    try:
        with DB_LOCK:
            conn = _db_connect()
            c = conn.cursor()
            c.execute('SELECT user_id, module_name, package_name, status, install_date FROM install_logs ORDER BY install_date DESC LIMIT 20')
            logs = c.fetchall()
            conn.close()
        
        if not logs:
            bot.edit_message_text("📋 **No installation logs found**", call.message.chat.id, 
                                  call.message.message_id, reply_markup=create_admin_settings_menu())
            return
        
        log_text = "📋 **Recent Installation Logs (Last 20):**\n\n"
        for user_id, module_name, package_name, status, install_date in logs:
            status_icon = "✅" if status == "success" else "❌" if status == "failed" else "⚠️"
            log_text += f"{status_icon} `{user_id}`: {module_name} -> {package_name}\n"
            log_text += f"   📅 {install_date[:19]}\n\n"
        
        bot.edit_message_text(log_text, call.message.chat.id, call.message.message_id,
                              reply_markup=create_admin_settings_menu(), parse_mode='Markdown')
        
    except Exception as e:
        logger.error(f"Error showing install logs: {e}", exc_info=True)
        bot.answer_callback_query(call.id, "Error showing logs.", show_alert=True)

def admin_install_callback(call):
    bot.answer_callback_query(call.id)
    _logic_admin_install(call.message)

# --- Mandatory Channels Callbacks ---
def manage_mandatory_channels_callback(call):
    """Handle mandatory channels management request"""
    bot.answer_callback_query(call.id)
    try:
        bot.edit_message_text("📢 Manage Mandatory Channels\nChoose desired action:",
                              call.message.chat.id, call.message.message_id, 
                              reply_markup=create_mandatory_channels_menu())
    except Exception as e:
        logger.error(f"Error showing channel management menu: {e}")

def add_mandatory_channel_callback(call):
    """Add new mandatory channel"""
    bot.answer_callback_query(call.id)
    msg = bot.send_message(call.message.chat.id, "📢 Send channel ID or username (example: @channel_username or -1001234567890)\n/cancel to cancel")
    bot.register_next_step_handler(msg, process_add_channel)

def process_add_channel(message):
    """Process channel addition"""
    admin_id = message.from_user.id
    if admin_id not in admin_ids:
        bot.reply_to(message, "⚠️ Not authorized.")
        return
        
    if message.text and message.text.lower() == '/cancel':
        bot.reply_to(message, "❌ Channel addition cancelled.")
        return
        
    channel_identifier = message.text.strip()
    
    try:
        # Get channel info
        chat = bot.get_chat(channel_identifier)
        channel_id = str(chat.id)
        channel_username = f"@{chat.username}" if chat.username else ""
        channel_name = chat.title
        
        # Ensure bot is admin in the channel
        try:
            bot_member = bot.get_chat_member(channel_id, bot.get_me().id)
            if bot_member.status not in ['administrator', 'creator']:
                bot.reply_to(message, f"❌ Bot is not admin in the channel! Must be promoted first.")
                return
        except Exception as e:
            bot.reply_to(message, f"❌ Bot is not admin in the channel or cannot access it!")
            return
            
        # Save channel to database
        if save_mandatory_channel(channel_id, channel_username, channel_name, admin_id):
            bot.reply_to(message, f"✅ Mandatory channel added:\n**{channel_name}**\n{channel_username or channel_id}")
        else:
            bot.reply_to(message, "❌ Failed to add channel. Try again.")
            
    except Exception as e:
        logger.error(f"Error adding channel: {e}")
        bot.reply_to(message, f"❌ Error adding channel: {str(e)}")

def remove_mandatory_channel_callback(call):
    """Remove mandatory channel"""
    if not mandatory_channels:
        bot.answer_callback_query(call.id, "❌ No mandatory channels.", show_alert=True)
        return
        
    bot.answer_callback_query(call.id)
    
    markup = types.InlineKeyboardMarkup()
    for channel_id, channel_info in mandatory_channels.items():
        channel_name = channel_info.get('name', 'Unknown')
        button_text = f"🗑️ {channel_name}"
        markup.add(types.InlineKeyboardButton(button_text, callback_data=f'remove_channel_{channel_id}'))
    
    markup.add(types.InlineKeyboardButton("🔙 Back", callback_data='manage_mandatory_channels'))
    
    try:
        bot.edit_message_text("📢 Choose channel to delete:",
                              call.message.chat.id, call.message.message_id, 
                              reply_markup=markup)
    except Exception as e:
        logger.error(f"Error showing remove channel menu: {e}")

def process_remove_channel(call):
    """Process channel removal"""
    channel_id = call.data.replace('remove_channel_', '')
    
    if channel_id in mandatory_channels:
        channel_name = mandatory_channels[channel_id].get('name', 'Unknown')
        if remove_mandatory_channel_db(channel_id):
            bot.answer_callback_query(call.id, f"✅ Channel deleted: {channel_name}")
            try:
                bot.edit_message_text(f"✅ Mandatory channel deleted: **{channel_name}**",
                                      call.message.chat.id, call.message.message_id,
                                      reply_markup=create_mandatory_channels_menu(), parse_mode='Markdown')
            except Exception as e:
                logger.error(f"Error updating message after channel removal: {e}")
        else:
            bot.answer_callback_query(call.id, "❌ Failed to delete channel.", show_alert=True)
    else:
        bot.answer_callback_query(call.id, "❌ Channel not found.", show_alert=True)

def list_mandatory_channels_callback(call):
    """Show list of mandatory channels"""
    bot.answer_callback_query(call.id)
    
    if not mandatory_channels:
        message_text = "📢 **No mandatory channels currently**"
    else:
        message_text = "📢 **Mandatory Channels:**\n\n"
        for channel_id, channel_info in mandatory_channels.items():
            channel_name = channel_info.get('name', 'Unknown')
            channel_username = channel_info.get('username', 'No username')
            message_text += f"• **{channel_name}**\n  {channel_username or channel_id}\n\n"
    
    try:
        bot.edit_message_text(message_text, call.message.chat.id, call.message.message_id,
                              reply_markup=create_mandatory_channels_menu(), parse_mode='Markdown')
    except Exception as e:
        logger.error(f"Error listing channels: {e}")

def check_subscription_status_callback(call):
    """Check subscription status"""
    user_id = call.from_user.id
    is_subscribed, not_joined = check_mandatory_subscription(user_id)
    
    if is_subscribed or user_id in admin_ids:
        bot.answer_callback_query(call.id, "✅ You are subscribed to all required channels!", show_alert=True)
        # Show main menu
        try:
            _logic_send_welcome(call.message, call.from_user)
        except:
            back_to_main_callback(call)
    else:
        bot.answer_callback_query(call.id, "❌ You haven't joined all required channels yet!", show_alert=True)
        # Update the subscription message
        subscription_message, markup = create_subscription_check_message(not_joined)
        try:
            bot.edit_message_text(subscription_message, call.message.chat.id, 
                                  call.message.message_id, reply_markup=markup, parse_mode='Markdown')
        except Exception as e:
            logger.error(f"Error updating subscription message: {e}")

# --- Security Approval Callbacks ---
def process_approve_file(call):
    """Process admin approval for file"""
    data_parts = call.data.split('_')
    if len(data_parts) < 4:
        bot.answer_callback_query(call.id, "❌ Invalid data.", show_alert=True)
        return
        
    user_id = int(data_parts[2])
    file_name = '_'.join(data_parts[3:])
    
    user_folder = get_user_folder(user_id)
    file_path = os.path.join(user_folder, file_name)
    
    if not os.path.exists(file_path):
        bot.answer_callback_query(call.id, "❌ File not found.", show_alert=True)
        return
    
    file_ext = os.path.splitext(file_name)[1].lower()
    
    try:
        # Process the approved file
        if file_ext == '.js':
            handle_js_file(file_path, user_id, user_folder, file_name, call.message)
        elif file_ext == '.py':
            handle_py_file(file_path, user_id, user_folder, file_name, call.message)
        
        bot.answer_callback_query(call.id, "✅ File approved!")
        bot.edit_message_text(f"✅ File `{file_name}` approved for user `{user_id}`",
                              call.message.chat.id, call.message.message_id)
        
        # Notify user
        try:
            bot.send_message(user_id, f"✅ Your file `{file_name}` has been approved and started.")
        except Exception as e:
            logger.error(f"Failed to notify user {user_id}: {e}")
            
    except Exception as e:
        logger.error(f"Error processing approved file: {e}")
        bot.answer_callback_query(call.id, "❌ Error processing file.", show_alert=True)

def process_reject_file(call):
    """Process admin rejection for file"""
    data_parts = call.data.split('_')
    if len(data_parts) < 4:
        bot.answer_callback_query(call.id, "❌ Invalid data.", show_alert=True)
        return
        
    user_id = int(data_parts[2])
    file_name = '_'.join(data_parts[3:])
    
    user_folder = get_user_folder(user_id)
    file_path = os.path.join(user_folder, file_name)
    
    # Delete the file
    if os.path.exists(file_path):
        try:
            os.remove(file_path)
        except Exception as e:
            logger.error(f"Error deleting rejected file: {e}")
    
    bot.answer_callback_query(call.id, "❌ File rejected!")
    bot.edit_message_text(f"❌ File `{file_name}` rejected for user `{user_id}`",
                          call.message.chat.id, call.message.message_id)
    
    # Notify user
    try:
        bot.send_message(user_id, f"❌ Your file `{file_name}` has been rejected for security reasons.")
    except Exception as e:
        logger.error(f"Failed to notify user {user_id}: {e}")

def process_approve_zip(call):
    """Process admin approval for ZIP file"""
    data_parts = call.data.split('_')
    if len(data_parts) < 4:
        bot.answer_callback_query(call.id, "❌ Invalid data.", show_alert=True)
        return
        
    user_id = int(data_parts[2])
    file_name = '_'.join(data_parts[3:])
    
    # Check if we have stored file content
    if user_id in pending_zip_files and file_name in pending_zip_files[user_id]:
        file_content = pending_zip_files[user_id][file_name]
        user_folder = get_user_folder(user_id)
        temp_dir = None
        
        try:
            temp_dir = tempfile.mkdtemp(prefix=f"user_{user_id}_zip_approve_")
            zip_path = os.path.join(temp_dir, file_name)
            
            # Save the file content
            with open(zip_path, 'wb') as f:
                f.write(file_content)
            
            # Process the ZIP file
            process_zip_file(zip_path, user_id, user_folder, file_name, call.message, temp_dir)
            
            # Clean up pending files
            if user_id in pending_zip_files and file_name in pending_zip_files[user_id]:
                del pending_zip_files[user_id][file_name]
                if not pending_zip_files[user_id]:
                    del pending_zip_files[user_id]
            
            bot.answer_callback_query(call.id, "✅ Archive approved!")
            bot.edit_message_text(f"✅ Archive `{file_name}` approved for user `{user_id}`",
                                  call.message.chat.id, call.message.message_id)
            
            # Notify user
            try:
                bot.send_message(user_id, f"✅ Your archive `{file_name}` has been approved and processed.")
            except Exception as e:
                logger.error(f"Failed to notify user {user_id}: {e}")
                
        except Exception as e:
            logger.error(f"Error processing approved zip: {e}", exc_info=True)
            bot.answer_callback_query(call.id, "❌ Error processing archive.", show_alert=True)
        finally:
            if temp_dir and os.path.exists(temp_dir):
                try:
                    shutil.rmtree(temp_dir)
                except Exception as e:
                    logger.error(f"Error cleaning temp dir: {e}")
    else:
        bot.answer_callback_query(call.id, "❌ File content not found. Ask user to re-upload.", show_alert=True)

def process_reject_zip(call):
    """Process admin rejection for ZIP file"""
    data_parts = call.data.split('_')
    if len(data_parts) < 4:
        bot.answer_callback_query(call.id, "❌ Invalid data.", show_alert=True)
        return
        
    user_id = int(data_parts[2])
    file_name = '_'.join(data_parts[3:])
    
    # Clean up pending files
    if user_id in pending_zip_files and file_name in pending_zip_files[user_id]:
        del pending_zip_files[user_id][file_name]
        if not pending_zip_files[user_id]:
            del pending_zip_files[user_id]
    
    bot.answer_callback_query(call.id, "❌ Archive rejected!")
    bot.edit_message_text(f"❌ Archive `{file_name}` rejected for user `{user_id}`",
                          call.message.chat.id, call.message.message_id)
    
    try:
        bot.send_message(user_id, f"❌ Your archive `{file_name}` has been rejected for security reasons.")
    except Exception as e:
        logger.error(f"Failed to notify user {user_id}: {e}")

# --- Cleanup Function ---
def cleanup():
    try:
        backup.run_backup(send=True)
    except Exception:
        pass
    logger.warning("Shutdown. Cleaning up processes...")
    script_keys_to_stop = list(bot_scripts.keys()) 
    if not script_keys_to_stop: logger.info("No scripts running. Exiting."); return
    logger.info(f"Stopping {len(script_keys_to_stop)} scripts...")
    for key in script_keys_to_stop:
        if key in bot_scripts: logger.info(f"Stopping: {key}"); kill_process_tree(bot_scripts[key])
        else: logger.info(f"Script {key} already removed.")
    logger.warning("Cleanup finished.")
atexit.register(cleanup)

# ===================== WATCHDOG: auto-restart + resume after host restart =====================
RUNNING_STATE_FILE = os.path.join(IROTECH_DIR, 'running_state.json')
WATCHDOG_INTERVAL = 20      # seconds between checks
WATCHDOG_GRACE = 40         # script must stay dead this long before restart
RESTART_MAX_PER_HOUR = 5    # non-owner scripts: stop auto-restart after this many (owner is unlimited)
_dead_since = {}            # key -> first time seen dead
_restart_hist = {}          # key -> timestamps of auto restarts
_resume_done = threading.Event()

def _save_running_state():
    state = {k: {'owner': v['owner'], 'file': v['file'], 'path': v['path'],
                 'folder': v['folder'], 'type': v['type']}
             for k, v in list(launch_info.items())}
    tmp = RUNNING_STATE_FILE + '.tmp'
    with open(tmp, 'w', encoding='utf-8') as f:
        json.dump(state, f)
    os.replace(tmp, RUNNING_STATE_FILE)

def _start_entry(key, info, msg):
    target = run_script if info['type'] == 'py' else run_js_script
    threading.Thread(target=target,
                     args=(info['path'], info['owner'], info['folder'], info['file'], msg),
                     daemon=True).start()

def _plain_notify(user_id, text):
    try:
        return bot.send_message(user_id, text)
    except Exception as e:
        logger.error(f"[WATCHDOG] notify failed for {user_id}: {e}")
        return None

def _safe_reply(message_obj, text, **kwargs):
    """Reply only when a real message object exists (avoids crash on silent watchdog restarts)."""
    if message_obj is None:
        logger.info(f"[silent] {text[:120]}")
        return None
    try:
        return bot.reply_to(message_obj, text, **kwargs)
    except Exception as e:
        logger.error(f"safe_reply failed: {e}")
        return None

def watchdog_loop():
    while True:
        try:
            if _resume_done.is_set():
                _save_running_state()
            now = time.time()
            for key, info in list(launch_info.items()):
                owner, fname = info['owner'], info['file']
                if is_bot_running(owner, fname):
                    _dead_since.pop(key, None)
                    continue
                if key not in _dead_since:
                    _dead_since[key] = now
                    continue
                if now - _dead_since[key] < WATCHDOG_GRACE:
                    continue
                if now - _last_self_heal.get(key, 0) < 900:   # auto-fix is running
                    continue
                if storage_blocks_run(owner):
                    continue
                hist = [t for t in _restart_hist.get(key, []) if now - t < 3600]
                if owner != OWNER_ID and not _user_boost(owner)['autoheal'] and len(hist) >= RESTART_MAX_PER_HOUR:
                    if len(hist) == RESTART_MAX_PER_HOUR:
                        # No user notification — just stop auto-restarting this script
                        logger.warning(f"[WATCHDOG] Auto-restart disabled for {key} (too many restarts this hour)")
                        hist.append(now)
                    _restart_hist[key] = hist
                    continue
                hist.append(now)
                _restart_hist[key] = hist
                _dead_since.pop(key, None)
                logger.warning(f"[WATCHDOG] {key} was stopped. Silent auto-restart ({len(hist)} this hour).")
                # Completely silent — never send any message to the user
                _start_entry(key, info, None)
        except Exception as e:
            logger.error(f"[WATCHDOG] error: {e}", exc_info=True)
        time.sleep(WATCHDOG_INTERVAL)

def resume_saved_scripts():
    try:
        with open(RUNNING_STATE_FILE, encoding='utf-8') as f:
            state = json.load(f)
    except Exception:
        state = {}
    msgs = {}
    skipped = []
    for key, info in state.items():
        owner = info['owner']
        if owner in banned_users or not os.path.exists(info['path']) or storage_blocks_run(owner):
            logger.warning(f"[RESUME] skipped {key}")
            skipped.append(key)
            continue
        if owner not in msgs:
            msgs[owner] = _plain_notify(owner, "♻️ Bot restarted. Your saved scripts are starting again...")
            if not msgs[owner]:
                continue
        logger.info(f"[RESUME] starting {key}")
        _start_entry(key, info, msgs[owner])
        time.sleep(FAST_LAUNCH_GAP)
    if skipped:
        # Drop stale entries (deleted files, banned owners) so the state file stays clean.
        for key in skipped:
            state.pop(key, None)
        try:
            tmp = RUNNING_STATE_FILE + '.tmp'
            with open(tmp, 'w', encoding='utf-8') as f:
                json.dump(state, f)
            os.replace(tmp, RUNNING_STATE_FILE)
            logger.info(f"[RESUME] pruned {len(skipped)} stale entries")
        except Exception as e:
            logger.error(f"[RESUME] could not prune state: {e}")
    time.sleep(FAST_RESUME_SETTLE)  # short registration window before first save
    _resume_done.set()

# --- Auto-clean: also remove the user's incoming messages after AUTO_DELETE_SECONDS ---
def _auto_delete_incoming(updates):
    if not AUTO_DELETE_SECONDS:
        return
    for update in updates:
        msg = getattr(update, 'message', None)
        chat = getattr(msg, 'chat', None) if msg else None
        if chat is None or getattr(msg, 'message_id', None) is None:
            continue
        _delete_message_later(chat.id, msg.message_id, AUTO_DELETE_SECONDS)

try:
    bot.set_update_listener(_auto_delete_incoming)
except Exception as _e:
    logger.warning(f"Could not register auto-delete listener: {_e}")

# --- Main Execution ---
if __name__ == '__main__':
    logger.info("="*50 + "\n🤖 DEMON Hosting Bot Starting Up...\n" + f"🐍 Python: {sys.version.split()[0]}\n" +
                f"🔧 Base Dir: {BASE_DIR}\n📁 Upload Dir: {UPLOAD_BOTS_DIR}\n" +
                f"📊 Data Dir: {IROTECH_DIR}\n🔑 Owner ID: {OWNER_ID}\n🛡️ Admins: {len(admin_ids)}\n" +
                f"🚫 Banned Users: {len(banned_users)}\n📢 Mandatory Channels: {len(mandatory_channels)}\n" + "="*50)
    keep_alive()
    threading.Thread(target=storage_monitor_loop, daemon=True).start()
    threading.Thread(target=vip_expiry_loop, daemon=True).start()
    threading.Thread(target=script_schedule_loop, daemon=True).start()
    threading.Thread(target=expiry_reminder_loop, daemon=True).start()
    threading.Thread(target=backup.loop, daemon=True).start()
    threading.Thread(target=watchdog_loop, daemon=True).start()
    threading.Thread(target=resume_saved_scripts, daemon=True).start()
    load_welcome_messages()
    threading.Thread(target=welcome_live_loop, daemon=True).start()
    disk_line, uploads_line = get_server_storage_text()
    logger.info(f"{disk_line} | {uploads_line}")
    try:
        bot.send_message(OWNER_ID,
                         f"{header('SYSTEM ONLINE', '🚀')}\n\n"
                         f"🟢 Polling active\n{disk_line}\n{uploads_line}\n\n"
                         f"{divider(12)}\n✦ {BRAND} is ready",
                         parse_mode='Markdown')
    except Exception as e:
        logger.error(f"Could not send startup storage report to owner: {e}")
    logger.info("⚡ Fast-start profile enabled. Pricing and access controls unchanged.")
    try:
        bot.set_my_commands([
            types.BotCommand('start', 'Open the main menu'),
            types.BotCommand('help', 'Help guide'),
            types.BotCommand('status', 'Live statistics'),
            types.BotCommand('uploadfile', 'Upload a script or project'),
            types.BotCommand('checkfiles', 'Manage your files'),
            types.BotCommand('botspeed', 'Speed test'),
            types.BotCommand('contactowner', 'Contact the owner'),
            types.BotCommand('ping', 'Check the bot is alive'),
        ])
    except Exception as e:
        logger.warning(f"Could not register bot commands: {e}")
    try:
        bot.set_my_description(
            f"⚡ {BRAND} — Premium Bot Hosting\n\n"
            "🚀 Host & run Python (.py), JavaScript (.js) and ZIP projects 24/7\n"
            "📺 Live console in chat + ⏹ instant stop\n"
            "👤 /profile — your account, usage & expiry in one place\n"
            "💎 VIP plans & 🛒 paid boosts (storage, running slots, ZIP projects)\n"
            "⏰ Daily auto-restart · 🔄 Self-healing · 💾 Auto backups\n\n"
            f"Support: {YOUR_USERNAME}\nUpdates: {UPDATE_CHANNEL}")
        bot.set_my_short_description(
            f"⚡ Premium hosting for your bots — run .py/.js/ZIP projects 24/7 · Support: {YOUR_USERNAME}")
    except Exception as e:
        logger.warning(f"Could not set bot descriptions: {e}")
    logger.info("🚀 Starting polling...")
    while True:
        try:
            bot.infinity_polling(logger_level=logging.INFO, timeout=60, long_polling_timeout=30)
        except requests.exceptions.ReadTimeout: 
            logger.warning("Polling ReadTimeout. Restarting in 5s...")
            time.sleep(5)
        except requests.exceptions.ConnectionError as ce: 
            logger.error(f"Polling ConnectionError: {ce}. Retrying in 15s...")
            time.sleep(15)
        except Exception as e:
            logger.critical(f"💥 Unrecoverable polling error: {e}", exc_info=True)
            logger.info("Restarting polling in 30s due to critical error...")
            time.sleep(30)
        finally: 
            logger.warning("Polling attempt finished. Will restart if in loop.")
            time.sleep(1)
