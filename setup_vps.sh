#!/usr/bin/env bash
# STORMY FX Hosting Bot - Oracle Cloud (Ubuntu ARM/x86) one-time setup.
# Run AS the ubuntu user from inside ~/stormy-bot AFTER copying the bot files
# (hosting_bot.py, backup_manager.py, premium_emoji.py, ui_theme.py,
#  requirements.txt, .env, stormy-bot.service) into this folder:
#     bash oracle_setup.sh
set -e

echo "== Installing system packages =="
sudo apt-get update
sudo apt-get install -y python3 python3-venv python3-pip nodejs npm git curl ufw

echo "== Creating venv and installing requirements =="
python3 -m venv venv
./venv/bin/python -m pip install --upgrade pip
./venv/bin/pip install -r requirements.txt

echo "== Optional 4G swap safety net (skipped if swap exists) =="
if ! swapon --show | grep -q .; then
  sudo fallocate -l 4G /swapfile || sudo dd if=/dev/zero of=/swapfile bs=1M count=4096 status=none
  sudo chmod 600 /swapfile
  sudo mkswap /swapfile && sudo swapon /swapfile
  echo '/swapfile none swap sw 0 0' | sudo tee -a /etc/fstab >/dev/null
  echo "Swap enabled."
else
  echo "Swap already present, skipped."
fi

echo "== Installing systemd service =="
sed -i "s|/home/ubuntu/stormy-bot|$(pwd)|g" stormy-bot.service
sudo cp stormy-bot.service /etc/systemd/system/stormy-bot.service
sudo systemctl daemon-reload
sudo systemctl enable stormy-bot

echo "== Done. Start it with:  sudo systemctl start stormy-bot"
echo "Logs: journalctl -u stormy-bot -f    |    Bot log file: inf/bot.log"
