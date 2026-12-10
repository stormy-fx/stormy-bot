# -*- coding: utf-8 -*-
"""
Premium animated emoji for the hosting bot.

Every normal emoji listed in PREMIUM_MAP is replaced with its premium version
in all bot messages and captions (via <tg-emoji emoji-id="...">fallback</tg-emoji>).
Inline buttons get the same emoji as an `icon_custom_emoji_id` (see
leading_button_icon() and the button patch in hosting_bot.py).

Two tiers:
  ANIMATED_MAP - verified ANIMATED emoji (video/webm + Lottie .tgs) from
                 Telegram's official animated pack "RestrictedEmoji"
                 (https://t.me/addemoji/RestrictedEmoji, 997 animated emojis).
                 Telegram's client animates these in messages; playback depends
                 on the client (tap/hover on some clients).
  ICON_MAP     - premium icon emoji for the few glyphs that have NO official
                 animated version (gear, shield, lock-open, ...). IDs are from
                 the scanned packs TgAndroidIcons / NewsEmoji. These render as
                 crisp premium icons, but do not animate.

Aliases: a few glyphs (📢, 🔒, 📜, ...) have no animated original, so they map
to the closest animated emoji. The unicode fallback inside the tag stays the
original glyph, so non-supporting clients still show the right symbol.

To change an emoji: edit the ID below, or copy a new one from a pack page
(e.g. https://t.me/addemoji/RestrictedEmoji) via @BotFather sticker tools /
any emoji-ID lookup site. Keep the VS16 variants (⚡ / ⚡️) in sync.
"""
import re

# --- Animated premium emoji (RestrictedEmoji pack - verified IDs) ---
ANIMATED_MAP = {
    # status & UI used all over the bot
    "✅": "5427009714745517609",
    "❌": "5465665476971471368",
    "✖️": "5226660202035554522",
    "✖": "5226660202035554522",
    "✔": "5188216731453103384",
    "➕": "5226945370684140473",
    "➖": "5229113891081956317",
    "⏳": "5451732530048802485",
    "⌛": "5451646226975955576",
    "⏰": "5413704112220949842",
    "🔄": "5264727218734524899",
    "👇": "5470177992950946662",
    "👀": "5424885441100782420",
    "💬": "5465300082628763143",
    "🔔": "5242628160297641831",
    "❗": "5467928559664242360",
    "❓": "5467666648263564704",
    # identity & ranks
    "👑": "5467406098367521267",
    "💎": "5471952986970267163",
    "⭐️": "5435957248314579621",
    "⭐": "5435957248314579621",
    "🏆": "5409008750893734809",
    "🎯": "5350460637182993292",
    "👤": "5373012449597335010",
    "👥": "5372926953978341366",
    "👋": "5472055112702629499",
    "🤖": "5372981976804366741",
    "🐍": "5409076727341130651",
    "🆓": "5364112491381006601",
    "🆙": "5364105043907716258",
    "🔝": "5422354988103901774",
    "🆕": "5361979468887893611",
    "🆗": "5363850326577259091",
    # hosting / files / server
    "⚡": "5431449001532594346",
    "⚡️": "5431449001532594346",
    "📊": "5431577498364158238",
    "📈": "5373001317042101552",
    "📉": "5361748661640372834",
    "📂": "5431721976769027887",
    "📁": "5433653135799228968",
    "🗂️": "5431736674147114227",
    "🗂": "5431736674147114227",
    "📚": "5373098009640836781",
    "📖": "5226512880362332956",
    "📆": "5431897022456145283",
    "📤": "5433614747381538714",
    "📞": "5467539229468793355",
    "☎️": "5465169893580086142",
    "📱": "5407025283456835913",
    "💻": "5431376038628171216",
    "📺": "5373330964372004748",
    "🔍": "5188217332748527444",
    "🔎": "5188311512791393083",
    "🔗": "5375129357373165375",
    "🔑": "5330115548900501467",
    "🧰": "5449428597922079323",
    "✍️": "5470060791883374114",
    # money & celebration
    "💰": "5375296873982604963",
    "💸": "5472030678633684592",
    "🎁": "5199749070830197566",
    "🎉": "5436040291507247633",
    "💥": "5469785308386041323",
    "💯": "5188208446461188962",
    # flair
    "🔥": "5420315771991497307",
    "✨": "5472164874886846699",
    "🌟": "5458799228719472718",
    "💫": "5469741319330996757",
    "❤️": "5449505950283078474",
    "❤": "5449505950283078474",
    "💖": "5465540480538254161",
    "💡": "5472146462362048818",
    "🚀": "5445284980978621387",
    "🛸": "5319139188744936824",
    "🌩️": "5282731554135615450",
    "🎨": "5431456208487716895",
    # --- animated aliases (closest animated glyph; fallback stays ours) ---
    "📢": "5469903029144657419",   # 📣 megaphone
    "🔒": "5472308992514464048",   # 🔐 lock with key
    "📜": "5226512880362332956",   # 📖 book (logs)
    "📋": "5334882760735598374",   # 📝 note
    "🆔": "5422683699130933153",   # 🪪 id badge
    "🧩": "5449428597922079323",   # 🧰 toolbox (modules)
    "📟": "5431376038628171216",   # 💻 computer (console)
    "♻️": "5264727218734524899",   # 🔄 recycle/restart
    "♻": "5264727218734524899",
}

# --- Premium icons without an official animated version (do not animate) ---
ICON_MAP = {
    "⚙️": "5877260593903177342",
    "⚙": "5877260593903177342",
    "🛡️": "5926783847453692661",
    "🛡": "5926783847453692661",
    "🛠️": "5988023995125993550",
    "🛠": "5988023995125993550",
    "🔧": "5258023599419171861",
    "🔓": "6034962180875490251",
    "📦": "5924720918826848520",
    "📄": "5839323457015256759",
    "💳": "5967548335542767952",
    "💾": "5884448719889240368",
    "💽": "5884448719889240368",   # alias: floppy disk
    "🗄️": "5884448719889240368",   # alias: floppy disk (cabinet)
    "📅": "5967412305338568701",
    "🌐": "5447410659077661506",
    "🕒": "5778605968208170641",
    "⚠️": "5447644880824181073",
    "⚠": "5447644880824181073",
    "🗑️": "5879896690210639947",
    "🗑": "5879896690210639947",
    "🚫": "5872829476143894491",
    "⛔️": "5260293700088511294",
    "⛔": "5260293700088511294",
    "🚨": "5395695537687123235",
    "🚪": "5877341274863832725",
    "🖥️": "5282843764451195532",
    "🖥": "5282843764451195532",
    "♾️": "5908972566537572230",
    "♾": "5908972566537572230",
    "🟢": "5416081784641168838",
    "🔴": "5411225014148014586",
    "🔙": "5877536313623711363",   # back-arrow icon
}

# Everything premiumize_html / buttons use.
PREMIUM_MAP = {**ICON_MAP, **ANIMATED_MAP}

_VS16 = "\ufe0f"
_KEYS_BY_LEN = sorted(PREMIUM_MAP, key=len, reverse=True)
_EMOJI_RE = re.compile('|'.join(re.escape(e) for e in _KEYS_BY_LEN))
# Don't touch emoji already inside code, pre or tg-emoji tags
_SKIP_RE = re.compile(r'(<pre>.*?</pre>|<code>.*?</code>|<tg-emoji[^>]*>.*?</tg-emoji>)', re.S)


def _canon(emoji):
    """Try the emoji as-is, then without/with the VS16 variation selector."""
    if emoji in PREMIUM_MAP:
        return emoji
    stripped = emoji.rstrip(_VS16)
    if stripped in PREMIUM_MAP:
        return stripped
    with_vs16 = emoji + _VS16
    return with_vs16 if with_vs16 in PREMIUM_MAP else None


def icon_id(emoji):
    """Premium custom-emoji ID for a unicode emoji, or None."""
    if not emoji:
        return None
    key = _canon(emoji)
    return PREMIUM_MAP.get(key) if key else None


def is_animated(emoji):
    """True if this emoji renders from the animated pack."""
    key = _canon(emoji) if emoji else None
    return key in ANIMATED_MAP if key else False


def tag(emoji):
    """<tg-emoji> tag for one emoji (unchanged text if unmapped)."""
    cid = icon_id(emoji)
    if not cid:
        return emoji
    return f'<tg-emoji emoji-id="{cid}">{emoji}</tg-emoji>'


def leading_button_icon(text):
    """
    If button text starts with a mapped emoji followed by a space, return
    (icon_custom_emoji_id, text_without_that_emoji). Else None.
    Used to give inline buttons a premium icon instead of a unicode emoji.
    """
    if not text:
        return None
    for key in _KEYS_BY_LEN:
        if text.startswith(key):
            rest = text[len(key):]
            if rest.startswith(' '):
                return PREMIUM_MAP[key], rest[1:]
            if rest == '':
                return PREMIUM_MAP[key], rest
    return None


def premiumize_html(html_text):
    """Takes already HTML-safe text and swaps mapped emoji for premium ones."""
    parts = _SKIP_RE.split(html_text)
    out = []
    for i, part in enumerate(parts):
        if i % 2 == 1:  # captured skip segment, keep as-is
            out.append(part)
        else:
            out.append(_EMOJI_RE.sub(
                lambda m: f'<tg-emoji emoji-id="{PREMIUM_MAP[m.group(0)]}">{m.group(0)}</tg-emoji>',
                part))
    return ''.join(out)
