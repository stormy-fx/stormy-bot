# -*- coding: utf-8 -*-
"""
Premium UI theme for the hosting bot.

Pure presentation helpers: rich Unicode cards, meters, badges and short
"animations" made by editing a message through a few frames.

Nothing here imports from hosting_bot (avoid circular imports). Messages are
plain Markdown-compatible text: *bold*, `code`, [link](url), since the bot's
send/edit wrappers convert Markdown to Telegram HTML and wrap it in a quote.
"""
import time

# ---------------------------------------------------------------- branding
BRAND = "STORMY FX HOSTING"
TAGLINE = "PREMIUM BOT HOSTING"

# Characters kept to a safe, widely supported set.
SPARK = "✦"
DIAMOND = "◆"
DOT = "•"

# ---------------------------------------------------------------- shapes
def header(title=BRAND, icon="⚡", spark=SPARK):
    """Full-width branded banner line."""
    return f"{spark} ─── {icon} *{title}* {icon} ─── {spark}"


def subheader(text, icon=DIAMOND):
    return f"{icon} *{text}* {icon}"


def divider(width=22, char="─"):
    return f"⋆ {char * width} ⋆"


def badge(text):
    """Framed status tag, e.g. 〔 👑 OWNER 〕."""
    return f"〔 {text} 〕"


def row(icon, label, value):
    return f"{icon} {label}: *{value}*"


def row_code(icon, label, value):
    return f"{icon} {label}: `{value}`"


def meter(value, total, width=10, filled="▰", empty="▱"):
    """Progress meter with a percentage, e.g. ▰▰▰▰▱▱▱▱▱▱ 40%."""
    try:
        if not total or total == float("inf"):
            return filled * width
        ratio = max(0.0, min(1.0, float(value) / float(total)))
    except (TypeError, ValueError, ZeroDivisionError):
        ratio = 0.0
    n = int(round(ratio * width))
    return f"{filled * n}{empty * (width - n)} {int(ratio * 100)}%"


def gradient_bar(ratio, width=14):
    """Blocky gradient bar: light at the left, solid at the filled edge."""
    blocks = "░▒▓█"
    try:
        ratio = max(0.0, min(1.0, float(ratio)))
    except (TypeError, ValueError):
        ratio = 0.0
    filled = int(round(ratio * width))
    out = []
    for i in range(width):
        if i < filled:
            out.append(blocks[min(3, 1 + int(3 * (i + 1) / max(filled, 1)))])
        else:
            out.append(blocks[0])
    return "".join(out)


def section(title, icon=DIAMOND):
    return f"\n{icon} *{title}*"


def bullet(text, icon=DOT):
    return f"  {icon} {text}"


def card(title, lines, icon="⚡", footer=None):
    parts = [header(title, icon), ""]
    parts.extend(lines)
    if footer:
        parts.extend(["", footer])
    return "\n".join(parts)


# ---------------------------------------------------------------- animation
SPIN = ("◜", "◝", "◞", "◟")

LOADING_BLOCKS = ("▱▱▱▱▱▱▱▱", "▰▱▱▱▱▱▱▱", "▰▰▱▱▱▱▱▱",
                 "▰▰▰▱▱▱▱▱", "▰▰▰▰▱▱▱▱", "▰▰▰▰▰▱▱▱",
                 "▰▰▰▰▰▰▱▱", "▰▰▰▰▰▰▰▱", "▰▰▰▰▰▰▰▰")


def spinner_frames(title, steps, icon="⚡"):
    """Build animation frames: a spinner, a filling bar and the current step."""
    frames = []
    total = max(len(steps), 1)
    for i, step in enumerate(steps):
        spin = SPIN[i % len(SPIN)]
        bar = LOADING_BLOCKS[min(len(LOADING_BLOCKS) - 1,
                                int((i + 1) / total * (len(LOADING_BLOCKS) - 1)))]
        frames.append(f"{spin} {icon} {title} {icon}\n{bar}\n▸ {step}")
    return frames


def animate_edit(bot, chat_id, message_id, final_text, frames,
                 interval=0.8, parse_mode=None, max_seconds=8):
    """Play a short frame animation on an existing message, then show the final text.

    Runs synchronously in the calling thread. Telegram rate-limits edits per chat
    (~1/second), so frames are spaced by `interval` and the loop gives up early on
    a 429 instead of retrying blindly.
    """
    started = time.time()
    for frame in frames:
        if time.time() - started > max_seconds:
            break
        try:
            bot.edit_message_text(frame, chat_id, message_id, parse_mode=parse_mode)
        except Exception as exc:
            low = str(exc).lower()
            if "too many requests" in low or "retry after" in low:
                break
            # "message is not modified" or a transient API hiccup: keep going
        time.sleep(interval)
    try:
        bot.edit_message_text(final_text, chat_id, message_id, parse_mode=parse_mode)
    except Exception:
        pass
