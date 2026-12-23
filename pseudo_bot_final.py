# language: Python 3.10+, file: pseudo_bot_final.py
# pip install discord.py aiohttp

import discord
from discord.ext import commands
import aiohttp
import asyncio
import random
import itertools
import re
import unicodedata
import os
import urllib.request
import time
_BOOT_TIME = time.time()
import csv
import math
import string
import secrets
import traceback
from datetime import datetime, timezone
from collections import defaultdict
import io
import json

# ── Charsets de base (déplacés ici : utilisés dès la ligne ~1524) ──────────────
_CHARS_ALPHA  = list("abcdefghijklmnopqrstuvwxyz")
_CHARS_DIGIT  = list("0123456789")
_CHARS_ALNUM  = _CHARS_ALPHA + _CHARS_DIGIT  # 36 chars → 36^4 = 1 679 616


# ── AUTO-SETUP ────────────────────────────────────────────────────────────────
_WORDLISTS = {
    "words_en.txt":     "https://raw.githubusercontent.com/dwyl/english-words/master/words_alpha.txt",
    "words_fr.json":    "https://raw.githubusercontent.com/words/an-array-of-french-words/master/index.json",
    "words_cities.csv": "https://raw.githubusercontent.com/datasets/world-cities/master/data/world-cities.csv",
}
for _fname, _url in _WORDLISTS.items():
    if not os.path.exists(_fname):
        print(f"[*] Téléchargement {_fname}...")
        try:
            urllib.request.urlretrieve(_url, _fname)
            print(f"[OK] {_fname}")
        except Exception as _e:
            print(f"[WARN] {_fname} : {_e}")

# ── CONFIG ────────────────────────────────────────────────────────────────────
BOT_TOKEN   = os.environ.get("BOT_TOKEN",  "").strip()
USER_TOKEN  = os.environ.get("USER_TOKEN", "").strip().strip('"\'').strip()
CHECK_DELAY = 0.3
MAX_RESULTS = 15
PARALLEL    = 5
PREFIX      = "+"
START_TIME  = time.time()
OWNER_ID    = int(os.environ.get("OWNER_ID", "0") or 0)

# ── MULTI-TOKEN ROTATION ─────────────────────────────────────────────────────
# Supporte plusieurs user tokens séparés par des virgules dans USER_TOKEN.
# Rotation round-robin + marquage individuel des tokens rate-limited.
# Identique au système implémenté sur le site SearchTag.
_USER_TOKENS: list[str] = [t.strip() for t in USER_TOKEN.split(",") if t.strip()] if USER_TOKEN else []
_TOKEN_INDEX: int = 0
_TOKEN_COOLDOWNS: dict[str, float] = {}  # token → timestamp de fin de cooldown


def _pick_user_token() -> str | None:
    """Round-robin sur les tokens disponibles (non rate-limited)."""
    global _TOKEN_INDEX
    if not _USER_TOKENS:
        return None
    now = time.time()
    for _ in range(len(_USER_TOKENS)):
        t = _USER_TOKENS[_TOKEN_INDEX % len(_USER_TOKENS)]
        _TOKEN_INDEX += 1
        cd = _TOKEN_COOLDOWNS.get(t, 0)
        if cd <= now:
            return t
    # tous bloqués → renvoie celui dont le cooldown finit le plus tôt
    return min(_USER_TOKENS, key=lambda tk: _TOKEN_COOLDOWNS.get(tk, 0))


def _mark_token_limited(token: str, seconds: float = 10):
    """Marque un token comme rate-limited pour `seconds` secondes."""
    _TOKEN_COOLDOWNS[token] = time.time() + seconds


def get_user_headers(token: str | None = None):
    t = token or _pick_user_token() or USER_TOKEN
    return {
        "Authorization": t,
        "Content-Type":  "application/json",
        "User-Agent":    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36",
    }


# ── ÉTAT GLOBAL ───────────────────────────────────────────────────────────────
STATS        = {"scans": 0, "found": 0, "checked": 0, "commands": 0}
WATCHLIST    = {}
FAVORITES    = defaultdict(list)
HISTORY      = defaultdict(list)
LEADERBOARD  = defaultdict(int)
FAV_NOTES    = defaultdict(dict)
FAV_TAGS     = defaultdict(dict)
WATCH_PAUSED = set()
CONFIG       = {"max_results": MAX_RESULTS, "check_delay": CHECK_DELAY, "parallel": PARALLEL, "dict_only": True}
TOTAL_CMDS   = 0
RATE         = {"until": 0.0}   # fin du blocage 429 sur la route pseudo
CHECKED_CACHE: set = set()      # pseudos déjà vérifiés — jamais re-envoyés à l'API

# ── COULEURS ──────────────────────────────────────────────────────────────────
C = {
    "dark":0x2B2D31,"fr":0x0055A4,"en":0xED4245,"mix":0x9B59B6,
    "city":0x27AE60,"og":0xF1C40F,"aesthetic":0xE91E8C,
    "short":0x1ABC9C,"check":0x57F287,"error":0xFF4444,
    "warn":0xFEE75C,"info":0x5865F2,"watch":0xFF9500,
    "stats":0x2ECC71,"myth":0xA084E8,"astro":0x1A1A2E,
    "nature":0x228B22,"animal":0xD2691E,"food":0xFF6B35,
    "sport":0xFF4500,"science":0x00CED1,"music":0xFF1493,
    "game":0x7B2D8B,"lucky":0xFFAA00,"dark2":0x1A1A2E,
    "neon":0x39FF14,"retro":0xFF6EC7,"pirate":0x8B4513,
    "cyber":0x00FFFF,"magic":0xBF40BF,"war":0x8B0000,
    "ocean":0x006994,"space":0x0D0221,"fire":0xFF4500,
    "ice":0xADD8E6,"forest":0x228B22,"desert":0xC2B280,
    "storm":0x607D8B,"viking":0x795548,"samurai":0xF44336,
    "ninja":0x212121,"aztec":0xFF5722,"celtic":0x4CAF50,
    "egyptian":0xFFC107,"roman":0x9E9E9E,"spartan":0xF44336,
    "gem":0xE91E63,"metal":0x78909C,"color":0xFF9800,
    "admin":0xFF0000,"profile":0x9C27B0,
    "success":0x00D166,"premium":0xF47FFF,"rare":0xFFD700,
    "scanning":0x5865F2,"cooldown":0xFFA500,
}

# ══════════════════════════════════════════════════════════════════════════════
#  🎨 UI ENHANCEMENT SYSTEM — visual upgrades for all embeds
# ══════════════════════════════════════════════════════════════════════════════

# ── Progress bar generator ────────────────────────────────────────────────────
def progress_bar(current, total, length=10, filled="█", empty="░"):
    """Generates a text-based progress bar: █████░░░░░ 50%"""
    if total <= 0:
        return f"{'░' * length} 0%"
    pct = min(current / total, 1.0)
    filled_len = int(length * pct)
    bar = filled * filled_len + empty * (length - filled_len)
    return f"{bar} {int(pct * 100)}%"

def gradient_bar(current, total, length=12):
    """Gradient progress bar using colored block chars."""
    if total <= 0:
        return "▱" * length
    pct = min(current / total, 1.0)
    filled_len = int(length * pct)
    return "▰" * filled_len + "▱" * (length - filled_len)

# ── Sparkline generator ──────────────────────────────────────────────────────
def sparkline(values, length=8):
    """Mini chart using Unicode block elements: ▁▂▃▄▅▆▇█"""
    if not values:
        return "▁" * length
    chars = "▁▂▃▄▅▆▇█"
    mn, mx = min(values), max(values)
    rng = mx - mn if mx != mn else 1
    return "".join(chars[min(int((v - mn) / rng * 7), 7)] for v in values[-length:])

# ── Visual separators ────────────────────────────────────────────────────────
SEPARATOR = "─" * 28
SEPARATOR_DOTS = "⋯" * 14
SEPARATOR_FANCY = "✦ ─────────────── ✦"
DIVIDER_LINE = "▬▬▬▬▬▬▬▬▬▬▬▬▬▬▬▬"

# ── Status indicators ────────────────────────────────────────────────────────
def status_dot(state):
    """Returns colored status dot: online/warning/error/offline."""
    return {"online": "🟢", "warning": "🟡", "error": "🔴", "offline": "⚫",
            "scanning": "🔵", "cooldown": "🟠"}.get(state, "⚪")

def trend_arrow(current, previous):
    """Returns trend indicator: ↗ ↘ →"""
    if current > previous: return "📈"
    if current < previous: return "📉"
    return "➡️"

# ── Number formatting ────────────────────────────────────────────────────────
def fmt_number(n):
    """Format large numbers: 1.2K, 3.4M etc."""
    if n >= 1_000_000: return f"{n / 1_000_000:.1f}M"
    if n >= 1_000: return f"{n / 1_000:.1f}K"
    return str(n)

def fmt_duration(seconds):
    """Format duration nicely: 2h 34m 12s"""
    h, r = divmod(int(seconds), 3600)
    m, s = divmod(r, 60)
    if h > 0: return f"{h}h {m:02d}m {s:02d}s"
    if m > 0: return f"{m}m {s:02d}s"
    return f"{s}s"

# ── Rarity badge ─────────────────────────────────────────────────────────────
def rarity_badge(length):
    """Returns rarity badge based on username length."""
    badges = {
        2: "💎 MYTHIQUE", 3: "🔴 Extrêmement rare", 4: "🟠 Très rare",
        5: "🟡 Rare", 6: "🟢 Peu commun", 7: "🔵 Commun",
    }
    return badges.get(length, "⚪ Standard")

def og_score_visual(score):
    """Returns visual OG score with stars."""
    if score >= 90: return f"⭐⭐⭐⭐⭐ `{score}/100`"
    if score >= 70: return f"⭐⭐⭐⭐ `{score}/100`"
    if score >= 50: return f"⭐⭐⭐ `{score}/100`"
    if score >= 30: return f"⭐⭐ `{score}/100`"
    return f"⭐ `{score}/100`"

# ── Animated-feel text effects ───────────────────────────────────────────────
def typing_dots(label="Chargement"):
    return f"```\n{label}  ● ● ●\n```"

def scan_header(label, icon="🔍"):
    """Fancy scan header block."""
    return (f"```ansi\n"
            f"\u001b[1;35m{'═' * 32}\n"
            f"  {icon}  {label.upper()}\n"
            f"{'═' * 32}\u001b[0m\n```")

def result_box(text, style="diff"):
    """Wraps text in a styled code block."""
    return f"```{style}\n{text}\n```"

# ── Enhanced embed builder ───────────────────────────────────────────────────
def styled_embed(title="", desc="", color=C["dark"], footer="meanings",
                 timestamp=True, author_icon=None, thumbnail=None):
    """Enhanced embed with timestamp and optional icons."""
    e = discord.Embed(title=title, description=desc, color=color)
    if timestamp:
        e.timestamp = datetime.now(timezone.utc)
    e.set_footer(text=f"✦ {footer}", icon_url="https://cdn.discordapp.com/embed/avatars/0.png")
    if thumbnail:
        e.set_thumbnail(url=thumbnail)
    return e

# ── Table formatter for embeds ───────────────────────────────────────────────
def embed_table(headers, rows, align="left"):
    """Creates a monospace table for embeds."""
    if not rows:
        return "```\nAucune donnée\n```"
    widths = [len(h) for h in headers]
    for row in rows:
        for i, cell in enumerate(row):
            if i < len(widths):
                widths[i] = max(widths[i], len(str(cell)))
    hdr = " │ ".join(h.ljust(w) for h, w in zip(headers, widths))
    sep = "─┼─".join("─" * w for w in widths)
    body = "\n".join(" │ ".join(str(c).ljust(w) for c, w in zip(row, widths)) for row in rows[:15])
    return f"```\n{hdr}\n{sep}\n{body}\n```"

# ── Rank medal ───────────────────────────────────────────────────────────────
def rank_medal(rank):
    """Returns medal emoji for rank."""
    return {1: "🥇", 2: "🥈", 3: "🥉"}.get(rank, f"`#{rank}`")

# ── Availability display ────────────────────────────────────────────────────
def avail_display(pseudo, available, is_vanity=False):
    """Rich display for a username check result."""
    pfx = "discord.gg/" if is_vanity else ""
    if available:
        return f"✅ `{pfx}{pseudo}` — **DISPONIBLE** {rarity_badge(len(pseudo))}"
    return f"❌ `{pfx}{pseudo}` — Pris"


# ── THÈMES ────────────────────────────────────────────────────────────────────
THEMES = {
    "mythologie": [
        "zeus","hera","poseidon","demeter","athena","apollo","artemis","ares","aphrodite",
        "hephaestus","hermes","dionysus","hades","persephone","nike","nemesis","tyche","eros",
        "psyche","iris","hecate","selene","helios","nyx","erebus","chronos","chaos","gaia",
        "uranus","titan","atlas","prometheus","epimetheus","pandora","orpheus","eurydice",
        "narcissus","echo","medusa","perseus","theseus","achilles","odysseus","agamemnon",
        "odin","thor","loki","freya","frigg","baldur","tyr","heimdall","skadi","njord","mimir",
        "fenrir","sleipnir","anubis","osiris","isis","horus","ra","thoth","set","nephthys",
        "bastet","sekhmet","ptah","sobek","amun","brahma","vishnu","shiva","lakshmi","durga",
        "kali","ganesh","hanuman","indra","agni","vayu","varuna","surya","chandra","yama",
    ],
    "astro": [
        "andromeda","orion","pegasus","cassiopeia","perseus","cygnus","lyra","aquila",
        "scorpius","sagittarius","capricorn","aquarius","pisces","aries","taurus","gemini",
        "cancer","leo","virgo","libra","draco","hercules","bootes","ophiuchus","centaurus",
        "sirius","vega","arcturus","rigel","betelgeuse","aldebaran","spica","antares","pollux",
        "deneb","regulus","altair","procyon","achernar","hadar","mimosa","neutron","pulsar",
        "quasar","nebula","galaxy","cosmos","stellar","solar","lunar","orbital","eclipse",
        "solstice","equinox","zenith","nadir","apogee","perigee","aurora","mercury","venus",
        "mars","jupiter","saturn","uranus","neptune","pluto","ceres","eris","sedna","chiron",
    ],
    "nature": [
        "storm","thunder","lightning","blizzard","typhoon","tornado","hurricane","monsoon",
        "drought","wildfire","avalanche","earthquake","volcano","tsunami","glacier","iceberg",
        "tundra","taiga","steppe","savanna","prairie","wetland","mangrove","estuary","delta",
        "canyon","gorge","ravine","cliff","plateau","mesa","dune","oasis","spring","geyser",
        "waterfall","rapid","whirlpool","eddy","current","tide","wave","surge","coral","reef",
        "kelp","algae","lichen","moss","fern","sequoia","redwood","cypress","juniper","spruce",
        "thistle","nettle","reed","clover","heather","gorse","primrose","bluebell","snowdrop",
    ],
    "animal": [
        "wolf","fox","raven","owl","eagle","hawk","falcon","condor","pelican","albatross",
        "flamingo","penguin","puffin","osprey","kestrel","lion","tiger","panther","jaguar",
        "leopard","cheetah","lynx","puma","ocelot","serval","caracal","bear","grizzly","polar",
        "arctic","timber","iberian","maned","coyote","jackal","dhole","dingo","raccoon","otter",
        "badger","wolverine","marten","fisher","mink","ermine","ferret","mongoose","meerkat",
        "whale","dolphin","porpoise","orca","narwhal","beluga","dugong","manatee","shark","ray",
        "swordfish","marlin","barracuda","tuna","salmon","cobra","mamba","viper","python","boa",
        "gecko","iguana","monitor","komodo","chameleon","anole","skink",
    ],
    "food": [
        "matcha","saffron","cardamom","cinnamon","turmeric","paprika","cumin","coriander",
        "fennel","anise","clove","nutmeg","vanilla","cocoa","coffee","espresso","cappuccino",
        "latte","mocha","chai","mochi","tempura","ramen","udon","soba","pho","bibimbap",
        "kimchi","bulgogi","sushi","sashimi","nigiri","maki","temaki","onigiri","gyoza",
        "paella","risotto","gnocchi","fettuccine","linguine","tiramisu","cannoli","gelato",
        "macaron","croissant","brioche","churros","empanada","ceviche","guacamole","salsa",
        "tandoori","biryani","korma","masala","dal","paneer","samosa","falafel","hummus",
        "tabbouleh","shawarma","kebab","dolma","tzatziki",
    ],
    "sport": [
        "sprint","marathon","triathlon","decathlon","biathlon","pentathlon","slalom","downhill",
        "halfpipe","velodrome","peloton","breakaway","drafting","climbing","judo","karate",
        "taekwondo","aikido","wrestling","boxing","surfing","kitesurfing","windsurfing",
        "bouldering","toprope","archery","fencing","shooting","equestrian","dressage","rowing",
        "kayaking","canoeing","rafting","sailing","yachting","polo","lacrosse","cricket",
        "rugby","handball","volleyball","basketball","football","soccer","hockey","baseball",
        "tennis","badminton","squash","racquetball","pingpong","padel","pickleball","frisbee",
    ],
    "science": [
        "neutron","proton","electron","photon","quark","lepton","hadron","boson","fermion",
        "gluon","graviton","axion","neutrino","muon","tauon","entropy","enthalpy","catalyst",
        "substrate","enzyme","polymer","monomer","isomer","enantiomer","osmosis","diffusion",
        "convection","conduction","radiation","induction","quantum","relativity","uncertainty",
        "superposition","entanglement","decoherence","plasma","condensate","superconductor",
        "semiconductor","genome","proteome","metabolome","transcriptome","epigenome",
        "mitosis","meiosis","apoptosis","autophagy","neuron","synapse","axon","dendrite",
        "myelin","cortex","hippocampus","amygdala","algorithm","recursion","polymorphism",
    ],
    "music": [
        "allegro","andante","adagio","presto","vivace","moderato","larghetto","lento",
        "fortissimo","pianissimo","mezzo","forte","piano","crescendo","diminuendo","staccato",
        "legato","tenuto","marcato","fermata","tremolo","vibrato","glissando","arpeggio",
        "chord","cadence","interval","octave","semitone","tritone","sonata","concerto",
        "symphony","overture","prelude","fugue","cantata","nocturne","etude","ballade",
        "rhapsody","intermezzo","caprice","riff","groove","lick","hook","bridge","chorus",
        "blues","jazz","reggae","ska","funk","soul","gospel","swing","bebop","ambient",
        "techno","house","trance","dubstep","hardcore","grunge","metal","punk","indie",
    ],
    "game": [
        "respawn","nexus","rune","glyph","cipher","arcane","invoke","summon","conjure",
        "phantom","wraith","specter","revenant","shade","banshee","lich","necromancer",
        "paladin","crusader","templar","inquisitor","arbiter","sentinel","guardian","warden",
        "assassin","rogue","shadow","stalker","lurker","predator","hunter","tracker",
        "berserker","barbarian","marauder","ravager","destroyer","obliterator","annihilator",
        "mage","wizard","sorcerer","warlock","witch","shaman","druid","elementalist",
        "archer","ranger","sniper","marksman","sharpshooter","gunslinger","rifleman",
        "healer","cleric","priest","oracle","prophet","seer","mystic","sage","scholar",
        "tank","bruiser","vanguard","bulwark","bastion","fortress","citadel","rampart",
    ],
    "pirate": [
        "buccaneer","corsair","privateer","marauder","plunderer","pillager","raider",
        "swashbuckler","cutthroat","scoundrel","rogue","brigand","outlaw","bandit",
        "anchor","compass","sextant","astrolabe","galleon","frigate","brigantine","schooner",
        "sloop","ketch","mainsail","foresail","jibsail","topsail","spanker","mizzen",
        "starboard","larboard","windward","leeward","stern","bow","keel","hull",
        "doubloon","treasure","booty","plunder","loot","spoils","prize","bounty",
        "kraken","leviathan","siren","mermaid","selkie","kelpie","charybdis","scylla",
        "jollyroger","cutlass","flintlock","cannon",
    ],
    "cyber": [
        "overflow","exploit","payload","shellcode","rootkit","malware","ransomware","spyware",
        "keylogger","trojan","botnet","worm","virus","backdoor","dropper","loader","stager",
        "socket","packet","frame","datagram","protocol","cipher","hash","digest","entropy",
        "heap","stack","kernel","userland","syscall","interrupt","hook","injection","hijack",
        "spoofing","sniffing","fuzzing","fuzzer","scanner","crawler","proxy","tunnel","pivot",
        "lateral","escalate","persist","evade","obfuscate","bytecode","opcode","disassemble",
        "decompile","unpack","decrypt","patch","beacon","cobalt","stager","reflective",
        "hollow","process","thread","token","impersonate","kerberos","ntlm","lsass","shadow",
    ],
    "magic": [
        "arcanum","grimoire","sigil","rune","glyph","ward","seal","bind","curse","hex",
        "charm","enchant","bewitch","beguile","glamour","illusion","phantasm","mirage",
        "abjuration","conjuration","divination","enchantment","evocation","necromancy",
        "transmutation","astral","ethereal","liminal","planar","dimensional","temporal",
        "cauldron","chalice","athame","wand","staff","orb","crystal","mirror","candle",
        "solstice","equinox","sabbat","esbat","coven","circle","pentacle","triquetra",
        "elemental","earth","water","fire","air","spirit","void","shadow","light",
        "druid","wicca","shaman","mystic","seer","oracle","prophet","sibyl","pythia",
        "alchemy","elixir","quintessence","azoth","tarot","ogham","kabbalah","geomancy",
    ],
    "dark": [
        "void","abyss","shade","dusk","umbra","penumbra","eclipse","midnight","twilight",
        "gloom","murk","shadow","darkness","obscure","obscurity","opaque","dim","dusky",
        "noir","sable","pitch","jet","coal","ebony","onyx","raven","crow","nightfall",
        "nightshade","nightcrawler","nightmare","wraith","specter","phantom","ghost","shade",
        "revenant","banshee","lich","necromancer","undead","cursed","damned","forsaken",
        "fallen","broken","shattered","hollow","empty","barren","desolate","wasteland",
        "ruin","decay","entropy","oblivion","nothing","null","zero","dead","death","end",
    ],
    "fire": [
        "ember","blaze","inferno","ash","cinder","spark","flame","ignite","kindle","torch",
        "pyre","conflagration","wildfire","bonfire","campfire","hearth","forge","furnace",
        "kiln","crucible","molten","magma","lava","volcano","eruption","pyroclast","tephra",
        "scorch","sear","char","brand","burn","incinerate","immolate","combust","smolder",
        "flicker","glimmer","glow","radiate","phosphor","incandescent","luminous","fiery",
        "ardent","fervent","blazing","scorching","searing","torrid","sweltering","broiling",
        "hellfire","dragonfire","solar","nova","supernova","plasma","fusion","fission",
    ],
    "ice": [
        "frost","glacial","arctic","frozen","permafrost","tundra","snowflake","blizzard",
        "sleet","hail","icicle","glacier","iceberg","floe","pack","shelf","cap","sheet",
        "cryogenic","absolute","zero","kelvin","celsius","frigid","gelid","freezing","polar",
        "boreal","subarctic","alpine","subalpine","montane","snowline","treeline","frostline",
        "permafrost","cryosphere","cryogenic","cryonics","cryopreservation","cryotherapy",
        "hypothermia","frostbite","snowblind","whiteout","avalanche","icestorm","snowstorm",
        "crystal","quartz","diamond","sapphire","aquamarine","topaz","zircon","moonstone",
    ],
    "ocean": [
        "abyss","tide","coral","drift","current","surge","swell","breaker","whitecap",
        "tsunami","tidal","wave","spray","foam","brine","salt","kelp","reef","atoll","shoal",
        "depth","fathom","league","knot","nautical","maritime","pelagic","benthic","abyssal",
        "hadal","neritic","littoral","intertidal","subtidal","supratidal","estuary","lagoon",
        "fjord","sound","strait","channel","passage","cove","bay","gulf","sea","ocean",
        "pacific","atlantic","indian","arctic","southern","mediterranean","caribbean","coral",
        "whale","dolphin","shark","octopus","jellyfish","squid","nautilus","cuttlefish",
    ],
    "storm": [
        "gale","surge","squall","typhoon","cyclone","vortex","maelstrom","tempest","deluge",
        "downpour","cloudburst","torrent","cascade","torrent","flood","inundation","overflow",
        "billow","eddy","whirlpool","whorl","spiral","helix","gyration","rotation","revolution",
        "turbulence","convection","updraft","downdraft","windshear","microburst","derecho",
        "haboob","sirocco","mistral","tramontane","bora","foehn","chinook","scirocco","levante",
        "ponente","gregale","libeccio","ostro","tramontana","etesian","meltemi","shamal",
        "harmattan","simoom","khamsin","haboob","storm","sandstorm","blizzard","whiteout",
    ],
    "viking": [
        "ragnar","bjorn","sigurd","freyr","gunnar","leif","eric","ivar","rollo","halfdan",
        "olaf","hakon","sven","thorvald","gudrid","eirik","floki","ragnhild","ingrid","astrid",
        "valhalla","asgard","midgard","jotunheim","niflheim","muspelheim","alfheim","svartalfheim",
        "yggdrasil","bifrost","mjolnir","gungnir","draupnir","gleipnir","skidbladnir","naglfar",
        "berserker","huscarl","jarl","chieftain","hersir","thrall","karle","drengr","vikingr",
        "longship","drakkar","knorr","snekkja","karfi","faering","langskip","skiplag",
        "skald","rune","futhark","blot","seidr","galdr","volva","norns","wyrd","orlog",
    ],
    "samurai": [
        "ronin","katana","bushido","kensei","shogun","daimyo","hatamoto","bannerman",
        "seppuku","harakiri","iaido","kenjutsu","battojutsu","ninjutsu","taijutsu","bojutsu",
        "naginata","yari","tetsubo","kanabo","tanto","wakizashi","nodachi","odachi","tachi",
        "kabuto","menpo","kote","suneate","haidate","sode","nodowa","kikko","haramaki",
        "zen","rectitude","courage","benevolence","respect","honesty","honor",
        "loyalty","devotion","sincerity","wisdom","compassion","justice","righteousness",
        "sakura","torii","shrine","temple","dojo","tatami","shoji","fusuma","engawa",
    ],
    "aztec": [
        "quetzal","coatl","xochitl","tonatiuh","tlaloc","huitzilopochtli","quetzalcoatl",
        "tezcatlipoca","xipe","coatlicue","chalchiuhtlicue","tlazolteotl","xochiquetzal",
        "tenochtitlan","teotihuacan","tlacopan","texcoco","cholula","xochimilco","tlatelolco",
        "jaguar","eagle","serpent","sun","moon","earth","water","fire","wind","rain","lightning",
        "obsidian","jade","turquoise","gold","feather","cacao","maize","agave","copal","rubber",
        "macuahuitl","atlatl","tepoztopilli","chimalli","tlahuiztli","xiuhuitzolli","cozcatl",
        "calpulli","altepetl","tlatoani","cihuacoatl","huey","pochteca","tameme",
    ],
    "celtic": [
        "druide","ogham","brigid","lugh","dagda","morrigan","cernunnos","danu","tuatha",
        "fionn","cuchulainn","conchobar","medb","fergus","diarmuid","grainne","ossian","bran",
        "camelot","avalon","tintagel","glastonbury","stonehenge","avebury","newgrange","tara",
        "samhain","imbolc","beltane","lughnasadh","ostara","yule","mabon","litha","lammas",
        "triskele","triquetra","knotwork","spirals","labyrinth","maze","mandala","pattern",
        "eire","alba","cymru","breizh","kernow","mannin","galicia","asturias","brittany",
        "clan","tuath","tribe","sept","family","kinship","loyalty","honor","bravery","valor",
    ],
    "egyptian": [
        "ankh","kha","nefret","amun","pharaoh","sphinx","pyramid","obelisk","papyrus","lotus",
        "scarab","cobra","falcon","ibis","jackal","crocodile","hippo","cat","lion","ram",
        "cartouche","hieroglyph","demotic","coptic","cuneiform","scroll","tablet","stele",
        "canopic","ushabti","amulet","talisman","charm","spell","curse","blessing","prayer",
        "nile","delta","flood","silt","black","land","red","desert","duat","amduat","book",
        "dead","weighing","heart","feather","maat","truth","justice","balance","harmony",
        "thebes","memphis","heliopolis","karnak","luxor","edfu","dendera","abydos","saqqara",
    ],
    "roman": [
        "acer","cato","draco","lucius","marcus","gaius","publius","quintus","titus","julius",
        "augustus","tiberius","caligula","claudius","nero","vespasian","domitian",
        "nerva","trajan","hadrian","antoninus","commodus","septimius","caracalla",
        "legion","cohort","century","maniple","turma","ala","vexillation","auxilia","limitanei",
        "gladius","pilum","scutum","lorica","galea","caligae","paludamentum","sagum","cucullus",
        "forum","basilica","circus","amphitheater","theater","baths","aqueduct","road","bridge",
        "senate","consul","praetor","quaestor","censor","tribune","dictator","imperator","caesar",
    ],
    "spartan": [
        "leonidas","agis","lysander","brasidas","pausanias","cleomenes","archidamus","agesilaus",
        "laconia","sparta","peloponnese","taygetos","eurotas","parnon","malea","matapan",
        "phalanx","hoplite","aspis","dory","xiphos","kopis","sarissa","xyston","javelin",
        "agoge","krypteia","syssitia","kleros","helot","perioikoi","spartan","lacedaemon",
        "battle","thermopylae","plataea","mantinea","leuctra","sellasia","megalopolis",
        "molon","labe","shield","arete","kleos","time","moira","xenia","eunomia",
        "sophrosyne","andreia","phronesis",
    ],
    "gemstones": [
        "diamond","ruby","emerald","sapphire","amethyst","topaz","opal","pearl","jade","onyx",
        "garnet","tourmaline","aquamarine","alexandrite","spinel","tanzanite","zircon","citrine",
        "peridot","malachite","turquoise","lapis","lazuli","moonstone","sunstone","labradorite",
        "amazonite","chrysocolla","rhodonite","rhodochrosite","kunzite","hiddenite","tsavorite",
        "demantoid","andradite","grossular","hessonite","spessartine","almandine","pyrope",
        "uvarovite","paraiba","indicolite","verdelite","rubellite","watermelon","achroite",
        "benitoite","painite","musgravite","grandidierite","jeremejevite","serendibite","taaffeite",
    ],
    "metals": [
        "titanium","tungsten","osmium","iridium","cobalt","vanadium","chromium","manganese",
        "niobium","molybdenum","ruthenium","rhodium","palladium","rhenium","hafnium","tantalum",
        "platinum","gold","silver","iron","copper","zinc","tin","lead","aluminum","magnesium",
        "calcium","sodium","potassium","lithium","beryllium","scandium","yttrium","zirconium",
        "bismuth","antimony","tellurium","selenium","arsenic","germanium","gallium","indium",
        "thallium","mercury","cadmium","strontium","barium","radium","francium","cesium",
        "rubidium","lanthanum","cerium","praseodymium","neodymium","samarium","europium",
    ],
    "colorsen": [
        "crimson","scarlet","vermillion","carmine","burgundy","maroon","cherry","rose","blush",
        "salmon","coral","tangerine","amber","ochre","gold","khaki","chartreuse","lime","olive",
        "emerald","teal","cyan","azure","cobalt","sapphire","indigo","violet","lavender","mauve",
        "lilac","periwinkle","amethyst","plum","eggplant","magenta","fuchsia","cerise","pink",
        "ivory","cream","beige","ecru","linen","bisque","wheat","tan","bronze","copper",
        "mahogany","sienna","umber","sepia","taupe","grey","charcoal","slate","pewter","silver",
        "platinum","white","snow","pearl","alabaster","chalk","bone","eggshell",
    ],
    "colorsfr": [
        "cramoisi","ecarlate","vermillon","carmin","bordeaux","marron","cerise","rose","saumon",
        "corail","orange","ambre","ocre","or","kaki","citron","lime","olive","emeraude","sarcelle",
        "cyan","azur","cobalt","saphir","indigo","violet","lavande","mauve","lilas","pervenche",
        "amethyste","prune","magenta","fuchsia","ivoire","creme","beige","ecru",
        "lin","ble","bisque","bronze","cuivre","acajou","sienne","ombre","sepia","taupe",
        "gris","charbon","ardoise","etain","argent","platine","blanc","neige","perle","albatre",
        "craie","os","coquille","nacre","lait","nuage","brume","brouillard","fumee",
    ],
    "emotions": [
        "wrath","grief","bliss","dread","angst","envy","spite","lust","pride","sloth","greed",
        "gluttony","despair","euphoria","melancholy","nostalgia","serenity","ecstasy",
        "terror","anxiety","panic","phobia","paranoia","obsession","mania","hysteria","apathy",
        "indifference","stoicism","equanimity","tranquility","contentment","satisfaction","joy",
        "elation","exhilaration","rapture","fervor","passion","ardor","zeal","enthusiasm","vigor",
        "courage","valor","bravery","audacity","tenacity","resilience","fortitude","perseverance",
        "compassion","empathy","sympathy","kindness","generosity","gratitude","humility","mercy",
    ],
    "philosophy": [
        "stoic","axiom","logos","ethos","pathos","pragma","techne","episteme","phronesis",
        "arete","eudaimonia","aponia","ataraxia","apatheia","katalepsis","synkatathesis",
        "epoche","skeptic","cynic","epicurean","peripatetic","platonic","aristotelian",
        "socratic","presocratic","sophist","sophistry","dialectic","dialectics","rhetoric",
        "ontology","epistemology","metaphysics","ethics","aesthetics","logic","axiology",
        "phenomenology","hermeneutics","existentialism","nihilism","absurdism","pragmatism",
        "empiricism","rationalism","idealism","materialism","dualism","monism","pluralism",
        "determinism","libertarianism","compatibilism","consequentialism","deontology","virtue",
    ],
    "duality": [
        "yin","yang","dusk","dawn","chaos","order","light","dark","fire","ice","sun","moon",
        "earth","sky","life","death","war","peace","love","hate","creation","destruction",
        "alpha","omega","begin","end","first","last","north","south","east","west","above","below",
        "rise","fall","ascend","descend","wax","wane","bloom","wither","birth","day","night",
        "good","evil","truth","lie","real","fake","solid","void","full","empty","loud","silent",
        "fast","slow","hot","cold","wet","dry","hard","soft","sharp","blunt","bright","dim",
        "macro","micro","cosmos","quantum","infinite","finite","eternal","mortal","divine","human",
    ],
    "pronounceable": [
        "kova","zara","nelo","tavi","mira","sefa","daro","lenu","piko","vane","relo","tuva",
        "mako","seli","devo","kira","namo","telo","vari","muse","sako","deli","keva","runo",
        "palo","temi","vora","melo","saki","kano","remi","toki","varu","luka","niko","taro",
        "sena","vela","miko","dako","reni","nova","luna","aria","echo","iris","eden","orin",
        "asha","zion","nara","kaia","mila","lena","vera","cleo","demi","emma","faye","gaia",
        "hana","isla","jade","lila",
    ],
    "brandable": [
        "stripe","slack","zoom","snap","vine","bump","drift","float","glide","hover","launch",
        "pivot","scale","shift","spark","surge","swipe","sync","trend","vibe","warp","wave",
        "blend","boost","bridge","burst","click","cloud","crash","crux","dash","data","edge",
        "flow","flux","frame","fresh","fuse","gain","grid","grip","grow","hack","hash","heap",
        "hub","hyper","idea","input","intel","key","knot","layer","lean","lens","lever","link",
        "loop","map","mesh","meta","mint","mix","node","norm","null","open","ops","orbit","page",
        "parse","path","peak","pipe","pixel","plan","platform","plug","point","post","prime","probe",
    ],
    "gamer": [
        "frag","noob","pwned","gg","ez","rekt","grind","loot","gear","raid","boss","tank",
        "dps","heal","buff","nerf","patch","meta","carry","feed","tilt","flame","toxic","smurf",
        "aimbot","wallhack","spinbot","rage","quit","dc","lag","ping","fps","ms","ttk","hs",
        "clutch","ace","eco","rush","peek","hold","rotate","flank","lurk","anchor","entry",
        "fragger","igl","awper","rifler","support","flex","main","one","trick","otp","hardstuck",
        "diamond","platinum","gold","silver","bronze","iron","master","grandmaster","challenger",
        "mythic","immortal","radiant","predator","apex","eagle","guardian","crusader","archon",
    ],
}

THEMES_EXTRA = {
    "ninja": ["shadow","stealth","silent","blade","dagger","shuriken","kunai","katana","scroll",
        "hide","strike","vanish","ghost","phantom","dark","moon","night","veil","mask","cloak",
        "mist","fog","smoke","wind","swift","quick","fatal","deadly","lethal","secret"],
    "gladiator": ["arena","colosseum","sand","blood","glory","victory","champion","warrior",
        "shield","sword","spear","net","trident","helmet","armor","battle","fight","duel",
        "crowd","roar","lion","tiger","beast","slave","free","roman","empire","death","life"],
    "dragon": ["scale","claw","fang","wing","fire","roar","flight","nest","hoard","gold",
        "treasure","ancient","elder","wyrm","drake","wyvern","serpent","coil","tail","breath",
        "smoke","ember","ash","cinder","inferno","blaze","scorch","char","burn","ignite"],
    "witch": ["hex","curse","spell","brew","potion","cauldron","herb","moon","night","shadow",
        "raven","crow","cat","familiar","coven","circle","candle","flame","smoke","incense",
        "crystal","orb","mirror","tarot","pentacle","sigil","rune","charm","enchant","bewitch"],
    "demon": ["inferno","abyss","void","chaos","dark","shadow","curse","dread","terror","fear",
        "malice","spite","wrath","fury","rage","hate","vengeance","doom","ruin","destroy",
        "corrupt","taint","blight","plague","pestilence","famine","war","death","hell","fire"],
    "angel": ["light","grace","divine","holy","sacred","pure","heaven","cloud","wing","halo",
        "glory","radiance","luminous","celestial","ethereal","spirit","soul","peace","love",
        "mercy","compassion","charity","faith","hope","truth","wisdom","justice","valor","virtue"],
    "forest": ["oak","pine","birch","maple","cedar","sequoia","redwood","grove","thicket","glade",
        "meadow","clearing","canopy","understory","shrub","fern","moss","lichen","mushroom","spore",
        "root","bark","branch","leaf","needle","cone","acorn","seed","bloom","flower"],
    "desert": ["sand","dune","oasis","mirage","heat","sun","cactus","scorpion","snake","lizard",
        "hawk","vulture","camel","nomad","tribe","caravan","spice","salt","stone","rock",
        "canyon","gorge","mesa","plateau","badland","wasteland","barren","arid","dry","dust"],
    "space": ["cosmos","nebula","galaxy","quasar","pulsar","neutron","black","hole","event",
        "horizon","singularity","wormhole","stargate","portal","void","vacuum","plasma","ion",
        "photon","electron","proton","quantum","relativity","gravity","orbit","trajectory","vector"],
    "ocean2": ["deep","abyss","trench","mariana","hadal","benthic","pelagic","abyssal","midnight",
        "twilight","sunlight","epipelagic","mesopelagic","bathypelagic","abyssopelagic","hadalpelagic",
        "coral","reef","atoll","shoal","bank","seamount","ridge","rift","basin"],
    "storm2": ["cyclone","typhoon","hurricane","tornado","waterspout","haboob","derecho","squall",
        "gale","tempest","maelstrom","vortex","whirlwind","dust","devil","sandstorm","blizzard",
        "snowsquall","ice","storm","thunderstorm","lightning","thunder","hail","sleet","freezing"],
    "lore": ["legend","myth","tale","saga","epic","ballad","chronicle","annals","tome","codex",
        "grimoire","scroll","tablet","inscription","relic","artifact","totem","idol","effigy",
        "prophecy","oracle","vision","dream","omen","portent","sign","wonder","miracle","mystery"],
    "mage": ["arcane","mystic","esoteric","occult","eldritch","arcanum","grimoire","tome","scroll",
        "spell","rune","glyph","sigil","ward","seal","binding","summon","conjure","invoke","banish",
        "shield","barrier","veil","shroud","cloak","illude","glamour","enchant","bewitch"],
    "assassin2": ["silent","swift","deadly","fatal","lethal","precise","accurate","calculated",
        "cold","ruthless","merciless","relentless","unstoppable","shadow","ghost","phantom","wraith",
        "specter","shade","darkness","night","void","nothing","nowhere","everywhere","unseen"],
    "warlock": ["pact","bargain","deal","contract","soul","power","dark","eldritch","arcane",
        "forbidden","cursed","tainted","corrupted","twisted","warped","broken","shattered","void",
        "chaos","entropy","destruction","obliteration","annihilation","devastation","ruin","doom"],
}
THEMES.update(THEMES_EXTRA)

# ── NETTOYAGE ─────────────────────────────────────────────────────────────────
def strip_accents(s):
    return ''.join(c for c in unicodedata.normalize('NFD', s)
                   if unicodedata.category(c) != 'Mn')


def is_valid(name):
    if not (2 <= len(name) <= 32): return False
    if not re.match(r'^[a-z0-9][a-z0-9_]*[a-z0-9]$', name): return False
    if '__' in name: return False
    return True


def is_valid_vanity(code):
    return bool(re.match(r'^[a-z0-9\-]{2,32}$', code))


# ── CHARGEMENT DICOS ──────────────────────────────────────────────────────────
def load_wordlist(path):
    if not os.path.exists(path): return []
    words = set()
    with open(path, encoding="utf-8", errors="ignore") as f:
        if path.endswith(".json"):
            try:
                lines = json.load(f)
            except Exception as ex:
                print(f"[WARN] {path} illisible : {ex}")
                return []
        else:
            lines = f
        for line in lines:
            w = strip_accents(str(line).strip().lower())
            if re.match(r'^[a-z]{3,20}$', w):
                words.add(w)
    return list(words)


def load_cities(path):
    cities = set()
    if not os.path.exists(path): return []
    try:
        with open(path, encoding="utf-8", errors="ignore") as f:
            for row in csv.DictReader(f):
                name = row.get("name", "").strip()
                if not name: continue
                cleaned = re.sub(r'[^a-z]', '', strip_accents(name.lower()))
                if 3 <= len(cleaned) <= 20:
                    cities.add(cleaned)
    except Exception as e:
        print(f"[WARN] villes : {e}")
    return list(cities)


def load_cities_by_country(path):
    """Retourne un dict {country_code_lower: [villes]} depuis le CSV world-cities."""
    result = {}
    if not os.path.exists(path): return result
    try:
        with open(path, encoding="utf-8", errors="ignore") as f:
            for row in csv.DictReader(f):
                name    = row.get("name", "").strip()
                country = row.get("country", "").strip().lower()
                if not name or not country: continue
                cleaned = re.sub(r'[^a-z]', '', strip_accents(name.lower()))
                if 3 <= len(cleaned) <= 20:
                    result.setdefault(country, set()).add(cleaned)
    except Exception as e:
        print(f"[WARN] villes_by_country : {e}")
    return {k: list(v) for k, v in result.items()}


print("[*] Chargement des dicos...")
_loaded_fr     = load_wordlist("words_fr.json")
_loaded_en     = load_wordlist("words_en.txt")
_loaded_cities = load_cities("words_cities.csv")

BUILTIN_FR = ["lune","soleil","etoile","ciel","nuage","brume","orage","tonnerre","eclair",
    "pluie","neige","givre","glace","vent","tempete","montagne","vallee","desert","foret",
    "ocean","mer","lac","riviere","cascade","vague","ile","falaise","caverne","roche","flamme",
    "fleur","rose","lys","chene","pin","bouleau","loup","renard","corbeau","chouette","aigle"]
BUILTIN_EN = ["moon","sun","star","sky","cloud","mist","storm","thunder","lightning","rain",
    "snow","frost","ice","wind","gale","mountain","valley","desert","forest","ocean","sea",
    "lake","river","waterfall","wave","island","cliff","cave","rock","flame","flower","rose"]

ALL_FR = _loaded_fr if _loaded_fr else BUILTIN_FR
ALL_EN = _loaded_en if _loaded_en else BUILTIN_EN

FAMOUS_CITIES = [
    "paris","london","berlin","tokyo","rome","madrid","barcelona","amsterdam","vienna","prague",
    "budapest","stockholm","oslo","copenhagen","zurich","geneva","moscow","istanbul","dubai","cairo",
    "sydney","melbourne","toronto","montreal","miami","boston","chicago","seattle","denver","phoenix",
    "singapore","bangkok","seoul","osaka","kyoto","taipei","hongkong","shanghai","beijing","delhi",
    "mumbai","lyon","marseille","bordeaux","toulouse","nice","nantes","strasbourg","milan","florence",
    "venice","naples","lisbon","porto","athens","brussels","antwerp","hamburg","munich","frankfurt",
    "cologne","warsaw","bucharest","sofia","zagreb","helsinki","riga","vilnius","tallinn","reykjavik",
    "dublin","edinburgh","glasgow","manchester","birmingham","liverpool","leeds","bristol","cardiff","belfast",
    "vancouver","calgary","ottawa","quebec","lagos","nairobi","accra","dakar","casablanca",
    "marrakech","tunis","algiers","johannesburg","capetown","pretoria","abuja","addisababa","kampala",
]
_famous_set = set(FAMOUS_CITIES)
if _loaded_cities:
    ALL_CITIES = FAMOUS_CITIES + [c for c in _loaded_cities if c not in _famous_set]
else:
    ALL_CITIES = FAMOUS_CITIES

LANGS = {
    "de": ["wald","stein","berg","fluss","see","mond","sonne","wind","feuer","wasser","erde",
           "wolf","fuchs","adler","eule","bar","lowe","tiger","rabe","schlange","sturm","blitz",
           "nebel","frost","glut","asche","dunkel","licht","schatten","geist","seele","traum"],
    "es": ["luna","sol","viento","fuego","agua","tierra","lobo","aguila","cuervo","sombra",
           "noche","alba","tormenta","rayo","trueno","montana","rio","lago","mar","bosque",
           "desierto","hielo","nieve","bruma","niebla","humo","llama","ceniza","polvo","roca"],
    "it": ["luna","sole","vento","fuoco","acqua","terra","lupo","aquila","corvo","ombra",
           "notte","alba","tempesta","fulmine","tuono","montagna","fiume","lago","mare","bosco",
           "deserto","ghiaccio","neve","nebbia","fumo","fiamma","cenere","polvere","roccia","luce"],
    "pt": ["lua","sol","vento","fogo","agua","terra","lobo","aguia","corvo","sombra",
           "noite","alba","tempestade","raio","trovao","montanha","rio","lago","mar","floresta",
           "deserto","gelo","neve","neblina","fumaca","chama","cinza","poeira","rocha","luz"],
    "nl": ["maan","zon","wind","vuur","water","aarde","wolf","adelaar","raaf","schaduw",
           "nacht","dageraad","storm","bliksem","donder","berg","rivier","meer","zee","bos",
           "woestijn","ijs","sneeuw","mist","rook","vlam","as","stof","rots","licht"],
    "pl": ["ksiezyc","slonce","wiatr","ogien","woda","ziemia","wilk","orel","kruk","cien",
           "noc","swit","burza","piorun","grzmot","gora","rzeka","jezioro","morze","las",
           "pustynia","lod","snieg","mgla","dym","plomien","popiol","pyl","skala","swiatlo"],
    "sv": ["mane","sol","vind","eld","vatten","jord","varg","orn","korp","skugga",
           "natt","gryning","storm","blixt","aska","berg","flod","sjo","hav","skog",
           "oken","is","sno","dimma","rok","flamma","damm","klippa","ljus"],
    "no": ["mane","sol","vind","ild","vann","jord","ulv","orn","ravn","skygge",
           "natt","gry","storm","lyn","torden","fjell","elv","innsjo","hav","skog",
           "oken","is","sno","take","rok","flamme","aske","stov","klippe","lys"],
    "jp": ["tsuki","hoshi","kaze","hi","mizu","uchi","sora","yama","kawa","umi",
           "mori","shiro","kuroi","aoi","aka","midori","kiiro","kage","hikari",
           "katana","ninja","samurai","ronin","shogun","dojo","sakura","fuji","oni","tengu"],
    "ko": ["dal","byul","baram","bul","mul","san","gang","bada","hanal","areum",
           "bidam","cheon","earth","black","white","blue","red","green","shadow","light"],
    "ar": ["nour","badr","fajr","leil","qamar","najm","rih","bahr","jabal","sahara",
           "asad","namir","saqr","dhi","iblis","jinn","marid","ifrit","silat","ghoul"],
    "ru": ["luna","zvezda","veter","ogon","voda","les","more","gora","reka","noch",
           "volya","sila","dukh","volk","orel","medved","lion","tigr","zmey","feniks"],
}

print(f"[*] Prêt — FR:{len(ALL_FR):,} EN:{len(ALL_EN):,} Villes:{len(ALL_CITIES):,}")
if not _loaded_fr:
    print("[WARN] Dico FR non chargé : seuls 41 mots de secours sont utilisés.")


# ═══════════════════════════════════════════════════════════════════════════════
#  🇫🇷  MOTEUR DE CONJUGAISON FRANÇAIS
#  Génère programmatiquement toutes les formes conjuguées des verbes du dico FR.
#  Couvre : présent, imparfait, futur simple, passé simple, conditionnel présent,
#           subjonctif présent, impératif, participes présent et passé.
#  Résultat injecté dans ALL_FR → disponible dans tous les scans.
# ═══════════════════════════════════════════════════════════════════════════════

def _conjugate_fr(infinitif: str) -> list[str]:
    """
    Retourne toutes les formes conjuguées déduites de l'infinitif.
    Couvre les 3 groupes + irréguliers fréquents.
    Sortie : liste de formes ASCII minuscules valides pour Discord.
    """
    inf = strip_accents(infinitif.strip().lower())
    if not re.match(r'^[a-z]{4,20}$', inf):
        return []
    forms = set()

    # ── Groupe 1 : -er ────────────────────────────────────────────────────────
    if inf.endswith("er") and not inf.endswith("aller"):
        rad = inf[:-2]
        # Particularités orthographiques
        rad_nous = rad
        rad_imp  = rad
        if rad.endswith("g"):   rad_nous = rad + "e"        # nager → nageons
        if rad.endswith("c"):   rad_nous = rad[:-1] + "c"   # placer → plaçons → normalisé
        if rad.endswith("el") or rad.endswith("et"):
            rad_imp = rad + rad[-1]                          # appeler → appell-
        if rad.endswith("e") and len(rad) > 2:
            rad_imp = rad                                    # peser → pès- (simplification)

        # Présent
        for s in ("e","es","e","ons","ez","ent"):
            forms.add(rad + s) if s in ("ons","ez") else forms.add(rad_imp + s)
        # Imparfait
        for s in ("ais","ais","ait","ions","iez","aient"):
            forms.add(rad_nous + s) if s in ("ions","iez") else forms.add(rad + s)
        # Futur
        for s in ("erai","eras","era","erons","erez","eront"):
            forms.add(rad + s)
        # Passé simple
        for s in ("ai","as","a","ames","ates","erent"):
            forms.add(rad + s)
        # Conditionnel
        for s in ("erais","erais","erait","erions","eriez","eraient"):
            forms.add(rad + s)
        # Subjonctif présent
        for s in ("e","es","e","ions","iez","ent"):
            forms.add(rad_nous + s) if s in ("ions","iez") else forms.add(rad_imp + s)
        # Impératif
        forms.update([rad_imp + "e", rad_nous + "ons", rad + "ez"])
        # Participes
        forms.add(rad + "ant")   # présent
        forms.add(rad + "e")     # passé m.s.
        forms.add(rad + "es")    # passé f.s.
        forms.add(rad + "es")    # passé m.pl.

    # ── Groupe 2 : -ir (finissant) ────────────────────────────────────────────
    elif inf.endswith("ir") and len(inf) > 4:
        rad = inf[:-2]
        rad2 = rad + "iss"       # radical long (finir → finiss-)
        # Présent
        forms.update([rad+"is", rad+"is", rad+"it", rad2+"ons", rad2+"ez", rad2+"ent"])
        # Imparfait
        for s in ("ais","ais","ait","ions","iez","aient"):
            forms.add(rad2 + s)
        # Futur
        for s in ("irai","iras","ira","irons","irez","iront"):
            forms.add(rad + s)
        # Passé simple
        for s in ("is","is","it","imes","ites","irent"):
            forms.add(rad + s)
        # Conditionnel
        for s in ("irais","irais","irait","irions","iriez","iraient"):
            forms.add(rad + s)
        # Subjonctif
        for s in ("isse","isses","isse","issions","issiez","issent"):
            forms.add(rad + s)
        # Participes
        forms.add(rad + "issant")
        forms.add(rad + "i")
        forms.add(rad + "ie")
        forms.add(rad + "is")

    # ── Groupe 3 : -re ────────────────────────────────────────────────────────
    elif inf.endswith("re") and len(inf) > 4:
        rad   = inf[:-2]   # prendr
        rad_e = inf[:-1]   # prendre → prendre (garde le e)
        # Futur/conditionnel : inf sans -e final → prendre → prendr + ai etc.
        # (l'infinitif -re perd son e : prendre → je prendrai, pas prendrerai)
        rad_fut = inf[:-1] if inf[-2] == 'r' else rad   # prendr-e → prendr
        # Présent
        forms.update([rad+"s", rad+"", rad+"ons", rad+"ez", rad+"ent"])
        # Imparfait
        for s in ("ais","ait","ions","iez","aient"):
            forms.add(rad + s)
        # Futur
        for s in ("ai","as","a","ons","ez","ont"):
            forms.add(rad_fut + s)
        # Passé simple
        for s in ("is","it","imes","ites","irent"):
            forms.add(rad + s)
        # Conditionnel
        for s in ("ais","ait","ions","iez","aient"):
            forms.add(rad_fut + s)
        # Subjonctif
        for s in ("e","es","ions","iez","ent"):
            forms.add(rad + s)
        # Participes
        forms.add(rad + "ant")
        forms.add(rad + "u")
        forms.add(rad + "ue")
        forms.add(rad + "us")

    # ── Irréguliers fréquents ─────────────────────────────────────────────────
    _IRREG: dict[str, list[str]] = {
        "etre":   ["suis","es","est","sommes","etes","sont","etais","etait","etions",
                   "etaient","serai","seras","sera","serons","serez","seront",
                   "serais","serait","serions","seraient","sois","soit","soyons","soyez",
                   "soient","etant","ete"],
        "avoir":  ["ai","as","avons","avez","ont","avais","avait","avions",
                   "avaient","aurai","auras","aura","aurons","aurez","auront",
                   "aurais","aurait","aurions","auraient","aie","ait","ayons","ayez",
                   "aient","ayant","eu"],
        "aller":  ["vais","vas","allons","allez","vont","allais","allait","allions",
                   "allaient","irai","iras","ira","irons","irez","iront",
                   "irais","irait","irions","iraient","aille","ailles","aillent",
                   "allant","alle"],
        "faire":  ["fais","faisons","faites","font","faisais","faisait","faisions",
                   "faisaient","ferai","feras","fera","ferons","ferez","feront",
                   "ferais","ferait","ferions","feraient","fasse","fasses","fassiez",
                   "fassions","fassent","faisant","fait","faite","faits","faites"],
        "venir":  ["viens","venons","venez","viennent","venais","venait","venions",
                   "viendrai","viendras","viendra","viendrons","viendrez","viendront",
                   "viendrais","viendrait","viendrions","viendraient",
                   "vienne","viennes","viennent","venant","venu","venue","venus"],
        "pouvoir":["peux","peut","pouvons","pouvez","peuvent","pouvais","pouvait",
                   "pouvions","pouvaient","pourrai","pourras","pourra","pourrons",
                   "pourrez","pourront","pourrais","pourrait","pourrions",
                   "pourraient","puisse","puisses","puissent","pouvant","pu"],
        "vouloir":["veux","veut","voulons","voulez","veulent","voulais","voulait",
                   "voulions","voulaient","voudrai","voudras","voudra","voudrons",
                   "voudrez","voudront","voudrais","voudrait","voudrions","voudraient",
                   "veuille","veuilles","veuillent","voulant","voulu","voulue"],
        "savoir": ["sais","savons","savez","savent","savais","savait","savions",
                   "savaient","saurai","sauras","saura","saurons","saurez","sauront",
                   "saurais","saurait","saurions","sauraient","sache","saches","sachent",
                   "sachons","sachez","sachant","su","sue","sus"],
        "prendre":["prends","prenons","prenez","prennent","prenais","prenait",
                   "prenions","prenaient","prendrai","prendras","prendra","prendrons",
                   "prendrez","prendront","prendrais","prendrait","prendrions",
                   "prendraient","prenne","prennes","prennent","prenant","pris","prise"],
        "mettre": ["mets","mettons","mettez","mettent","mettais","mettait","mettions",
                   "mettaient","mettrai","mettras","mettra","mettrons","mettrez",
                   "mettront","mettrais","mettrait","mettrions","mettraient",
                   "mette","mettes","mettent","mettant","mis","mise","mis"],
        "dire":   ["dis","disons","dites","disent","disais","disait","disions",
                   "disaient","dirai","diras","dira","dirons","direz","diront",
                   "dirais","dirait","dirions","diraient","dise","dises","disent",
                   "disant","dit","dite","dits"],
        "voir":   ["vois","voyons","voyez","voient","voyais","voyait","voyions",
                   "voyaient","verrai","verras","verra","verrons","verrez","verront",
                   "verrais","verrait","verrions","verraient","voie","voies","voient",
                   "voyant","vu","vue","vus"],
        "partir": ["pars","partons","partez","partent","partais","partait","partions",
                   "partaient","partirai","partiras","partira","partirons","partirez",
                   "partiront","partirais","partirait","partirions","partiraient",
                   "parte","partes","partent","partant","parti","partie","partis"],
        "sortir": ["sors","sortons","sortez","sortent","sortais","sortait","sortions",
                   "sortaient","sortirai","sortiras","sortira","sortirons","sortirez",
                   "sortiront","sortirais","sortirait","sortirions","sortiraient",
                   "sorte","sortes","sortent","sortant","sorti","sortie","sortis"],
        "croire": ["crois","croyons","croyez","croient","croyais","croyait","croyions",
                   "croyaient","croirai","croiras","croira","croirons","croirez","croiront",
                   "croirais","croirait","croirions","croiraient","croie","croies","croient",
                   "croyant","cru","crue","crus"],
        "devoir": ["dois","devons","devez","doivent","devais","devait","devions",
                   "devaient","devrai","devras","devra","devrons","devrez","devront",
                   "devrais","devrait","devrions","devraient","doive","doives","doivent",
                   "devant","du","due","dus"],
        "tenir":  ["tiens","tenons","tenez","tiennent","tenais","tenait","tenions",
                   "tenaient","tiendrai","tiendras","tiendra","tiendrons","tiendrez",
                   "tiendront","tiendrais","tiendrait","tiendrions","tiendraient",
                   "tienne","tiennes","tiennent","tenant","tenu","tenue","tenus"],
        "vivre":  ["vis","vivons","vivez","vivent","vivais","vivait","vivions",
                   "vivaient","vivrai","vivras","vivra","vivrons","vivrez","vivront",
                   "vivrais","vivrait","vivrions","vivraient","vive","vives","vivent",
                   "vivant","vecu","vecue","vecus"],
    }
    if inf in _IRREG:
        forms.update(_IRREG[inf])
        return [strip_accents(f) for f in forms if re.match(r'^[a-z]{2,20}$', strip_accents(f))]

    # Nettoyage final — retire accents résiduels, garde seulement a-z 2-20 chars
    cleaned = []
    for f in forms:
        fa = strip_accents(f)
        if re.match(r'^[a-z]{2,20}$', fa):
            cleaned.append(fa)
    return cleaned


def _build_conjugation_corpus() -> list[str]:
    """
    Applique _conjugate_fr sur tous les verbes connus (ALL_FR + liste hard-codée
    de ~300 verbes courants) et retourne un corpus dédupliqué.
    Lancé une seule fois au boot dans un thread.
    """
    # Verbes courants garantis même si le dico FR ne charge pas
    COMMON_VERBS = [
        "aimer","parler","chanter","danser","jouer","travailler","marcher","regarder",
        "ecouter","manger","boire","dormir","courir","sauter","voler","nager","plonger",
        "grimper","tomber","rester","partir","arriver","entrer","sortir","monter","descendre",
        "ouvrir","fermer","commencer","finir","terminer","continuer","arreter","changer",
        "penser","croire","savoir","connaitre","comprendre","apprendre","lire","ecrire",
        "dessiner","peindre","construire","detruire","vendre","acheter","payer","donner",
        "recevoir","envoyer","appeler","repondre","demander","expliquer","montrer","trouver",
        "chercher","perdre","gagner","joindre","rejoindre","suivre","conduire","rouler",
        "voler","nager","plonger","grimper","ramper","glisser","sauter","courir","marcher",
        "dormir","manger","boire","respirer","sentir","toucher","entendre","voir","regarder",
        "observer","noter","mesurer","peser","compter","calculer","resoudre","choisir",
        "decider","accepter","refuser","oublier","rappeler","souvenir","esperer","craindre",
        "aider","proteger","defendre","attaquer","fuir","cacher","montrer","offrir","vouloir",
        "pouvoir","devoir","falloir","valoir","pleuvoir","neiger","geler","fondre","bruler",
        "exploser","trembler","crier","rire","pleurer","sourire","applaudir","frapper",
        "couper","casser","reparer","nettoyer","laver","secher","plier","etendre","accrocher",
        "ranger","trier","organiser","planifier","preparer","cuisiner","servir","gouter",
        "voyager","visiter","explorer","decouvrir","inventer","creer","imaginer","rever",
        "mediter","prier","choisir","preferer","adorer","detester","respecter","admirer",
        "critiquer","evaluer","noter","corriger","ameliorer","developper","former","enseigner",
        "etudier","reviser","memoriser","oublier","rappeler","informer","communiquer","partager",
        "collaborer","negocier","convaincre","persuader","mentir","tromper","voler","rendre",
        "emprunter","preter","echanger","comparer","distinguer","identifier","classer","trier",
        "simplifier","completer","remplir","vider","ouvrir","fermer","verrouiller","deverrouiller",
        "allumer","eteindre","brancher","debrancher","installer","desinstaller","configurer",
        "programmer","coder","tester","verifier","analyser","comprendre","expliquer","resumer",
        "presenter","afficher","imprimer","sauvegarder","charger","telecharger","envoyer",
        "recevoir","stocker","archiver","supprimer","restaurer","copier","coller","couper",
        "modifier","editer","formater","publier","diffuser","transmettre","connecter","deconnecter",
        "synchroniser","mettre","prendre","laisser","apporter","emporter","ramener","rapporter",
        "pousser","tirer","soulever","porter","deposer","poser","placer","disposer","arranger",
        "assembler","demonter","remonter","ajuster","calibrer","regler","controler","surveiller",
        "proteger","securiser","crypter","decrypter","autoriser","interdire","valider","annuler",
        "confirmer","refuser","accepter","approuver","rejeter","signaler","alerter","prevenir",
        "avertir","notifier","informer","publier","cacher","reveler","exposer","proteger",
        "maintenir","conserver","preserverez","restaurer","recuperer","reparer","corriger",
        "optimiser","accelerer","ralentir","stopper","reprendre","relancer","redemarrer",
        "nourrir","grandir","vieillir","rajeunir","guerir","soigner","blesser","sauver",
        "mourir","naitre","exister","disparaitre","apparaitre","revenir","repartir","rentrer",
    ]

    candidate_verbs: set[str] = set()

    # Verbes déduits du dico FR (ceux qui finissent en -er, -ir, -re)
    for w in ALL_FR:
        if w.endswith(("er","ir","re")) and 4 <= len(w) <= 20:
            candidate_verbs.add(w)

    # Merge avec la liste hard-codée
    for v in COMMON_VERBS:
        candidate_verbs.add(strip_accents(v))

    corpus: set[str] = set()
    for verb in candidate_verbs:
        for form in _conjugate_fr(verb):
            if is_valid(form):
                corpus.add(form)

    print(f"[*] Conjugaisons FR : {len(candidate_verbs):,} verbes → {len(corpus):,} formes")
    return list(corpus)


# Lance la construction du corpus conjugaison en parallèle au boot
import threading as _threading
_conj_ready   = _threading.Event()
_conj_corpus: list[str] = []

def _boot_conjugations():
    global _conj_corpus
    _conj_corpus = _build_conjugation_corpus()
    print(f"[*] Conjugaisons prêtes : {len(_conj_corpus):,} formes")
    _conj_ready.set()

def _inject_conjugations():
    _before = len(ALL_FR)
    _existing = set(ALL_FR)
    for w in _conj_corpus:
        if w not in _existing:
            ALL_FR.append(w)
            _existing.add(w)
    print(f"[*] ALL_FR étendu : {_before:,} → {len(ALL_FR):,} (+{len(ALL_FR)-_before:,} conjugaisons)")

_threading.Thread(target=_boot_conjugations, daemon=True).start()

# ── VANITY BLACKLIST ──────────────────────────────────────────────────────────
VANITY_BLACKLIST = set([
    "discord","discordapp","discordnitro","nitro","nitrogift","gift","clyde","wumpus",
    "everyone","here","admin","administrator","moderator","mod","staff","owner","support",
    "help","official","team","bot","bots","google","youtube","twitter","facebook",
    "instagram","tiktok","snapchat","twitch","netflix","spotify","apple","microsoft",
    "amazon","meta","whatsapp","telegram","reddit","roblox","minecraft","fortnite",
    "valorant","steam","epic","riot","blizzard","activision","ubisoft","bethesda",
    "rockstar","porn","sex","xxx","nsfw","hack","hacker","crack","cheat","drug","drugs",
    "kill","murder","terrorist","isis","nazi","fbi","cia","nsa","interpol","police",
    "government","president","free","giveaway","airdrop","crypto","nft","bitcoin",
    "ethereum","scam","phishing","malware","virus","api","app","apps","web","www",
    "mail","email","login","signup","register","verify","account","billing","terms",
    "privacy","safety","security","payments","new","news","download","update","invite",
])


def is_vanity_allowed(code):
    code = code.lower()
    if code in VANITY_BLACKLIST: return False
    for banned in VANITY_BLACKLIST:
        if banned in code and len(banned) >= 5: return False
    return True


# ── TRANSFORMS ────────────────────────────────────────────────────────────────
AESTHETIC_MAP = {"a":"4","e":"3","i":"1","o":"0","s":"5","l":"1","t":"7","g":"9","b":"8"}


def to_aesthetic(word):
    variants = {word}
    full = word
    for k, v in AESTHETIC_MAP.items(): full = full.replace(k, v)
    if full != word and is_valid(full): variants.add(full)
    for i, c in enumerate(word):
        if c in AESTHETIC_MAP:
            v = word[:i] + AESTHETIC_MAP[c] + word[i+1:]
            if is_valid(v): variants.add(v)
    return list(variants)


def to_leet(word):
    return word.translate(str.maketrans("aeiost", "431057"))


def to_reverse(word):
    return word[::-1]


def to_underscore(word):
    if len(word) >= 4:
        mid = len(word) // 2
        return word[:mid] + "_" + word[mid:]
    return word


# ── BUILD POOL — pool élargi (paires + triplets + quadruplets + suffixes) ──────
#
#  Espace candidats théorique :
#    paires    : C(50k,2) ≈ 1.25 milliard de combinaisons mot+mot
#    triplets  : beaucoup plus — on pioche dans random.sample donc praticable
#    suffixes  : mots + {0-9, 00-99, 000-999, année, _xyz} → ×1000 par mot
#
#  build_pool ne les génère pas tous (trop long), mais un n élevé puise
#  dedans très largement, et _gen_combo / +lenNfull couvrent l'espace exhaustif.
# ──────────────────────────────────────────────────────────────────────────────
def build_pool(word_list, n=100, min_len=3, max_len=16,
               aesthetic=False, leet=False, reverse=False, underscore=False,
               preserve_order=False, dict_only=None):
    # dict_only=None → suit CONFIG["dict_only"] (True par défaut)
    # dict_only=True  → uniquement des vrais mots de dictionnaire (aucun combo/suffixe)
    # dict_only=False → mode complet avec combos, suffixes, triplets etc.
    if dict_only is None:
        dict_only = CONFIG.get("dict_only", True)

    solo = [w for w in word_list if min_len <= len(w) <= max_len and is_valid(w)]
    if not solo:
        return []
    if not preserve_order:
        random.shuffle(solo)

    # ── MODE DICTIONNAIRE PUR ────────────────────────────────────────────────
    # Ne renvoie QUE des vrais mots existants dans les wordlists FR/EN/thèmes.
    # Aucune combinaison, aucun suffixe numérique, aucun transform leet.
    if dict_only:
        return solo[:n]
    # ─────────────────────────────────────────────────────────────────────────

    pool: set[str] = set(solo[:n])

    if aesthetic:
        for w in solo[:n // 2]:
            for v in to_aesthetic(w):
                if is_valid(v): pool.add(v)
    if leet:
        for w in solo[:n // 2]:
            v = to_leet(w)
            if is_valid(v): pool.add(v)
    if reverse:
        for w in solo[:n // 2]:
            v = to_reverse(w)
            if is_valid(v): pool.add(v)
    if underscore:
        for w in solo[:n // 2]:
            v = to_underscore(w)
            if is_valid(v): pool.add(v)

    solo_set   = set(solo)
    solo_valid = [p for p in pool if '_' not in p and p in solo_set]
    valid_set  = set(solo_valid)

    # ── Paires (a+b) et paires inversées (b+a) ────────────────────────────────
    combos: list[str] = []
    src_pairs = random.sample(solo, min(600, len(solo)))
    for a, b in itertools.combinations(src_pairs, 2):
        if len(combos) >= n * 6: break
        ab = a + b
        ba = b + a
        if 5 <= len(ab) <= max_len:
            combos.append(ab)
            combos.append(a + "_" + b)
        if 5 <= len(ba) <= max_len:
            combos.append(ba)

    # ── Triplets (a+b+c) ──────────────────────────────────────────────────────
    shorts = [w for w in solo if 3 <= len(w) <= 5]
    random.shuffle(shorts)
    src_tri = shorts[:300]
    for i in range(0, len(src_tri) - 2, 1):
        if len(combos) >= n * 10: break
        a, b, c = src_tri[i], src_tri[i+1], src_tri[i+2]
        abc = a + b + c
        if 6 <= len(abc) <= max_len and abc not in pool:
            combos.append(abc)

    # ── Suffixes numériques : mot + 1-3 chiffres ─────────────────────────────
    num_src = random.sample(solo, min(400, len(solo)))
    for w in num_src:
        if len(combos) >= n * 15: break
        for suffix in (
            str(random.randint(0, 9)),
            str(random.randint(10, 99)),
            str(random.randint(100, 999)),
            str(random.randint(2000, 2025)),
        ):
            v = w + suffix
            if is_valid(v):
                combos.append(v)
        for prefix in (str(random.randint(0, 9)), str(random.randint(10, 99))):
            v = prefix + w
            if is_valid(v):
                combos.append(v)

    # ── Quadruplets ultra-courts (2+2+2+2 → 8 chars max) ─────────────────────
    micro = [w for w in solo if 2 <= len(w) <= 3]
    random.shuffle(micro)
    for i in range(0, min(len(micro) - 3, 500), 4):
        if len(combos) >= n * 20: break
        quad = micro[i] + micro[i+1] + micro[i+2] + micro[i+3]
        if 6 <= len(quad) <= max_len and is_valid(quad):
            combos.append(quad)

    random.shuffle(combos)
    deduped_combos = []
    seen_combos: set[str] = set(pool)
    for c in combos:
        if c not in seen_combos and is_valid(c):
            deduped_combos.append(c)
            seen_combos.add(c)

    extras = [p for p in pool if p not in valid_set and is_valid(p)]
    result = solo_valid + extras + deduped_combos
    return result[:n]


async def build_pool_async(*args, **kwargs):
    """build_pool dans un thread : ne bloque plus le bot."""
    return await asyncio.to_thread(build_pool, *args, **kwargs)


# ── DIAGNOSTIC : pourquoi le check a échoué ? ────────────────────────────────
LAST_POMELO: dict = {"status": "none", "body": "", "ts": 0.0}


def _fail_desc():
    """Message précis selon la dernière réponse réelle de Discord (au lieu d'un message générique)."""
    st, body = LAST_POMELO.get("status"), LAST_POMELO.get("body", "")
    if st == "none":
        return "> Aucune requête n'a encore été envoyée. Relance, puis fais `+tokentest`."
    if st == 401:
        return ("> **401 — token invalide ou expiré.**\n> Le token a été révoqué (changement de mot de passe, "
                "déconnexion, 2FA) ou mal copié.\n> Recopie-le dans `USER_TOKEN` sur Railway, sans guillemets, puis redéploie.")
    if st == 403:
        return ("> **403 — Discord refuse la requête.**\n> Causes fréquentes : compte à vérifier (email/téléphone) ou "
                "verrouillé, captcha exigé, ou IP du serveur (Railway) bloquée.\n"
                f"> Détail : `{body[:150]}`")
    if st == 400:
        # parsing intelligent du 400 (porté depuis SearchTag)
        low = body.lower()
        if _RE_THROTTLED.search(low):
            return ("> **400 — compte Discord throttlé.**\n> Le compte change de pseudo trop souvent — "
                    "Discord refuse temporairement toute vérification.\n> Laisse reposer le token "
                    "ou utilise plusieurs comptes en rotation (`USER_TOKEN=tok1,tok2,...`).")
        return f"> **400 — requête refusée par Discord.**\n> Détail : `{body[:150]}`"
    if st is None:
        return f"> **Erreur réseau** vers Discord.\n> Détail : `{body[:150]}`"
    return f"> **Réponse inattendue ({st}).**\n> Détail : `{body[:150]}`\n> Fais `+tokentest` pour diagnostiquer."


# ── Regex de classification des erreurs Discord (identique au site SearchTag) ─
_RE_THROTTLED = re.compile(
    r"too fast|too quickly|slow down|try again later|ralentis|trop vite|trop rapidement",
    re.IGNORECASE,
)
_RE_TAKEN = re.compile(
    r"already taken|already in use|too many users|username is unavailable|this username|is already registered",
    re.IGNORECASE,
)


# ── CHECK PSEUDO ──────────────────────────────────────────────────────────────
# Améliorations portées depuis le site SearchTag :
#  1. Multi-token rotation : chaque appel choisit un token via round-robin
#  2. Parsing intelligent des 4xx : distingue "account throttled" (le compte
#     a trop changé de pseudo récemment) de "pseudo réellement pris"
#  3. Retry automatique sur erreur réseau transitoire (1 tentative)
#  4. Sur 429, marque le token individuel et tente un autre token s'il en reste
async def check_available(session, username, _retry=0):
    if not _USER_TOKENS and not USER_TOKEN:
        return None
    token = _pick_user_token() or USER_TOKEN
    url = "https://discord.com/api/v9/users/@me/pomelo-attempt"
    try:
        async with session.post(url, json={"username": username},
                headers=get_user_headers(token), timeout=aiohttp.ClientTimeout(total=5)) as r:
            body = await r.text()
            LAST_POMELO.update({"status": r.status, "body": body[:300], "ts": time.time()})
            print(f"[DEBUG] pomelo {username} → {r.status} {body[:120]}", flush=True)

            if r.status == 200:
                STATS["checked"] += 1
                try:
                    data = json.loads(body)
                except Exception:
                    data = {}
                # Discord renvoie { taken: true/false } — vérifie les deux clés
                if data.get("taken") is True:
                    return False
                if data.get("taken") is False:
                    return True
                if data.get("available") is True:
                    return True
                if data.get("available") is False:
                    return False
                # 200 sans clé explicite → considéré comme libre
                return True

            elif r.status == 401:
                return "INVALID_TOKEN"

            elif r.status == 429:
                retry_s = float(r.headers.get("Retry-After", 3))
                try:
                    retry_s = float(json.loads(body).get("retry_after", retry_s))
                except Exception:
                    pass
                retry_s = min(retry_s, 60)
                # marque CE token (pas le rate global) pour permettre la rotation
                _mark_token_limited(token, retry_s)
                RATE["until"] = time.time() + retry_s
                print(f"[DEBUG] pomelo RATE_LIMITED — token ...{token[-6:]} cooldown {retry_s:.1f}s", flush=True)
                # si d'autres tokens sont disponibles, retente avec le suivant
                if len(_USER_TOKENS) > 1 and _retry < 1:
                    return await check_available(session, username, _retry=1)
                return "RATE_LIMITED"

            # ── 4xx : parsing du corps pour distinguer throttle / pris / ambigu ──
            elif 400 <= r.status < 500:
                raw = body.lower()
                if _RE_THROTTLED.search(raw):
                    # le compte Discord est throttlé (trop de changements de pseudo)
                    # → ce n'est PAS "pris", c'est un faux positif — on renvoie None
                    _mark_token_limited(token, 30)
                    print(f"[DEBUG] pomelo {username} → ACCOUNT_THROTTLED (token ...{token[-6:]})", flush=True)
                    if len(_USER_TOKENS) > 1 and _retry < 1:
                        return await check_available(session, username, _retry=1)
                    return "ACCOUNT_THROTTLED"
                if _RE_TAKEN.search(raw) or '"code":30006' in raw or '"code": 30006' in raw:
                    STATS["checked"] += 1
                    return False  # réellement pris
                # 4xx ambigu → inconnu plutôt que faux positif "pris"
                print(f"[DEBUG] pomelo {username} → {r.status} ambigu : {body[:120]}", flush=True)
                return None

    except Exception as ex:
        LAST_POMELO.update({"status": None, "body": f"{type(ex).__name__}: {ex}", "ts": time.time()})
        print(f"[DEBUG] pomelo exception: {ex}", flush=True)
        # retry automatique une fois sur erreur réseau transitoire
        if _retry < 1:
            await asyncio.sleep(0.6)
            return await check_available(session, username, _retry=1)
    return None


# ── CHECK VANITY ──────────────────────────────────────────────────────────────
async def check_vanity(session, code):
    url = f"https://discord.com/api/v9/invites/{code}"
    try:
        async with session.get(url, headers={"User-Agent": "Mozilla/5.0"},
                timeout=aiohttp.ClientTimeout(total=5)) as r:
            if r.status == 404:
                STATS["checked"] += 1
                return True
            elif r.status == 200:
                STATS["checked"] += 1
                return False
            elif r.status == 429:
                retry = float(r.headers.get("Retry-After", 2))
                await asyncio.sleep(retry)
                return None
    except Exception:
        pass
    return None


# ── EMBED HELPER ──────────────────────────────────────────────────────────────
def make_embed(title="", desc="", color=C["dark"], footer="meanings", description=None):
    if description is not None:
        desc = description
    e = discord.Embed(title=title, description=desc, color=color)
    e.timestamp = datetime.now(timezone.utc)
    e.set_footer(text=f"✦ meanings · {footer}")
    return e


def result_embed(found, scanned, flag, label, color, is_vanity=False):
    fmt = "discord.gg/{}" if is_vanity else "{}"
    kind = "vanity" if is_vanity else "pseudo"
    if not found:
        e = discord.Embed(
            title=f"{flag}  Aucun {kind} disponible",
            description=f"> Tous pris sur `{scanned}` vérifiés. Relance pour de nouveaux candidats.\n\n"
                        f"{SEPARATOR_DOTS}\n"
                        f"💡 *Essaie `+turbo`, `+deep` ou un thème différent.*",
            color=C["error"])
        e.timestamp = datetime.now(timezone.utc)
        e.set_footer(text=f"✦ meanings · {scanned} scannés")
        return e
    # Build rich result lines with rarity badges
    lines = []
    for p in found:
        badge = rarity_badge(len(p))
        lines.append(f"> ✅ `{fmt.format(p)}` — {badge}")
    desc = "\n".join(lines)
    # Stats bar
    rate = f"{len(found)/max(scanned,1)*100:.0f}" if scanned > 0 else "0"
    stats_line = (f"\n{SEPARATOR_DOTS}\n"
                  f"📊 `{scanned}` scannés · `{rate}%` de réussite · "
                  f"`{len(ALL_FR):,}` FR · `{len(ALL_EN):,}` EN")
    e = discord.Embed(
        title=f"{flag}  {len(found)} {kind}{'s' if len(found) > 1 else ''} disponible{'s' if len(found) > 1 else ''} !",
        description=desc + stats_line, color=color)
    e.timestamp = datetime.now(timezone.utc)
    e.set_footer(text=f"✦ meanings · scan {label}")
    return e


def token_missing_embed():
    return discord.Embed(
        title="❌  USER_TOKEN manquant",
        description=("> Le scan de pseudos nécessite la variable `USER_TOKEN`.\n"
                     "> Configure-la sur Railway → Variables."),
        color=C["error"])


# ── SCAN ENGINE ───────────────────────────────────────────────────────────────
async def _scan_engine(candidates, max_results, msg, flag, label, color,
                       check_fn, is_vanity=False, ctx=None, speed=None):
    if speed is None:
        speed = CONFIG["check_delay"]
    if not is_vanity and check_fn == check_available and not USER_TOKEN:
        try: await msg.edit(embed=token_missing_embed())
        except Exception: pass
        return [], 0
    wait = RATE["until"] - time.time()
    if not is_vanity and check_fn == check_available and wait > 0:
        try:
            await msg.edit(embed=make_embed("⏳  Limite Discord",
                f"> Checks de pseudos bloqués encore ~`{int(wait)}s`.\n> Les commandes `vanity` ne sont pas touchées.", C["warn"]))
        except Exception: pass
        return [], 0

    # ── Dedup : retire les candidats déjà vérifiés dans cette session ─────────
    # Cache vanity séparé du cache pseudo (un pseudo pris ≠ vanity prise)
    cache_key = lambda t: f"v:{t}" if is_vanity else t
    seen_this_run: set = set()
    deduped = []
    for t in candidates:
        k = cache_key(t)
        if k not in CHECKED_CACHE and t not in seen_this_run:
            deduped.append(t)
            seen_this_run.add(t)
    candidates = deduped
    # ── Shuffle (porté depuis SearchTag) : chaque scan explore un ordre ───────
    # différent, évite de retomber sur les mêmes candidats quand une limite coupe
    random.shuffle(candidates)
    # ──────────────────────────────────────────────────────────────────────────

    found = []
    checked = 0
    invalid = False
    limited = False
    sem = asyncio.Semaphore(CONFIG["parallel"])

    async def check_one(session, target):
        nonlocal checked, invalid, limited
        if invalid or limited or len(found) >= max_results:
            return
        async with sem:
            if invalid or limited or len(found) >= max_results:
                return
            await asyncio.sleep(speed)
            result = await check_fn(session, target)
            if result == "INVALID_TOKEN":
                invalid = True
                return
            if result == "RATE_LIMITED":
                limited = True
                return
            # ACCOUNT_THROTTLED (porté depuis SearchTag) : le compte Discord est
            # throttlé sur les changements de pseudo — ce n'est pas "pris", c'est
            # un faux positif. On ne cache pas le résultat et on ne le compte pas.
            if result == "ACCOUNT_THROTTLED":
                return  # skip silencieux — pas de cache, pas de compteur
            if result is None:
                return  # erreur réseau / inconnu — pas de cache non plus
            checked += 1
            # Mémorise le résultat — pris ou libre, on ne re-vérifie pas
            CHECKED_CACHE.add(cache_key(target))
            if result is True:
                found.append(target)
                STATS["found"] += 1
                if ctx:
                    LEADERBOARD[ctx.author.id] += 1
                    HISTORY[ctx.author.id].append({
                        "pseudo": target, "ts": time.time(), "available": True, "vanity": is_vanity})
                if len(found) % 3 == 0 or len(found) == 1:
                    fmt = "discord.gg/{}" if is_vanity else "{}"
                    lines = "\n".join(f"> ✅ `{fmt.format(p)}` — {rarity_badge(len(p))}" for p in found)
                    pbar = gradient_bar(checked, len(candidates), 16)
                    e = discord.Embed(
                        title=f"{flag}  {len(found)} trouvé{'s' if len(found) > 1 else ''} · scan en cours",
                        description=(f"{lines}\n\n"
                                     f"```\n{pbar}  {checked}/{len(candidates)}\n```"),
                        color=color)
                    e.timestamp = datetime.now(timezone.utc)
                    e.set_footer(text=f"✦ meanings · scan {label}")
                    try: await msg.edit(embed=e)
                    except Exception: pass

    async with aiohttp.ClientSession() as session:
        tasks = []
        for target in candidates:
            if invalid or limited or len(found) >= max_results: break
            tasks.append(asyncio.create_task(check_one(session, target)))
            if len(tasks) >= CONFIG["parallel"] * 4:
                await asyncio.gather(*tasks); tasks = []
        if tasks:
            await asyncio.gather(*tasks)

    return found[:max_results], checked


async def run_scan(ctx, word_list, label, color, flag,
                   limit=MAX_RESULTS, min_len=3, max_len=16,
                   aesthetic=False, leet=False, underscore=False, speed=None):
    if not USER_TOKEN:
        await ctx.send(embed=token_missing_embed()); return
    if speed is None: speed = CONFIG["check_delay"]
    limit = max(1, min(limit, 30))
    n = min(max(limit * 6, 30), 200)
    STATS["scans"] += 1
    msg = await ctx.send(embed=make_embed(
        description=scan_header(label) + f"\n> ⏳ Génération de `{n}` candidats...\n> {gradient_bar(0, n, 16)}",
        footer="scan en cours"))
    try:
        candidates = await build_pool_async(word_list, n, min_len, max_len, aesthetic, leet, False, underscore)
    except Exception as ex:
        print(f"[ERREUR] build_pool : {ex}", flush=True)
        await msg.edit(embed=make_embed("❌  Erreur", f"> `{ex}`", C["error"])); return
    found, checked = await _scan_engine(candidates, limit, msg, flag, label, color, check_available, False, ctx, speed)
    if not found and checked == 0:
        remaining = max(0, int(RATE["until"] - time.time()))
        desc = (f"> Rate limit Discord active — réessaie dans ~`{remaining}s`.\n> (logs `[DEBUG] pomelo` pour détails)"
                if remaining > 0 else
                _fail_desc())
        await msg.edit(embed=discord.Embed(
            title="❌  Token refusé ou limite Discord",
            description=desc,
            color=C["error"])); return
    await msg.edit(embed=result_embed(found, checked, flag, label, color))


async def run_vanity_scan(ctx, word_list, label, color, flag,
                          limit=MAX_RESULTS, min_len=3, max_len=16, speed=None,
                          preserve_order=False):
    if speed is None: speed = CONFIG["check_delay"]
    limit = max(1, min(limit, 30))
    n = min(max(limit * 6, 30), 200)
    STATS["scans"] += 1
    msg = await ctx.send(embed=make_embed(description=f"```\n⏳  Vanity — {label}...\n```", footer="scan en cours"))
    try:
        raw = await build_pool_async(word_list, n * 2, min_len, max_len, preserve_order=preserve_order)
    except Exception as ex:
        print(f"[ERREUR] build_pool : {ex}", flush=True)
        await msg.edit(embed=make_embed("❌  Erreur", f"> `{ex}`", C["error"])); return
    candidates = [c for c in raw if is_vanity_allowed(c)][:n]
    found, checked = await _scan_engine(candidates, limit, msg, flag, label, color, check_vanity, True, ctx, speed)
    await msg.edit(embed=result_embed(found, checked, flag, label, color, is_vanity=True))


# ── BOT ───────────────────────────────────────────────────────────────────────
intents = discord.Intents.default()
intents.message_content = True
bot = commands.Bot(command_prefix=PREFIX, intents=intents, help_command=None)
_watch_started = False
_access_loop_started = False
_conj_injected = False


@bot.event
async def on_ready():
    global TOTAL_CMDS, _watch_started, _access_loop_started, _conj_injected
    TOTAL_CMDS = len(bot.commands)
    print(f"[*] {bot.user} connecté — meanings v4.0 — {TOTAL_CMDS} commandes")
    if not _conj_injected:
        _conj_injected = True
        await asyncio.get_event_loop().run_in_executor(None, _conj_ready.wait)
        _inject_conjugations()
    if not _watch_started:
        _watch_started = True
        bot.loop.create_task(watch_loop())
    if not _access_loop_started:
        _access_loop_started = True
        bot.loop.create_task(access_expiry_loop())


@bot.event
async def on_command(ctx):
    STATS["commands"] += 1


@bot.event
async def on_command_error(ctx, error):
    if isinstance(error, commands.CommandNotFound):
        return
    if isinstance(error, (commands.BadArgument, commands.MissingRequiredArgument)):
        await ctx.send(embed=make_embed("⚠️  Argument invalide", f"> {error}", C["warn"])); return
    traceback.print_exception(type(error), error, error.__traceback__)


# ═══════════════════════════════════════════════════════════════════════════════
#  🔢 LONGUEUR EXACTE — len3 à len12 (aliases 3c / 3l)
# ═══════════════════════════════════════════════════════════════════════════════

def _len_cmd(exact):
    async def _inner(ctx, limit: int = MAX_RESULTS):
        if not USER_TOKEN:
            await ctx.send(embed=token_missing_embed()); return
        flag   = {3:"⚡",4:"👑",5:"🔥",6:"✨",7:"💎",8:"🌟",9:"🎯",10:"🏆",11:"📌",12:"🎪"}.get(exact, "🔢")
        color  = {3:C["og"],4:C["og"],5:C["short"],6:C["short"],7:C["mix"],8:C["mix"],
                  9:C["fr"],10:C["fr"],11:C["en"],12:C["en"]}.get(exact, C["info"])
        rarity = {3:"🔴 Extrêmement rares",4:"🟠 Très rares",5:"🟡 Rares",
                  6:"🟢 Peu communs",7:"🔵 Communs"}.get(exact, "⚪ Fréquents")
        limit_real = max(1, min(limit, 30))
        # pool beaucoup plus large — les longueurs rares (9-12) ont peu de mots-clés exacts
        n = min(max(limit_real * 20, 300), 1000)
        STATS["scans"] += 1
        msg = await ctx.send(embed=make_embed(
            description=f"```\n🔢  Scan {exact} chars exactement...\n{rarity}\n```",
            footer=f"scan {exact}C en cours"))

        def build():
            mixed = ALL_FR + ALL_EN
            # 1. mots de longueur exacte dans les dicos
            pool = list({w for w in mixed if len(w) == exact and is_valid(w)})
            seen = set(pool)

            # 2. combos a+b et b+a de longueur exacte
            short = [w for w in mixed if 2 <= len(w) <= exact - 2 and is_valid(w)]
            random.shuffle(short)
            for a, b in itertools.combinations(short[:500], 2):
                for combo in (a + b, b + a):
                    if len(combo) == exact and combo not in seen and is_valid(combo):
                        pool.append(combo)
                        seen.add(combo)
                if len(pool) >= n * 2:
                    break

            # 3. fallback alphabétique — génère des strings a-z de longueur exacte
            #    garantit un pool plein même pour len9-12 où les dicos sont creux
            if len(pool) < n:
                chars = list("abcdefghijklmnopqrstuvwxyz")
                attempts = 0
                while len(pool) < n and attempts < n * 50:
                    attempts += 1
                    candidate = "".join(random.choices(chars, k=exact))
                    if candidate not in seen and is_valid(candidate):
                        pool.append(candidate)
                        seen.add(candidate)

            random.shuffle(pool)
            return pool[:n]

        candidates = await asyncio.to_thread(build)
        found, checked = await _scan_engine(candidates, limit_real, msg, flag,
                                            f"{exact}C", color, check_available, False, ctx)
        if found:
            lines = "\n".join(f"> `{p}`" for p in found)
            e = discord.Embed(
                title=f"{flag}  {len(found)} pseudo{'s' if len(found) > 1 else ''} {exact} chars",
                description=f"> **{rarity}**\n\n{lines}", color=color)
            e.set_footer(text=f"meanings · {checked} scannés · {exact} chars exactement")
        else:
            remaining = max(0, int(RATE["until"] - time.time()))
            desc = (f"> Rate limit Discord — réessaie dans ~`{remaining}s`." if remaining > 0
                    else f"> {rarity}\n> Relance pour réessayer.")
            e = make_embed(f"{flag}  Aucun pseudo {exact}C", desc,
                           C["warn"] if remaining > 0 else C["error"],
                           f"{checked} scannés")
        await msg.edit(embed=e)
    return _inner


for _n in range(3, 13):
    _f = _len_cmd(_n)
    bot.command(name=f"len{_n}")(_f)
    bot.command(name=f"{_n}c")(_len_cmd(_n))
    bot.command(name=f"{_n}l")(_len_cmd(_n))


# ═══════════════════════════════════════════════════════════════════════════════
#  🔀 COMBOS LETTRES+CHIFFRES / CHIFFRES+LETTRES (4→8 chars)
#  +combo4   → 4 chars : lettres+chiffres mélangés (ex: ab12, x9kz)
#  +combo4l  → 4 lettres uniquement         (ex: abcd)
#  +combo4d  → 4 chiffres uniquement        (ex: 1234)
#  +combo5   → 5 chars mixtes, etc.
# ═══════════════════════════════════════════════════════════════════════════════

def _gen_combo(length: int, mode: str, n: int) -> list:
    """
    Génère n combinaisons uniques de longueur `length`.
    mode : 'alpha'  → a-z seulement
           'digit'  → 0-9 seulement
           'alnum'  → a-z + 0-9 mélangés
           'letter_num' → commence par lettres, finit par chiffres (ex: abc12)
           'num_letter' → commence par chiffres, finit par lettres (ex: 12abc)
    """
    alpha  = list("abcdefghijklmnopqrstuvwxyz")
    digit  = list("0123456789")
    alnum  = alpha + digit
    seen   = set()
    result = []
    max_tries = n * 30

    for _ in range(max_tries):
        if len(result) >= n:
            break
        if mode == "alpha":
            w = "".join(random.choices(alpha, k=length))
        elif mode == "digit":
            w = "".join(random.choices(digit, k=length))
        elif mode == "alnum":
            w = "".join(random.choices(alnum, k=length))
        elif mode == "letter_num":
            # moitié lettres | moitié chiffres  (arrondi vers lettres)
            nl = (length + 1) // 2
            nd = length - nl
            w = "".join(random.choices(alpha, k=nl)) + "".join(random.choices(digit, k=nd))
        elif mode == "num_letter":
            nd = length // 2
            nl = length - nd
            w = "".join(random.choices(digit, k=nd)) + "".join(random.choices(alpha, k=nl))
        else:
            w = "".join(random.choices(alnum, k=length))

        if w not in seen and is_valid(w):
            seen.add(w)
            result.append(w)

    return result


def _make_combo_cmd(length: int, mode: str, flag: str, label: str, color_key: str):
    async def _inner(ctx, limit: int = MAX_RESULTS):
        if not USER_TOKEN:
            await ctx.send(embed=token_missing_embed()); return
        limit_real = max(1, min(limit, 30))
        n = max(limit_real * 20, 400)
        STATS["scans"] += 1
        msg = await ctx.send(embed=make_embed(
            description=f"```\n{flag}  {label} — génération...\n```",
            footer=f"{label.lower()} scan"))
        candidates = await asyncio.to_thread(_gen_combo, length, mode, n)
        found, checked = await _scan_engine(
            candidates, limit_real, msg, flag, label, C[color_key], check_available, False, ctx)
        if not found and checked == 0:
            remaining = max(0, int(RATE["until"] - time.time()))
            desc = (f"> Rate limit — réessaie dans ~`{remaining}s`." if remaining > 0
                    else _fail_desc())
            await msg.edit(embed=discord.Embed(
                title="❌  Token refusé ou limite Discord", description=desc, color=C["error"]))
            return
        if found:
            lines = "\n".join(f"> `{p}`" for p in found)
            e = discord.Embed(
                title=f"{flag}  {len(found)} pseudo{'s' if len(found)>1 else ''} · {label}",
                description=lines, color=C[color_key])
            e.set_footer(text=f"meanings · {checked} scannés · {length} chars exactement")
        else:
            e = make_embed(f"{flag}  Aucun pseudo {label}",
                           f"> Relance pour réessayer.", C["error"], f"{checked} scannés")
        await msg.edit(embed=e)
    _inner.__doc__ = f"Scan {label}. Usage: +{label.lower().replace(' ','')} [nombre]"
    return _inner


# Tableau : (longueur, mode, flag, label, couleur)
_COMBO_CMDS = []
for _cl in range(4, 9):   # 4 → 8 chars
    _COMBO_CMDS += [
        (f"combo{_cl}",   _cl, "alnum",       "🔀", f"COMBO{_cl}",   "og"),
        (f"combo{_cl}l",  _cl, "alpha",        "🔡", f"COMBO{_cl}L",  "mix"),
        (f"combo{_cl}d",  _cl, "digit",        "🔢", f"COMBO{_cl}D",  "fr"),
        (f"combo{_cl}ln", _cl, "letter_num",   "🔣", f"COMBO{_cl}LN", "cyber"),
        (f"combo{_cl}nl", _cl, "num_letter",   "🔣", f"COMBO{_cl}NL", "cyber"),
    ]

for _cmd_name, _cl, _mode, _flag, _label, _col in _COMBO_CMDS:
    bot.command(name=_cmd_name)(_make_combo_cmd(_cl, _mode, _flag, _label, _col))


# ═══════════════════════════════════════════════════════════════════════════════
#  🗺️  COMBO SWEEP EXHAUSTIF — même logique que +4cfull / +5cfull
#
#  Charsets par mode (identiques à _gen_combo) :
#    alnum      → a-z + 0-9  (36 chars)
#    alpha      → a-z         (26 chars)
#    digit      → 0-9         (10 chars)
#    letter_num → a-z puis 0-9 (sweep sur moitiés fixes)
#    num_letter → 0-9 puis a-z
#
#  Commandes générées pour len 4 → 8 :
#    +combo4full  / +combo4reset   (alnum)
#    +combo4lful  / +combo4lreset  (alpha)
#    +combo4dful  / +combo4dreset  (digit)
#    +combo4lnful / +combo4lnreset (letter_num)
#    +combo4nlful / +combo4nlreset (num_letter)
#    … idem pour 5, 6, 7, 8
#
#  Usage : +comboXfull [nombre] | +comboXfull reset
# ═══════════════════════════════════════════════════════════════════════════════

# ── Charsets par mode ─────────────────────────────────────────────────────────
_CS = {
    "alnum":      _CHARS_ALPHA + _CHARS_DIGIT,   # 36
    "alpha":      _CHARS_ALPHA,                   # 26
    "digit":      _CHARS_DIGIT,                   # 10
    # letter_num et num_letter : sweep sur charset complet alnum,
    # on filtre à la génération pour garder la structure L…D ou D…L
    "letter_num": _CHARS_ALPHA + _CHARS_DIGIT,   # 36 — filtré post-génération
    "num_letter": _CHARS_ALPHA + _CHARS_DIGIT,   # 36 — filtré post-génération
}

# ── États d'offset : un dict par (length, mode) ───────────────────────────────
_COMBO_SWEEP_STATE: dict = {}   # clé = (length, mode) → {"offset": int, "total": int}

def _combo_sweep_total(length: int, mode: str) -> int:
    """Nombre brut de combos pour ce (length, mode) avant filtrage."""
    return len(_CS[mode]) ** length

for _cl in range(4, 9):
    for _mode in ("alnum", "alpha", "digit", "letter_num", "num_letter"):
        _COMBO_SWEEP_STATE[(_cl, _mode)] = {
            "offset": 0,
            "total":  _combo_sweep_total(_cl, _mode),
        }


def _combo_valid_chunk(offset: int, size: int, length: int, mode: str) -> tuple:
    """
    Génère un chunk déterministe de combos pour (length, mode).
    Pour letter_num  : moitié gauche = lettres, moitié droite = chiffres.
    Pour num_letter  : moitié gauche = chiffres, moitié droite = lettres.
    Retourne (words, raw_indices) — même contrat que _gen_valid_chunk.
    """
    cs   = _CS[mode]
    base = len(cs)
    cap  = base ** length
    words, idxs = [], []

    for i in range(offset, min(offset + size, cap)):
        # décode l'index → combo sur le charset complet
        tmp, combo = i, []
        for _ in range(length):
            combo.append(cs[tmp % base])
            tmp //= base
        w = "".join(reversed(combo))

        # filtre ".." (ne concerne que alnum qui inclut parfois "_." — ici non,
        # mais on garde la garde pour cohérence)
        if ".." in w:
            continue

        # filtre structurel pour letter_num / num_letter
        if mode == "letter_num":
            nl = (length + 1) // 2          # nb de chars lettres (côté gauche)
            if not (all(c in _CHARS_ALPHA for c in w[:nl]) and
                    all(c in _CHARS_DIGIT for c in w[nl:])):
                continue
        elif mode == "num_letter":
            nd = length // 2                # nb de chars chiffres (côté gauche)
            if not (all(c in _CHARS_DIGIT for c in w[:nd]) and
                    all(c in _CHARS_ALPHA for c in w[nd:])):
                continue

        if is_valid(w):
            words.append(w)
            idxs.append(i)

    return words, idxs


async def _run_combo_sweep(ctx, length: int, mode: str,
                           cmd_name: str, flag: str, label: str, color_key: str,
                           arg=None):
    state = _COMBO_SWEEP_STATE[(length, mode)]
    total = state["total"]

    # reset
    if arg and arg.lower() == "reset":
        state["offset"] = 0
        await ctx.send(embed=make_embed(
            f"✅  {label} reset",
            f"> Sweep remis à zéro. `+{cmd_name}` reprend depuis le début.",
            C["check"]))
        return

    # parse limit
    try:
        limit = int(arg) if arg else CONFIG["max_results"]
    except ValueError:
        await ctx.send(embed=make_embed("⚠️  Argument invalide",
            f"> Utilise `+{cmd_name} [nombre]` ou `+{cmd_name} reset`.", C["warn"]))
        return

    if not USER_TOKEN:
        await ctx.send(embed=token_missing_embed()); return
    limit = max(1, min(limit, 30))

    offset = state["offset"]
    if offset >= total:
        await ctx.send(embed=make_embed("✅  Sweep terminé",
            f"> Toutes les `{total:,}` combos `{label}` ont été parcourues.\n"
            f"> `+{cmd_name} reset` pour recommencer.", C["check"]))
        return

    candidates, idxs = await asyncio.to_thread(
        _combo_valid_chunk, offset, SWEEP_CHUNK, length, mode)

    if not candidates:
        state["offset"] = min(total, offset + SWEEP_CHUNK)
        await ctx.send(embed=make_embed("⏭️  Tranche ignorée",
            "> Aucune combo valide dans cette tranche, relance.", C["warn"]))
        return

    STATS["scans"] += 1
    pct = offset / total * 100
    msg = await ctx.send(embed=make_embed(
        description=f"```\n{flag}  {label} SWEEP — {offset:,}/{total:,} ({pct:.4f}%)...\n```",
        footer=f"{cmd_name} sweep"))

    found, checked = await _scan_engine(
        candidates, limit, msg, flag, f"{label} SWEEP", C[color_key],
        check_available, False, ctx)

    if not found and checked == 0:
        remaining = max(0, int(RATE["until"] - time.time()))
        desc = (f"> Rate limit — réessaie dans ~`{remaining}s`." if remaining > 0
                else _fail_desc())
        await msg.edit(embed=discord.Embed(
            title="❌  Token refusé ou limite Discord", description=desc, color=C["error"]))
        return

    # avance l'offset exactement sur ce qui a été vérifié
    state["offset"] = (idxs[min(checked, len(idxs)) - 1] + 1) if checked else offset
    new_pct = state["offset"] / total * 100

    e = result_embed(found, checked, flag, f"{label} SWEEP", C[color_key])
    e.set_footer(text=(f"meanings · sweep {state['offset']:,}/{total:,} "
                       f"({new_pct:.4f}%) — +{cmd_name} pour continuer"))
    await msg.edit(embed=e)


def _make_combo_sweep_cmds(length: int, mode: str,
                            cmd_base: str, flag: str, label: str, color_key: str):
    """
    Enregistre deux commandes :
      +{cmd_base}ful   → sweep + accept [nombre] et 'reset'
      +{cmd_base}reset → raccourci reset
    (on utilise 'ful' au lieu de 'full' pour éviter conflit avec +4cfull existant)
    """
    full_name  = f"{cmd_base}ful"
    reset_name = f"{cmd_base}reset"

    async def _full(ctx, arg: str = None):
        await _run_combo_sweep(ctx, length, mode, full_name, flag, label, color_key, arg)

    async def _reset(ctx):
        await _run_combo_sweep(ctx, length, mode, full_name, flag, label, color_key, "reset")

    _full.__doc__  = (f"Sweep exhaustif {label} ({length} chars, mode {mode}). "
                      f"Usage: +{full_name} [nombre] | +{full_name} reset")
    _reset.__doc__ = f"Reset sweep {label}."
    bot.command(name=full_name)(_full)
    bot.command(name=reset_name)(_reset)


# ── Tableau des sweeps combo ───────────────────────────────────────────────────
# (cmd_base, length, mode, flag, label, color)
_COMBO_SWEEP_TABLE = []
_MODE_META = {
    #  mode         flag   suffix  color
    "alnum":      ("🔀", "",    "og"),
    "alpha":      ("🔡", "l",   "mix"),
    "digit":      ("🔢", "d",   "fr"),
    "letter_num": ("🔣", "ln",  "cyber"),
    "num_letter": ("🔣", "nl",  "cyber"),
}
for _cl in range(4, 9):
    for _mode, (_flag, _suf, _col) in _MODE_META.items():
        _cmd_base = f"{_cl}{_suf}"          # ex: 4, 4l, 4d, 4ln, 4nl
        _label    = f"{_cl}{_suf.upper()}"  # ex: 4, 4L, 4D, 4LN, 4NL
        _COMBO_SWEEP_TABLE.append((_cl, _mode, _cmd_base, _flag, _label, _col))

for _cl, _mode, _cmd_base, _flag, _label, _col in _COMBO_SWEEP_TABLE:
    _make_combo_sweep_cmds(_cl, _mode, _cmd_base, _flag, _label, _col)


# ═══════════════════════════════════════════════════════════════════════════════
#  🇫🇷 🇬🇧 🌐 SCANS PAR DICTIONNAIRE (nom, source, label, couleur, flag, options)
# ═══════════════════════════════════════════════════════════════════════════════

def _fr_mix():
    return random.sample(ALL_FR, min(300, len(ALL_FR))) + random.sample(ALL_EN, min(300, len(ALL_EN)))


_DICT_SCANS = [
    ("meaningfr",  lambda: ALL_FR, "FR", "fr", "🇫🇷", {}),
    ("meaningfr2", lambda: random.sample(ALL_FR, min(500, len(ALL_FR))), "FR²", "fr", "🇫🇷", {}),
    ("frshort",    lambda: ALL_FR, "FR SHORT", "short", "⚡🇫🇷", {"min_len": 3, "max_len": 5}),
    ("frlong",     lambda: ALL_FR, "FR LONG", "fr", "📏🇫🇷", {"min_len": 8, "max_len": 16}),
    ("fraesthetic",lambda: ALL_FR, "FR AESTHETIC", "aesthetic", "✨🇫🇷", {"aesthetic": True}),
    ("frleet",     lambda: ALL_FR, "FR L33T", "cyber", "💻🇫🇷", {"leet": True}),
    ("meaningen",  lambda: ALL_EN, "EN", "en", "🇬🇧", {}),
    ("meaningen2", lambda: random.sample(ALL_EN, min(500, len(ALL_EN))), "EN²", "en", "🇬🇧", {}),
    ("enshort",    lambda: ALL_EN, "EN SHORT", "short", "⚡🇬🇧", {"min_len": 3, "max_len": 5}),
    ("enlong",     lambda: ALL_EN, "EN LONG", "en", "📏🇬🇧", {"min_len": 8, "max_len": 16}),
    ("enaesthetic",lambda: ALL_EN, "EN AESTHETIC", "aesthetic", "✨🇬🇧", {"aesthetic": True}),
    ("enleet",     lambda: ALL_EN, "EN L33T", "cyber", "💻🇬🇧", {"leet": True}),
    ("meaningmix", _fr_mix, "MIX", "mix", "🌐", {}),
    ("short",      lambda: ALL_FR + ALL_EN, "SHORT", "short", "⚡", {"min_len": 3, "max_len": 5}),
    ("medium",     lambda: ALL_FR + ALL_EN, "MEDIUM", "mix", "📐", {"min_len": 5, "max_len": 8}),
    ("long",       lambda: ALL_FR + ALL_EN, "LONG", "fr", "📏", {"min_len": 8, "max_len": 16}),
    ("og",         lambda: [w for w in ALL_FR + ALL_EN if re.match(r'^[a-z]{4,6}$', w)], "OG", "og", "👑", {"min_len": 4, "max_len": 6}),
    ("og3",        lambda: [w for w in ALL_FR + ALL_EN if len(w) == 3], "OG3", "og", "👑⚡", {"min_len": 3, "max_len": 3}),
    ("aesthetic",  lambda: ALL_FR + ALL_EN, "AESTHETIC", "aesthetic", "✨", {"aesthetic": True}),
    ("leet",       lambda: ALL_FR + ALL_EN, "L33T", "cyber", "💻", {"leet": True}),
    ("underscore", lambda: ALL_FR + ALL_EN, "UNDERSCORE", "mix", "〰️", {"underscore": True}),
    ("turbo",      lambda: ALL_FR + ALL_EN, "TURBO", "neon", "⚡⚡", {"speed": 0.1}),
    ("snail",      lambda: ALL_FR + ALL_EN, "SNAIL", "stats", "🐌", {"speed": 1.0}),
    ("hyper",      lambda: ALL_FR + ALL_EN, "HYPER", "neon", "🚀", {"speed": 0.15}),
    ("flash",      lambda: ALL_FR + ALL_EN, "FLASH", "og", "⚡", {"speed": 0.2}),
    ("rapid",      lambda: ALL_FR + ALL_EN, "RAPID", "check", "🏃", {"speed": 0.25}),
    ("crawl",      lambda: ALL_FR + ALL_EN, "CRAWL", "stats", "🐢", {"speed": 2.0}),
    ("checkrare",  lambda: ALL_FR + ALL_EN, "RARE", "og", "💎", {"min_len": 3, "max_len": 5}),
    # multilingues
    ("meaningde", lambda: LANGS["de"], "DE", "mix", "🇩🇪", {}),
    ("meaninges", lambda: LANGS["es"], "ES", "fr", "🇪🇸", {}),
    ("meaningit", lambda: LANGS["it"], "IT", "en", "🇮🇹", {}),
    ("meaningpt", lambda: LANGS["pt"], "PT", "nature", "🇵🇹", {}),
    ("meaningnl", lambda: LANGS["nl"], "NL", "ocean", "🇳🇱", {}),
    ("meaningpl", lambda: LANGS["pl"], "PL", "cyber", "🇵🇱", {}),
    ("meaningsv", lambda: LANGS["sv"], "SV", "ice", "🇸🇪", {}),
    ("meaningno", lambda: LANGS["no"], "NO", "viking", "🇳🇴", {}),
    ("meaningjp", lambda: LANGS["jp"], "JP", "samurai", "🇯🇵", {}),
    ("meaningko", lambda: LANGS["ko"], "KO", "neon", "🇰🇷", {}),
    ("meaningar", lambda: LANGS["ar"], "AR", "desert", "🇸🇦", {}),
    ("meaningru", lambda: LANGS["ru"], "RU", "ice", "🇷🇺", {}),
    # identités
    ("streamer", lambda: ["live","stream","clip","highlight","vod","chat","sub","raid","hype","train",
        "pog","lul","kek","omegalul","trihard","pepehands","pepelaugh","sadge","catjam",
        "copium","hopium","monkas","pepega","widepeepo","booba","nodders","nodge"], "STREAMER", "neon", "📺", {}),
    ("artist", lambda: ["canvas","brush","stroke","palette","sketch","draft","ink","line","curve","shape",
        "color","hue","tone","shade","tint","pigment","dye","stain","wash","blot",
        "abstract","surreal","realist","impressionist","expressionist","minimalist","maximalist"], "ARTIST", "color", "🎨", {}),
    ("hacker", lambda: THEMES["cyber"], "HACKER", "cyber", "👾", {}),
    ("developer", lambda: ["code","hack","debug","compile","deploy","push","pull","merge","fork","clone",
        "commit","branch","patch","hotfix","refactor","rebase","stash","diff","blame","grep",
        "sudo","chmod","bash","shell","script","kernel","daemon","thread","stack","heap"], "DEVELOPER", "cyber", "💻", {}),
    ("designer", lambda: ["pixel","vector","raster","gradient","blend","layer","mask","clip","path","anchor",
        "bezier","curve","font","serif","sans","mono","kerning","tracking","leading","weight",
        "grid","column","gutter","margin","padding","whitespace","contrast","ratio","scale","rhythm"], "DESIGNER", "aesthetic", "✏️", {}),
    ("creator", lambda: THEMES["brandable"], "CREATOR", "og", "✨", {}),
]


def _dict_cmd(src, label, color, flag, opts):
    async def _inner(ctx, limit: int = MAX_RESULTS):
        await run_scan(ctx, src(), label, C[color], flag, limit, **opts)
    return _inner


for _name, _src, _label, _color, _flag, _opts in _DICT_SCANS:
    bot.command(name=_name)(_dict_cmd(_src, _label, _color, _flag, _opts))


# ── Scans à taille de pool fixe ───────────────────────────────────────────────

def _sized_cmd(size, flag, label, color, speed=None):
    async def _inner(ctx, limit: int = MAX_RESULTS):
        if not USER_TOKEN:
            await ctx.send(embed=token_missing_embed()); return
        limit = max(1, min(limit, 30))
        STATS["scans"] += 1
        msg = await ctx.send(embed=make_embed(description=f"```\n{flag}  {label} — {size} candidats...\n```", footer=label.lower()))
        candidates = await build_pool_async(ALL_FR + ALL_EN, size, 3, 16)
        found, checked = await _scan_engine(candidates, limit, msg, flag, label, C[color], check_available, False, ctx, speed)
        await msg.edit(embed=result_embed(found, checked, flag, label, C[color]))
    return _inner


for _name, _size, _flag, _label, _color, _speed in [
    ("deep", 200, "🔬", "DEEP", "mix", None),
    ("burst", 50, "💥", "BURST", "neon", 0.1),
    ("mega", 300, "💪", "MEGA", "neon", None),
    ("ultra", 400, "⚡", "ULTRA", "og", None),
    ("blitz", 100, "⚡⚡", "BLITZ", "neon", 0.05),
]:
    bot.command(name=_name)(_sized_cmd(_size, _flag, _label, _color, _speed))


# ═══════════════════════════════════════════════════════════════════════════════
#  🔢 SCANS 4 CHARS — lettres + chiffres (a-z, 0-9) → 36^4 = 1 679 616 combos
# ═══════════════════════════════════════════════════════════════════════════════


def _gen_4c_random(n: int, charset=None) -> list:
    """Génère n combinaisons 4-chars aléatoires sans répétition (charset=alnum par défaut)."""
    cs = charset or _CHARS_ALNUM
    seen = set()
    result = []
    max_tries = n * 20
    for _ in range(max_tries):
        if len(result) >= n:
            break
        combo = "".join(random.choices(cs, k=4))
        if combo not in seen:
            seen.add(combo)
            result.append(combo)
    return result


def _gen_4c_chunk(offset: int, size: int, charset=None) -> list:
    """Retourne un slice déterministe de toutes les combos 4-chars (pour sweep exhaustif)."""
    cs = charset or _CHARS_ALNUM
    base = len(cs)
    result = []
    for i in range(offset, min(offset + size, base ** 4)):
        tmp, combo = i, []
        for _ in range(4):
            combo.append(cs[tmp % base])
            tmp //= base
        result.append("".join(reversed(combo)))
    return result


@bot.command(name="4calnum")
async def cmd_4c(ctx, limit: int = MAX_RESULTS):
    """Scan aléatoire de pseudos 4 chars (a-z + 0-9). Usage: +4calnum [nombre]"""
    if not USER_TOKEN:
        await ctx.send(embed=token_missing_embed()); return
    limit = max(1, min(limit, 30))
    STATS["scans"] += 1
    n_candidates = max(limit * 10, 200)
    candidates = _gen_4c_random(n_candidates)
    msg = await ctx.send(embed=make_embed(
        description=f"```\n🔢  4C RANDOM — {n_candidates} candidats...\n```",
        footer="4c scan"))
    found, checked = await _scan_engine(
        candidates, limit, msg, "🔢", "4C RANDOM", C["og"], check_available, False, ctx)
    if not found and checked == 0:
        remaining = max(0, int(RATE["until"] - time.time()))
        desc = (f"> Rate limit — réessaie dans ~`{remaining}s`." if remaining > 0
                else _fail_desc())
        await msg.edit(embed=discord.Embed(title="❌  Token refusé ou limite Discord",
                                           description=desc, color=C["error"]))
        return
    await msg.edit(embed=result_embed(found, checked, "🔢", "4C RANDOM", C["og"]))


@bot.command(name="4cletters")
async def cmd_4cletters(ctx, limit: int = MAX_RESULTS):
    """Scan aléatoire 4 chars lettres seulement (a-z). Usage: +4cletters [nombre]"""
    if not USER_TOKEN:
        await ctx.send(embed=token_missing_embed()); return
    limit = max(1, min(limit, 30))
    STATS["scans"] += 1
    candidates = _gen_4c_random(max(limit * 10, 200), _CHARS_ALPHA)
    msg = await ctx.send(embed=make_embed(
        description="```\n🔡  4C LETTERS — scan...\n```", footer="4cletters"))
    found, checked = await _scan_engine(
        candidates, limit, msg, "🔡", "4C LETTERS", C["og"], check_available, False, ctx)
    if not found and checked == 0:
        remaining = max(0, int(RATE["until"] - time.time()))
        desc = (f"> Rate limit — réessaie dans ~`{remaining}s`." if remaining > 0
                else _fail_desc())
        await msg.edit(embed=discord.Embed(title="❌  Token refusé ou limite Discord",
                                           description=desc, color=C["error"]))
        return
    await msg.edit(embed=result_embed(found, checked, "🔡", "4C LETTERS", C["og"]))


@bot.command(name="4cdigits")
async def cmd_4cdigits(ctx, limit: int = MAX_RESULTS):
    """Scan aléatoire 4 chars chiffres seulement (0-9). Usage: +4cdigits [nombre]"""
    if not USER_TOKEN:
        await ctx.send(embed=token_missing_embed()); return
    limit = max(1, min(limit, 30))
    STATS["scans"] += 1
    candidates = _gen_4c_random(max(limit * 10, 200), _CHARS_DIGIT)
    msg = await ctx.send(embed=make_embed(
        description="```\n🔢  4C DIGITS — scan...\n```", footer="4cdigits"))
    found, checked = await _scan_engine(
        candidates, limit, msg, "🔢", "4C DIGITS", C["og"], check_available, False, ctx)
    if not found and checked == 0:
        remaining = max(0, int(RATE["until"] - time.time()))
        desc = (f"> Rate limit — réessaie dans ~`{remaining}s`." if remaining > 0
                else _fail_desc())
        await msg.edit(embed=discord.Embed(title="❌  Token refusé ou limite Discord",
                                           description=desc, color=C["error"]))
        return
    await msg.edit(embed=result_embed(found, checked, "🔢", "4C DIGITS", C["og"]))


# ── SWEEPS EXHAUSTIFS (4, 5, 6 caractères — a-z + 0-9) ───────────────────────
# 4C : 38^4 = 2 085 136 (a-z 0-9 _ .) · 5C : 36^5 = 60 466 176 · 6C : 36^6 = 2 176 782 336
# Les combos sont générées à la volée à partir d'un offset (aucune liste géante en RAM).
SWEEP_CHUNK  = 1000   # combos testées par commande
SWEEP_LENGTHS = (4, 5, 6)
# Alphabet complet autorisé par Discord pour un pseudo : a-z, 0-9, "_" et "."
# (règle Discord : pas deux "." consécutifs → ces combos sont ignorées automatiquement)
_CHARS_FULL = _CHARS_ALNUM + ["_", "."]          # 38 chars → 38^4 = 2 085 136 combos brutes
SWEEP_CHARSETS = {4: _CHARS_FULL, 5: _CHARS_ALNUM, 6: _CHARS_ALNUM}
_SWEEP_STATE = {n: {"offset": 0, "total": len(SWEEP_CHARSETS[n]) ** n} for n in SWEEP_LENGTHS}
_4C_SWEEP_STATE = _SWEEP_STATE[4]  # compat


def _gen_chunk(offset: int, size: int, length: int, charset=None) -> list:
    """Slice déterministe de toutes les combos de `length` chars (ordre aaaa, aaab, ...)."""
    cs = charset or _CHARS_ALNUM
    base = len(cs)
    result = []
    for i in range(offset, min(offset + size, base ** length)):
        tmp, combo = i, []
        for _ in range(length):
            combo.append(cs[tmp % base])
            tmp //= base
        result.append("".join(reversed(combo)))
    return result


def _gen_valid_chunk(offset: int, size: int, length: int, charset) -> tuple:
    """Comme _gen_chunk mais ignore les pseudos invalides (".." consécutifs).
    Retourne (mots, index_bruts) pour pouvoir avancer le pointeur exactement."""
    words, idxs = [], []
    base = len(charset)
    for i in range(offset, min(offset + size, base ** length)):
        tmp, combo = i, []
        for _ in range(length):
            combo.append(charset[tmp % base])
            tmp //= base
        w = "".join(reversed(combo))
        if ".." in w:
            continue
        words.append(w); idxs.append(i)
    return words, idxs


def _sweep_word(offset: int, length: int) -> str:
    cs = SWEEP_CHARSETS[length]
    if offset >= len(cs) ** length:
        return "-"
    words, _ = _gen_valid_chunk(offset, 50, length, cs)
    return words[0] if words else "-"


async def _run_sweep(ctx, length: int, arg=None):
    state = _SWEEP_STATE[length]
    total = state["total"]

    # +Ncfull reset
    if arg and arg.lower() == "reset":
        state["offset"] = 0
        await ctx.send(embed=make_embed(f"✅  {length}C reset",
            f"> Sweep remis à zéro. `+{length}cfull` reprend depuis `{'a' * length}`.", C["check"]))
        return

    # +Ncfull [nombre]
    try:
        limit = int(arg) if arg else CONFIG["max_results"]
    except ValueError:
        await ctx.send(embed=make_embed("⚠️  Argument invalide",
            f"> Utilise `+{length}cfull [nombre]` ou `+{length}cfull reset`.", C["warn"]))
        return

    if not USER_TOKEN:
        await ctx.send(embed=token_missing_embed()); return
    limit = max(1, min(limit, 30))

    offset = state["offset"]
    if offset >= total:
        await ctx.send(embed=make_embed("✅  Sweep terminé",
            f"> Toutes les `{total:,}` combos ont été parcourues.\n> Utilise `+{length}cfull reset` pour recommencer.",
            C["check"]))
        return

    candidates, idxs = _gen_valid_chunk(offset, SWEEP_CHUNK, length, SWEEP_CHARSETS[length])
    if not candidates:   # tranche entièrement invalide : on la saute
        state["offset"] = min(total, offset + SWEEP_CHUNK)
        await ctx.send(embed=make_embed("⏭️  Tranche ignorée",
            "> Aucune combinaison valide dans cette tranche, relance la commande.", C["warn"]))
        return
    STATS["scans"] += 1
    pct = offset / total * 100
    msg = await ctx.send(embed=make_embed(
        description=f"```\n🗺️  {length}C FULL — offset {offset:,}/{total:,} ({pct:.4f}%)...\n```",
        footer=f"{length}cfull sweep"))
    found, checked = await _scan_engine(
        candidates, limit, msg, "🗺️", f"{length}C FULL", C["og"], check_available, False, ctx)

    if not found and checked == 0:
        remaining = max(0, int(RATE["until"] - time.time()))
        desc = (f"> Rate limit — réessaie dans ~`{remaining}s`." if remaining > 0
                else _fail_desc())
        await msg.edit(embed=discord.Embed(title="❌  Token refusé ou limite Discord",
                                           description=desc, color=C["error"]))
        return

    # On n'avance que de ce qui a réellement été vérifié (plus de saut à la fin).
    state["offset"] = (idxs[min(checked, len(idxs)) - 1] + 1) if checked else offset
    new_pct = state["offset"] / total * 100
    e = result_embed(found, checked, "🗺️", f"{length}C FULL", C["og"])
    e.set_footer(text=f"meanings · sweep {state['offset']:,}/{total:,} ({new_pct:.4f}%) — +{length}cfull pour continuer")
    await msg.edit(embed=e)


def _make_sweep_cmds(length: int):
    async def _full(ctx, arg: str = None):
        await _run_sweep(ctx, length, arg)

    async def _reset(ctx):
        await _run_sweep(ctx, length, "reset")

    _full.__doc__ = f"Sweep exhaustif {length}C (toutes combos valides). Usage: +{length}cfull [nombre] | +{length}cfull reset"
    _reset.__doc__ = f"Remet le sweep {length}C à zéro."
    bot.command(name=f"{length}cfull")(_full)
    bot.command(name=f"{length}creset")(_reset)


for _n in SWEEP_LENGTHS:
    _make_sweep_cmds(_n)


# ── SWEEP UNIQUE 2 → 6 CARACTÈRES (alphabet complet, ~3,09 milliards) ───────────
ALL_LENGTHS = (2, 3, 4, 5, 6)
_ALL_SIZES  = [len(_CHARS_FULL) ** n for n in ALL_LENGTHS]
_ALL_STATE  = {"offset": 0, "total": sum(_ALL_SIZES)}   # 3 092 313 004 combos brutes


def _all_locate(offset: int):
    """offset global → (longueur, offset local, début global de cette longueur)."""
    base = 0
    for n, size in zip(ALL_LENGTHS, _ALL_SIZES):
        if offset < base + size:
            return n, offset - base, base
        base += size
    return None, 0, base


async def _run_allsweep(ctx, arg=None):
    total = _ALL_STATE["total"]

    if arg and arg.lower() == "reset":
        _ALL_STATE["offset"] = 0
        await ctx.send(embed=make_embed("✅  ALL reset",
            "> Sweep remis à zéro. `+allfull` reprend depuis `aa`.", C["check"]))
        return

    try:
        limit = int(arg) if arg else CONFIG["max_results"]
    except ValueError:
        await ctx.send(embed=make_embed("⚠️  Argument invalide",
            "> Utilise `+allfull [nombre]` ou `+allfull reset`.", C["warn"]))
        return

    if not USER_TOKEN:
        await ctx.send(embed=token_missing_embed()); return
    limit = max(1, min(limit, 30))

    offset = _ALL_STATE["offset"]
    length, local, base = _all_locate(offset)
    if length is None:
        await ctx.send(embed=make_embed("✅  Sweep terminé",
            f"> Toutes les `{total:,}` combos ont été parcourues.\n> Utilise `+allfull reset` pour recommencer.",
            C["check"]))
        return

    # une tranche ne chevauche jamais deux longueurs différentes
    size = min(SWEEP_CHUNK, len(_CHARS_FULL) ** length - local)
    candidates, idxs = _gen_valid_chunk(local, size, length, _CHARS_FULL)
    if not candidates:
        _ALL_STATE["offset"] = offset + size
        await ctx.send(embed=make_embed("⏭️  Tranche ignorée",
            "> Aucune combinaison valide dans cette tranche, relance la commande.", C["warn"]))
        return

    STATS["scans"] += 1
    pct = offset / total * 100
    msg = await ctx.send(embed=make_embed(
        description=f"```\n🗺️  ALL FULL — {length} chars — offset {offset:,}/{total:,} ({pct:.5f}%)...\n```",
        footer="allfull sweep"))
    found, checked = await _scan_engine(
        candidates, limit, msg, "🗺️", "ALL FULL", C["og"], check_available, False, ctx)

    if not found and checked == 0:
        remaining = max(0, int(RATE["until"] - time.time()))
        desc = (f"> Rate limit — réessaie dans ~`{remaining}s`." if remaining > 0
                else _fail_desc())
        await msg.edit(embed=discord.Embed(title="❌  Token refusé ou limite Discord",
                                           description=desc, color=C["error"]))
        return

    if checked:
        _ALL_STATE["offset"] = base + idxs[min(checked, len(idxs)) - 1] + 1
    new_off = _ALL_STATE["offset"]
    e = result_embed(found, checked, "🗺️", "ALL FULL", C["og"])
    e.set_footer(text=f"meanings · sweep {new_off:,}/{total:,} ({new_off / total * 100:.5f}%) — +allfull pour continuer")
    await msg.edit(embed=e)


@bot.command(name="allfull", aliases=["megafull"])
async def cmd_allfull(ctx, arg: str = None):
    """Sweep unique 2→6 caractères (a-z 0-9 _ .) ~3,09 milliards. Usage: +allfull [nombre] | +allfull reset"""
    await _run_allsweep(ctx, arg)


@bot.command(name="allreset")
async def cmd_allreset(ctx):
    """Remet le sweep +allfull à zéro."""
    await _run_allsweep(ctx, "reset")


@bot.command(name="sweepstatus", aliases=["4cstatus", "5cstatus", "6cstatus"])
async def cmd_sweepstatus(ctx):
    """Progression des sweeps exhaustifs 4C / 5C / 6C."""
    e = discord.Embed(
        title="🗺️  Sweeps — Statut",
        description=f"```ansi\n\u001b[1;36m{'═' * 28}\n   PROGRESSION SWEEPS\n{'═' * 28}\u001b[0m\n```",
        color=C["og"])
    for n in SWEEP_LENGTHS:
        st = _SWEEP_STATE[n]
        pct = st["offset"] / st["total"] * 100
        bar = gradient_bar(st["offset"], st["total"], 12)
        e.add_field(name=f"{'💎' if n <= 3 else '🔶' if n <= 4 else '🔷'}  {n} caractères",
                    value=f"{bar}\n`{st['offset']:,}` / `{st['total']:,}` ({pct:.4f}%)\nProchain : `{_sweep_word(st['offset'], n)}`",
                    inline=False)
    off, tot = _ALL_STATE["offset"], _ALL_STATE["total"]
    ln, _, _ = _all_locate(off)
    all_bar = gradient_bar(off, tot, 12)
    e.add_field(name="🌐  ALL (2 à 6 caractères)",
                value=f"{all_bar}\n`{off:,}` / `{tot:,}` ({off / tot * 100:.5f}%)\nLongueur en cours : `{ln or '-'}`",
                inline=False)
    e.timestamp = datetime.now(timezone.utc)
    e.set_footer(text="✦ meanings · sweepstatus")
    await ctx.send(embed=e)


@bot.command(name="lucky")
async def cmd_lucky(ctx):
    if not USER_TOKEN:
        await ctx.send(embed=token_missing_embed()); return
    candidates = await build_pool_async(ALL_FR + ALL_EN, 30, 3, 10)
    msg = await ctx.send(embed=make_embed(description="```\n🍀  Lucky search...\n```", footer="lucky"))
    async with aiohttp.ClientSession() as session:
        for t in candidates:
            r = await check_available(session, t)
            if r in ("INVALID_TOKEN", "RATE_LIMITED"): break
            if r is True:
                await msg.edit(embed=discord.Embed(title="🍀  Lucky !", description=f"> `{t}` est libre !", color=C["lucky"]))
                return
            await asyncio.sleep(CHECK_DELAY)
    await msg.edit(embed=make_embed("🍀  Pas de chance", "Relance.", C["error"], "lucky"))


@bot.command(name="luckyvanity")
async def cmd_luckyvanity(ctx):
    raw = await build_pool_async(ALL_FR + ALL_EN, 50, 3, 10)
    candidates = [c for c in raw if is_vanity_allowed(c)]
    msg = await ctx.send(embed=make_embed(description="```\n🍀  Lucky vanity...\n```", footer="lucky vanity"))
    async with aiohttp.ClientSession() as session:
        for t in candidates:
            if await check_vanity(session, t) is True:
                await msg.edit(embed=discord.Embed(title="🍀  Lucky vanity !", description=f"> `discord.gg/{t}` libre !", color=C["lucky"]))
                return
            await asyncio.sleep(CHECK_DELAY)
    await msg.edit(embed=make_embed("🍀  Pas de chance", "Relance.", C["error"], "lucky vanity"))


@bot.command(name="vanitylucky")
async def cmd_vanitylucky(ctx):
    await cmd_luckyvanity(ctx)


# ═══════════════════════════════════════════════════════════════════════════════
#  🎨 THÈMES (pseudos)  — (commande, clé THEMES, label, couleur, flag)
# ═══════════════════════════════════════════════════════════════════════════════

_THEME_SCANS = [
    ("mythologie","mythologie","MYTHOLOGIE","myth","⚡🏛️"), ("astro","astro","ASTRO","astro","🔭"),
    ("nature","nature","NATURE","nature","🌿"), ("animal","animal","ANIMAL","animal","🐾"),
    ("food","food","FOOD","food","🍜"), ("sport","sport","SPORT","sport","🏆"),
    ("science","science","SCIENCE","science","⚗️"), ("music","music","MUSIC","music","🎵"),
    ("game","game","GAME","game","🎮"), ("pirate","pirate","PIRATE","pirate","🏴‍☠️"),
    ("cyber","cyber","CYBER","cyber","💻"), ("magic","magic","MAGIC","magic","🔮"),
    ("dark","dark","DARK","dark2","🌑"), ("fire","fire","FIRE","fire","🔥"),
    ("ice","ice","ICE","ice","❄️"), ("ocean","ocean","OCEAN","ocean","🌊"),
    ("storm","storm","STORM","storm","⛈️"), ("viking","viking","VIKING","viking","⚔️"),
    ("samurai","samurai","SAMURAI","samurai","🗡️"), ("aztec","aztec","AZTEC","aztec","🏔️"),
    ("celtic","celtic","CELTIC","celtic","🍀"), ("egyptian","egyptian","EGYPTIAN","egyptian","𓂀"),
    ("roman","roman","ROMAN","roman","⚔️"), ("spartan","spartan","SPARTAN","war","🛡️"),
    ("gemstones","gemstones","GEMS","gem","💎"), ("metals","metals","METALS","metal","🔩"),
    ("colorsen","colorsen","COLORS EN","color","🎨"), ("colorsfr","colorsfr","COLORS FR","color","🎨"),
    ("emotions","emotions","EMOTIONS","aesthetic","💭"), ("philosophy","philosophy","PHILOSOPHY","myth","📜"),
    ("duality","duality","DUALITY","mix","☯️"), ("pronounceable","pronounceable","PRONOUNCEABLE","info","🗣️"),
    ("brandable","brandable","BRANDABLE","stats","🚀"), ("gamer","gamer","GAMER","game","🎮"),
    ("ninja","ninja","NINJA","ninja","🥷"), ("gladiator","gladiator","GLADIATOR","war","⚔️"),
    ("dragon","dragon","DRAGON","fire","🐉"), ("witch","witch","WITCH","magic","🧙"),
    ("demon","demon","DEMON","dark2","👿"), ("angel","angel","ANGEL","color","👼"),
    ("forest","forest","FOREST","forest","🌲"), ("desert","desert","DESERT","desert","🏜️"),
    ("space","space","SPACE","space","🚀"), ("lore","lore","LORE","myth","📜"),
    ("mage","mage","MAGE","magic","🧙‍♂️"), ("warlock","warlock","WARLOCK","dark2","🔮"),
]


def _theme_cmd(key, label, color, flag):
    async def _inner(ctx, limit: int = MAX_RESULTS):
        await run_scan(ctx, THEMES[key], label, C[color], flag, limit)
    return _inner


for _name, _key, _label, _color, _flag in _THEME_SCANS:
    bot.command(name=_name)(_theme_cmd(_key, _label, _color, _flag))


# ═══════════════════════════════════════════════════════════════════════════════
#  🔗 VANITY URLs
# ═══════════════════════════════════════════════════════════════════════════════

@bot.command(name="vanityfr")
async def cmd_vanityfr(ctx, limit: int = MAX_RESULTS):
    await run_vanity_scan(ctx, ALL_FR, "FR", C["fr"], "🇫🇷", limit)


@bot.command(name="vanityen")
async def cmd_vanityen(ctx, limit: int = MAX_RESULTS):
    await run_vanity_scan(ctx, ALL_EN, "EN", C["en"], "🇬🇧", limit)


@bot.command(name="vanitymix")
async def cmd_vanitymix(ctx, limit: int = MAX_RESULTS):
    await run_vanity_scan(ctx, _fr_mix(), "MIX", C["mix"], "🌐", limit)


@bot.command(name="vanitycity")
async def cmd_vanitycity(ctx, limit: int = MAX_RESULTS):
    await run_vanity_scan(ctx, ALL_CITIES, "CITY", C["city"], "🌍", limit, preserve_order=True)


@bot.command(name="vanityshort")
async def cmd_vanityshort(ctx, limit: int = MAX_RESULTS):
    await run_vanity_scan(ctx, ALL_FR + ALL_EN + ALL_CITIES, "SHORT", C["short"], "⚡", limit, min_len=3, max_len=5)


@bot.command(name="vanityog")
async def cmd_vanityog(ctx, limit: int = MAX_RESULTS):
    og = [w for w in ALL_FR + ALL_EN if re.match(r'^[a-z]{4,6}$', w)]
    await run_vanity_scan(ctx, og, "OG", C["og"], "👑", limit, min_len=4, max_len=6)


@bot.command(name="vanitycolor")
async def cmd_vanitycolor(ctx, limit: int = MAX_RESULTS):
    await run_vanity_scan(ctx, THEMES["colorsen"] + THEMES["colorsfr"], "COLOR", C["color"], "🎨", limit)


@bot.command(name="vanitycolors")
async def cmd_vanitycolors(ctx, limit: int = MAX_RESULTS):
    await run_vanity_scan(ctx, THEMES["colorsen"] + THEMES["colorsfr"], "COLORS", C["color"], "🎨", limit)


def _vanity_sized(size, flag, label, color):
    async def _inner(ctx, limit: int = MAX_RESULTS):
        limit = max(1, min(limit, 30))
        STATS["scans"] += 1
        msg = await ctx.send(embed=make_embed(description=f"```\n{flag}  Vanity {label}...\n```", footer=f"vanity{label.lower()}"))
        raw = await build_pool_async(ALL_FR + ALL_EN, size, 3, 16)
        candidates = [c for c in raw if is_vanity_allowed(c)]
        found, checked = await _scan_engine(candidates, limit, msg, flag, f"VANITY {label}", C[color], check_vanity, True, ctx)
        await msg.edit(embed=result_embed(found, checked, flag, f"VANITY {label}", C[color], is_vanity=True))
    return _inner


bot.command(name="vanitymega")(_vanity_sized(300, "💪", "MEGA", "neon"))
bot.command(name="vanitydeep")(_vanity_sized(200, "🔬", "DEEP", "mix"))

# (commande, clé THEMES, label, couleur, flag)
_VANITY_THEMES = [
    ("vanitymyth","mythologie","MYTH","myth","🏛️"), ("vanitymythologie","mythologie","MYTHOLOGIE","myth","🏛️"),
    ("vanityastro","astro","ASTRO","astro","🔭"), ("vanitygame","game","GAME","game","🎮"),
    ("vanitynature","nature","NATURE","nature","🌿"), ("vanitydark","dark","DARK","dark2","🌑"),
    ("vanityfire","fire","FIRE","fire","🔥"), ("vanityice","ice","ICE","ice","❄️"),
    ("vanitystorm","storm","STORM","storm","⛈️"), ("vanityocean","ocean","OCEAN","ocean","🌊"),
    ("vanityforest","forest","FOREST","forest","🌲"), ("vanitydesert","desert","DESERT","desert","🏜️"),
    ("vanitymetal","metals","METAL","metal","🔩"), ("vanitymetals","metals","METALS","metal","🔩"),
    ("vanitygem","gemstones","GEM","gem","💎"), ("vanitygemstones","gemstones","GEMS","gem","💎"),
    ("vanityanimal","animal","ANIMAL","animal","🐾"), ("vanityfood","food","FOOD","food","🍜"),
    ("vanitysport","sport","SPORT","sport","🏆"), ("vanitymusic","music","MUSIC","music","🎵"),
    ("vanitypirate","pirate","PIRATE","pirate","🏴‍☠️"), ("vanitycyber","cyber","CYBER","cyber","💻"),
    ("vanitymagic","magic","MAGIC","magic","🔮"), ("vanityviking","viking","VIKING","viking","⚔️"),
    ("vanitysamurai","samurai","SAMURAI","samurai","🗡️"), ("vanityspace","astro","SPACE","space","🚀"),
    ("vanityninja","ninja","NINJA","ninja","🥷"), ("vanitydragon","dragon","DRAGON","fire","🐉"),
    ("vanitywitch","witch","WITCH","magic","🧙"), ("vanitydemon","demon","DEMON","dark2","👿"),
    ("vanityangel","angel","ANGEL","color","👼"), ("vanityforest2","forest","FOREST","forest","🌲"),
    ("vanitydesert2","desert","DESERT","desert","🏜️"), ("vanityspace2","space","SPACE","space","🚀"),
    ("vanitydruid","celtic","DRUID","nature","🌿"), ("vanitywarlock","warlock","WARLOCK","dark2","🔮"),
    ("vanitylore","lore","LORE","myth","📜"), ("vanitymage","mage","MAGE","magic","🧙‍♂️"),
    ("vanityassassin","assassin2","ASSASSIN","dark2","🗡️"), ("vanitygladiator","gladiator","GLADIATOR","war","⚔️"),
    ("vanityspartan2","spartan","SPARTAN","war","🛡️"), ("vanityroman2","roman","ROMAN","roman","⚔️"),
    ("vanityviking2","viking","VIKING","viking","⚔️"), ("vanitysamurai2","samurai","SAMURAI","samurai","🗡️"),
    ("vanitycyber2","cyber","CYBER","cyber","💻"), ("vanityaztec","aztec","AZTEC","aztec","🏔️"),
    ("vanityceltic","celtic","CELTIC","celtic","🍀"), ("vanityegyptian","egyptian","EGYPTIAN","egyptian","𓂀"),
    ("vanityphilosophy","philosophy","PHILOSOPHY","myth","📜"), ("vanityemotions","emotions","EMOTIONS","aesthetic","💭"),
    ("vanityscience","science","SCIENCE","science","⚗️"), ("vanitygamer","gamer","GAMER","game","🎮"),
    ("vanityduality","duality","DUALITY","mix","☯️"), ("vanitygladiator2","gladiator","GLADIATOR","war","⚔️"),
    ("vanitydragon2","dragon","DRAGON","fire","🐉"), ("vanitywitch2","witch","WITCH","magic","🧙"),
    ("vanitydemon2","demon","DEMON","dark2","👿"), ("vanityangel2","angel","ANGEL","color","👼"),
]


def _vanity_theme_cmd(key, label, color, flag):
    async def _inner(ctx, limit: int = MAX_RESULTS):
        await run_vanity_scan(ctx, THEMES[key], label, C[color], flag, limit)
    return _inner


for _name, _key, _label, _color, _flag in _VANITY_THEMES:
    bot.command(name=_name)(_vanity_theme_cmd(_key, _label, _color, _flag))


# ═══════════════════════════════════════════════════════════════════════════════
#  🎲 GÉNÉRATEURS / PATTERNS
# ═══════════════════════════════════════════════════════════════════════════════

async def _pool_scan(ctx, pool, limit, flag, label, color, intro, footer, n=80):
    if not USER_TOKEN:
        await ctx.send(embed=token_missing_embed()); return
    STATS["scans"] += 1
    random.shuffle(pool)
    msg = await ctx.send(embed=make_embed(description=f"```\n{flag}  {intro}...\n```", footer=footer))
    found, checked = await _scan_engine(pool[:n], max(1, min(limit, 30)), msg, flag, label, C[color], check_available, False, ctx)
    await msg.edit(embed=result_embed(found, checked, flag, label, C[color]))


@bot.command(name="adjnoun")
async def cmd_adjnoun(ctx, limit: int = MAX_RESULTS):
    adjs = ["dark","cold","bright","swift","dead","wild","free","bold","iron","steel",
            "black","white","red","blue","gold","silver","shadow","silent","fierce","brave"]
    nouns = ["wolf","blade","storm","fire","void","soul","heart","mind","eye","hand",
             "fist","claw","wing","horn","flame","stone","river","mountain","forest","ocean"]
    pool = [x for a in adjs for n in nouns for x in (f"{a}{n}", f"{a}_{n}") if is_valid(x)]
    await _pool_scan(ctx, pool, limit, "🎲", "ADJ+NOUN", "mix", "Génération adj+noun", "adjnoun")


@bot.command(name="coloranimal")
async def cmd_coloranimal(ctx, limit: int = MAX_RESULTS):
    colors = ["red","blue","black","white","grey","gold","silver","dark","bright","shadow",
              "iron","steel","midnight","crimson","azure","emerald","violet","amber","jade","coral"]
    animals = ["wolf","fox","bear","eagle","hawk","raven","owl","lion","tiger","dragon",
               "serpent","phoenix","lynx","panther","falcon","cobra","viper","shark","whale","orca"]
    pool = [f"{c}{a}" for c in colors for a in animals if is_valid(f"{c}{a}")]
    await _pool_scan(ctx, pool, limit, "🎨", "COLOR+ANIMAL", "color", "Génération couleur+animal", "coloranimal")


@bot.command(name="doubleword")
async def cmd_doubleword(ctx, limit: int = MAX_RESULTS):
    shorts = [w for w in ALL_FR + ALL_EN if 3 <= len(w) <= 5]
    random.shuffle(shorts)
    pool = []
    for a, b in itertools.combinations(shorts[:60], 2):
        combo = f"{a}{b}"
        if is_valid(combo) and len(combo) <= 10: pool.append(combo)
        if len(pool) >= 150: break
    await _pool_scan(ctx, pool, limit, "🔀", "DOUBLE WORD", "mix", "Génération double mots", "doubleword")


@bot.command(name="prefixword")
async def cmd_prefixword(ctx, limit: int = MAX_RESULTS):
    prefixes = ["neo","pro","ultra","hyper","super","mega","meta","omni","poly","mono",
                "anti","auto","bio","geo","micro","macro","cyber","techno","electro"]
    words = random.sample([w for w in ALL_EN if 3 <= len(w) <= 7], 30)
    pool = [f"{p}{w}" for p in prefixes for w in words if is_valid(f"{p}{w}")]
    await _pool_scan(ctx, pool, limit, "🔡", "PREFIX+WORD", "cyber", "Génération préfixe+mot", "prefixword")


@bot.command(name="wordsuffix")
async def cmd_wordsuffix(ctx, limit: int = MAX_RESULTS):
    suffixes = ["ify","ize","ism","ist","ite","oid","eon","ion","ark","ard","ling","ward",
                "less","ness","ful","able","ible","ive","ous","al"]
    words = random.sample([w for w in ALL_EN if 3 <= len(w) <= 7], 30)
    pool = [f"{w}{s}" for s in suffixes for w in words if is_valid(f"{w}{s}")]
    await _pool_scan(ctx, pool, limit, "🔠", "WORD+SUFFIX", "info", "Génération mot+suffixe", "wordsuffix")


@bot.command(name="wordnumber")
async def cmd_wordnumber(ctx, limit: int = MAX_RESULTS):
    words = random.sample([w for w in ALL_FR + ALL_EN if 4 <= len(w) <= 10], 100)
    pool = [f"{w}{n}" for w in words for n in ["1","2","3","7","0","00","01","69","77","99","x","xx"] if is_valid(f"{w}{n}")]
    await _pool_scan(ctx, pool, limit, "🔢", "MOT+CHIFFRE", "mix", "Génération mot+chiffre", "wordnumber")


@bot.command(name="novowel")
async def cmd_novowel(ctx, limit: int = MAX_RESULTS):
    pool = [w for w in ALL_FR + ALL_EN if not any(c in 'aeiou' for c in w) and is_valid(w)]
    await _pool_scan(ctx, pool, limit, "🔤", "NO VOWEL", "cyber", "Scan sans voyelles", "novowel")


@bot.command(name="palindrome")
async def cmd_palindrome(ctx, limit: int = MAX_RESULTS):
    pool = []
    for w in ALL_FR + ALL_EN:
        if w == w[::-1] and is_valid(w): pool.append(w)
        elif 3 <= len(w) <= 5:
            for pal in (w + w[::-1], w + w[-2::-1]):
                if is_valid(pal): pool.append(pal)
    await _pool_scan(ctx, pool, limit, "🔄", "PALINDROME", "aesthetic", "Scan palindromes", "palindrome")


@bot.command(name="mirror")
async def cmd_mirror(ctx, limit: int = MAX_RESULTS):
    words = random.sample([w for w in ALL_FR + ALL_EN if 3 <= len(w) <= 4], 100)
    pool = [w + w[::-1] for w in words if is_valid(w + w[::-1])]
    await _pool_scan(ctx, pool, limit, "🪞", "MIRROR", "mix", "Scan miroir", "mirror")


@bot.command(name="double")
async def cmd_double(ctx, limit: int = MAX_RESULTS):
    words = random.sample([w for w in ALL_FR + ALL_EN if 3 <= len(w) <= 4], 100)
    pool = [x for w in words for x in (w + w, w + "_" + w) if is_valid(x)]
    await _pool_scan(ctx, pool, limit, "✌️", "DOUBLE", "mix", "Scan double mots", "double")


@bot.command(name="initials")
async def cmd_initials(ctx, limit: int = MAX_RESULTS):
    base = random.sample(ALL_EN, min(200, len(ALL_EN)))
    pool = []
    for _ in range(400):
        a, b = random.choice(string.ascii_lowercase), random.choice(string.ascii_lowercase)
        combo = f"{a}{b}{random.choice(base)}"
        if a != b and is_valid(combo) and len(combo) <= 8: pool.append(combo)
    await _pool_scan(ctx, pool, limit, "🔡", "INITIALES", "info", "Scan initiales", "initials")


# ═══════════════════════════════════════════════════════════════════════════════
#  🔍 CHECK DIRECT
# ═══════════════════════════════════════════════════════════════════════════════

def _usage(cmd):
    return make_embed("❌  Usage", f"> `+{cmd}`", C["error"])


@bot.command(name="check")
async def cmd_check(ctx, *, mot: str = None):
    if not mot:
        await ctx.send(embed=_usage("check <pseudo>")); return
    mot = mot.lower().strip()
    if not is_valid(mot):
        await ctx.send(embed=make_embed("⚠️  Invalide", f"> `{mot}` invalide.", C["warn"])); return
    if not USER_TOKEN:
        await ctx.send(embed=token_missing_embed()); return
    msg = await ctx.send(embed=make_embed(description=f"```\n🔎  Check {mot}...\n```", footer="check"))
    async with aiohttp.ClientSession() as session:
        result = await check_available(session, mot)
    if result is True:
        e = discord.Embed(
            title="✅  Disponible !",
            description=(f"> `{mot}` est **libre** !\n\n"
                         f"📏 Longueur : `{len(mot)}` caractères\n"
                         f"🏷️ Rareté : {rarity_badge(len(mot))}\n\n"
                         f"💡 *Utilise `+fav {mot}` pour le sauvegarder*"),
            color=C["success"])
    elif result is False:
        e = discord.Embed(
            title="❌  Pris",
            description=(f"> `{mot}` est déjà utilisé.\n\n"
                         f"💡 *Essaie `+suggest {mot}` pour des alternatives*"),
            color=C["error"])
    elif result == "RATE_LIMITED":
        remaining = int(max(0, RATE['until'] - time.time()))
        bar = gradient_bar(max(0, 60 - remaining), 60, 12)
        e = make_embed("⏳  Limite Discord",
            f"> Réessaie dans ~`{remaining}s`.\n```\n{bar}\n```", C["cooldown"])
    else:
        e = make_embed("⚠️  Erreur", "> Réessaie dans quelques secondes.", C["warn"])
    e.timestamp = datetime.now(timezone.utc)
    e.set_footer(text=f"✦ meanings · check · {mot}")
    await msg.edit(embed=e)


@bot.command(name="available")
async def cmd_available(ctx, *, mot: str = None):
    await cmd_check(ctx, mot=mot)


@bot.command(name="checkvanity")
async def cmd_checkvanity(ctx, *, code: str = None):
    if not code:
        await ctx.send(embed=_usage("checkvanity <code>")); return
    code = code.lower().strip()
    if not is_valid_vanity(code):
        await ctx.send(embed=make_embed("⚠️  Code invalide", "", C["warn"])); return
    msg = await ctx.send(embed=make_embed(description=f"```\n🔎  Check discord.gg/{code}...\n```", footer="check vanity"))
    async with aiohttp.ClientSession() as session:
        result = await check_vanity(session, code)
    if result is True:
        e = discord.Embed(
            title="✅  Vanity disponible !",
            description=(f"> `discord.gg/{code}` est **libre** !\n\n"
                         f"📏 Longueur : `{len(code)}` caractères\n"
                         f"🏷️ Rareté : {rarity_badge(len(code))}\n\n"
                         f"💡 *Utilise `+fav {code}` pour le sauvegarder*"),
            color=C["success"])
    elif result is False:
        e = discord.Embed(
            title="❌  Vanity pris",
            description=f"> `discord.gg/{code}` est déjà utilisé.\n\n💡 *Essaie `+vanityfr` ou `+vanityen`*",
            color=C["error"])
    else:
        e = make_embed("⚠️  Erreur", "> Réessaie dans quelques secondes.", C["warn"])
    e.timestamp = datetime.now(timezone.utc)
    e.set_footer(text=f"✦ meanings · vanity · {code}")
    await msg.edit(embed=e)


def _status(r, bad="⚠️"):
    return "✅" if r is True else "❌" if r is False else bad


@bot.command(name="checkall")
async def cmd_checkall(ctx, *, mot: str = None):
    if not mot:
        await ctx.send(embed=_usage("checkall <mot>")); return
    mot = mot.lower().strip()
    msg = await ctx.send(embed=make_embed(description=scan_header(f"Check complet : {mot}", "🔍"), footer="checkall"))
    async with aiohttp.ClientSession() as session:
        r_pseudo = await check_available(session, mot) if (is_valid(mot) and USER_TOKEN) else None
        await asyncio.sleep(0.3)
        r_vanity = await check_vanity(session, mot) if is_valid_vanity(mot) else None
    lbl = lambda r: "```diff\n+ LIBRE\n```" if r is True else "```diff\n- PRIS\n```" if r is False else "```\n⚠️ N/A\n```"
    badge = rarity_badge(len(mot))
    e = discord.Embed(
        title=f"🔍  Check all — `{mot}`",
        description=f"> {badge} · `{len(mot)}` caractères",
        color=C["check"] if r_pseudo is True or r_vanity is True else C["warn"])
    e.add_field(name="👤  Pseudo Discord", value=lbl(r_pseudo), inline=True)
    e.add_field(name="🔗  discord.gg/" + mot, value=lbl(r_vanity), inline=True)
    e.timestamp = datetime.now(timezone.utc)
    e.set_footer(text="✦ meanings · checkall")
    await msg.edit(embed=e)


@bot.command(name="taken")
async def cmd_taken(ctx, *, mot: str = None):
    if not mot:
        await ctx.send(embed=_usage("taken <pseudo>")); return
    mot = mot.lower().strip()
    if not is_valid(mot):
        await ctx.send(embed=make_embed("⚠️  Invalide", "", C["warn"])); return
    if not USER_TOKEN:
        await ctx.send(embed=token_missing_embed()); return
    msg = await ctx.send(embed=make_embed(description=f"```\n🔎  Vérifie si {mot} est pris...\n```", footer="taken"))
    async with aiohttp.ClientSession() as session:
        result = await check_available(session, mot)
    if result is False:
        e = discord.Embed(title="✅  Oui, pris", description=f"> `{mot}` est bien utilisé par quelqu'un.", color=C["warn"])
    elif result is True:
        e = discord.Embed(title="❌  Non, disponible", description=f"> `{mot}` n'est PAS pris — il est libre !", color=C["check"])
    else:
        e = make_embed("⚠️  Erreur", "> Réessaie.", C["warn"])
    e.set_footer(text=f"meanings · taken · {mot}")
    await msg.edit(embed=e)


@bot.command(name="checkstats")
async def cmd_checkstats(ctx, *, mot: str = None):
    if not mot:
        await ctx.send(embed=_usage("checkstats <pseudo>")); return
    mot = mot.lower().strip()
    length = len(mot)
    has_num = bool(re.search(r'\d', mot))
    has_under = '_' in mot
    vowels = sum(1 for c in mot if c in 'aeiou')
    consonants = length - vowels - mot.count('_') - sum(1 for c in mot if c.isdigit())
    rarity = {3:"🔴 Extrêmement rare",4:"🟠 Très rare",5:"🟡 Rare",6:"🟢 Peu commun",7:"🔵 Commun"}.get(length, "⚪ Fréquent")
    score = max(0, 100 - (length - 3) * 8 - (10 if has_num else 0) - (5 if has_under else 0))
    style = []
    if re.match(r'^[a-z]+$', mot): style.append("lettres seulement")
    if has_num: style.append("contient des chiffres")
    if has_under: style.append("contient underscore")
    if length <= 4: style.append("OG")
    if vowels == 0: style.append("sans voyelles")
    badge = rarity_badge(length)
    score_visual = og_score_visual(score)
    e = discord.Embed(
        title=f"📊  Analyse de `{mot}`",
        description=f"```ansi\n\u001b[1;36m{'═' * 28}\n   ANALYSE PSEUDO\n{'═' * 28}\u001b[0m\n```",
        color=C["info"])
    e.add_field(name="📏  Longueur", value=f"```\n{length} chars\n```", inline=True)
    e.add_field(name="⭐  Score OG", value=f"```\n{score}/100\n```", inline=True)
    e.add_field(name="💎  Rareté", value=f"{badge}", inline=True)
    e.add_field(name="📊  Score visuel", value=score_visual, inline=False)
    e.add_field(name="🔤  Voyelles / Consonnes", value=f"`{vowels}` voyelles · `{consonants}` consonnes", inline=True)
    e.add_field(name="🎨  Style", value="\n".join(f"> {s}" for s in style) or "> standard", inline=False)
    e.timestamp = datetime.now(timezone.utc)
    e.set_footer(text="✦ meanings · checkstats")
    await ctx.send(embed=e)


@bot.command(name="checkscore")
async def cmd_checkscore(ctx, *, mot: str = None):
    await cmd_checkstats(ctx, mot=mot)


async def _check_many(ctx, items, check_fn, fmt, title, footer):
    msg = await ctx.send(embed=make_embed(description=scan_header(f"Check {len(items)} entrées", "🔎"), footer=footer))
    results = {}
    async with aiohttp.ClientSession() as session:
        for i, w in enumerate(items, 1):
            results[w] = await check_fn(session, w)
            if len(items) > 3 and i % 3 == 0:
                bar = gradient_bar(i, len(items), 10)
                await msg.edit(embed=make_embed(description=f"{bar}\n`{i}/{len(items)}`", footer=footer))
            await asyncio.sleep(CHECK_DELAY)
    free = sum(1 for r in results.values() if r is True)
    lines = [f"> {_status(r)} {rarity_badge(len(w))} `{fmt.format(w)}`" for w, r in results.items()]
    e = discord.Embed(title=title, description="\n".join(lines), color=C["check"] if free > 0 else C["info"])
    e.add_field(name=SEPARATOR_FANCY, value=f"✅ `{free}` libres · ❌ `{len(items) - free}` pris", inline=False)
    e.timestamp = datetime.now(timezone.utc)
    e.set_footer(text=f"✦ meanings · {footer}")
    await msg.edit(embed=e)


@bot.command(name="checklist")
async def cmd_checklist(ctx, *, mots: str = None):
    if not mots:
        await ctx.send(embed=_usage("checklist mot1 mot2 mot3")); return
    if not USER_TOKEN:
        await ctx.send(embed=token_missing_embed()); return
    words = [w.lower().strip() for w in mots.split() if is_valid(w.lower().strip())][:10]
    if not words:
        await ctx.send(embed=make_embed("⚠️  Aucun mot valide", "", C["warn"])); return
    await _check_many(ctx, words, check_available, "{}", f"🔍  Check liste — {len(words)} pseudos", "checklist")


@bot.command(name="checkbulk")
async def cmd_checkbulk(ctx, *, mots: str = None):
    await cmd_checklist(ctx, mots=mots)


@bot.command(name="checklistvanity")
async def cmd_checklistvanity(ctx, *, mots: str = None):
    if not mots:
        await ctx.send(embed=_usage("checklistvanity code1 code2")); return
    codes = [c.lower().strip() for c in mots.split() if is_valid_vanity(c.lower().strip())][:10]
    if not codes:
        await ctx.send(embed=make_embed("⚠️  Aucun code valide", "", C["warn"])); return
    await _check_many(ctx, codes, check_vanity, "discord.gg/{}", f"🔍  Check vanity liste — {len(codes)}", "checklist vanity")


@bot.command(name="checkrandom")
async def cmd_checkrandom(ctx, limit: int = 5):
    if not USER_TOKEN:
        await ctx.send(embed=token_missing_embed()); return
    limit = max(1, min(limit, 10))
    words = [w for w in random.sample(ALL_FR + ALL_EN, min(30, len(ALL_FR) + len(ALL_EN))) if is_valid(w)][:limit]
    await _check_many(ctx, words, check_available, "{}", "🎲  Check aléatoire", "checkrandom")


@bot.command(name="recheck")
async def cmd_recheck(ctx):
    mine = [(k, w) for k, ws in WATCHLIST.items() for w in ws if w["user_id"] == ctx.author.id]
    if not mine:
        await ctx.send(embed=make_embed("👀  Watchlist vide", "> Rien à rechequer.", C["info"])); return
    msg = await ctx.send(embed=make_embed(description=f"```\n🔎  Recheck de {len(mine)} entrée(s)...\n```", footer="recheck"))
    freed = []
    async with aiohttp.ClientSession() as session:
        for key, _w in mine:
            is_v = key.startswith("vanity:")
            target = key[7:] if is_v else (key[6:] if key.startswith("snipe:") else key)
            result = await (check_vanity if is_v else check_available)(session, target)
            await asyncio.sleep(0.5)
            if result is True:
                freed.append((key, is_v, target))
    if freed:
        lines = [f"> ✅ `{'discord.gg/' + t if v else t}` est libre !" for k, v, t in freed]
        e = discord.Embed(title=f"🔔  {len(freed)} libéré(s) !", description="\n".join(lines), color=C["check"])
        for key, _, _ in freed:
            WATCHLIST.pop(key, None)
    else:
        e = make_embed("👀  Rien de libéré", "Toujours pris. Réessaie plus tard.", C["warn"], "recheck")
    e.set_footer(text="meanings · recheck")
    await msg.edit(embed=e)


@bot.command(name="snipe")
async def cmd_snipe(ctx, *, mot: str = None):
    if not mot:
        await ctx.send(embed=_usage("snipe <pseudo>")); return
    mot = mot.lower().strip()
    key = f"snipe:{mot}"
    WATCHLIST.setdefault(key, []).append({"user_id": ctx.author.id, "channel_id": ctx.channel.id, "type": "snipe"})
    e = discord.Embed(title="🎯  Snipe activé",
        description=f"> `{mot}` surveillé toutes les **30 minutes**.\n> Tu seras pingé immédiatement.", color=C["lucky"])
    e.set_footer(text="meanings · snipe · +unwatch pour annuler")
    await ctx.send(embed=e)


# ═══════════════════════════════════════════════════════════════════════════════
#  🎨 STYLE / OUTILS
# ═══════════════════════════════════════════════════════════════════════════════

@bot.command(name="style")
async def cmd_style(ctx, *, mot: str = None):
    if not mot:
        await ctx.send(embed=_usage("style <mot>")); return
    mot = mot.lower().strip()
    variants = {}
    ae = [v for v in to_aesthetic(mot) if is_valid(v) and v != mot]
    lt, rv, un = to_leet(mot), to_reverse(mot), to_underscore(mot)
    if ae: variants["✨ aesthetic"] = ae[:3]
    if is_valid(lt) and lt != mot: variants["💻 l33t"] = [lt]
    if is_valid(rv) and rv != mot: variants["🔄 reverse"] = [rv]
    if is_valid(un) and un != mot: variants["〰️ underscore"] = [un]
    if not variants:
        await ctx.send(embed=make_embed("⚠️  Aucune variante", "", C["warn"])); return
    lines = [f"> `{mot}` → variantes :\n"]
    for label, vs in variants.items():
        for v in vs: lines.append(f"> {label} → `{v}`")
    e = discord.Embed(title="🎨  Variantes style", description="\n".join(lines), color=C["aesthetic"])
    e.set_footer(text="meanings · style — +check pour vérifier la dispo")
    await ctx.send(embed=e)


@bot.command(name="combine")
async def cmd_combine(ctx, mot1: str = None, mot2: str = None):
    if not mot1 or not mot2:
        await ctx.send(embed=_usage("combine mot1 mot2")); return
    a, b = mot1.lower().strip(), mot2.lower().strip()
    cands = [f"{a}{b}", f"{b}{a}", f"{a}_{b}", f"{b}_{a}", f"{a}{b[:3]}", f"{a[:3]}{b}", f"{a[0]}{b}", f"{a}{b[0]}"]
    combos = [x for x in dict.fromkeys(cands) if is_valid(x)]
    if not combos:
        await ctx.send(embed=make_embed("⚠️  Aucune combo valide", "", C["warn"])); return
    e = discord.Embed(title=f"🔀  Combos `{a}` × `{b}`", description="\n".join(f"> `{c}`" for c in combos), color=C["mix"])
    e.set_footer(text="meanings · combine — +check pour vérifier")
    await ctx.send(embed=e)


@bot.command(name="suggest")
async def cmd_suggest(ctx, *, mot: str = None):
    if not mot:
        await ctx.send(embed=_usage("suggest <mot>")); return
    mot = mot.lower().strip()

    def work():
        s = set()
        for w in ALL_FR + ALL_EN:
            if (w.startswith(mot[:3]) or mot[:4] in w) and w != mot and is_valid(w): s.add(w)
            if len(s) >= 40: break
        r = list(s)
        random.shuffle(r)
        return r[:15]

    result = await asyncio.to_thread(work)
    e = discord.Embed(title=f"💡  Suggestions pour `{mot}`",
                      description="\n".join(f"> `{w}`" for w in result) or "> Aucune suggestion.", color=C["info"])
    e.set_footer(text="meanings · suggest — +check pour vérifier")
    await ctx.send(embed=e)


@bot.command(name="from")
async def cmd_from(ctx, *, mot: str = None):
    if not mot:
        await ctx.send(embed=_usage("from <mot>")); return
    mot = mot.lower().strip()
    base = random.sample(ALL_FR + ALL_EN, min(500, len(ALL_FR) + len(ALL_EN)))
    pool = set()
    for w in base:
        for x in (f"{mot}{w}", f"{w}{mot}", f"{mot}_{w}", f"{w}_{mot}"):
            if is_valid(x) and len(x) <= 16: pool.add(x)
        if len(pool) >= 30: break
    result = list(pool)
    random.shuffle(result)
    e = discord.Embed(title=f"🔗  Pseudos depuis `{mot}`",
                      description="\n".join(f"> `{p}`" for p in result[:15]) or "> Aucun résultat.", color=C["mix"])
    e.set_footer(text="meanings · from — +check pour vérifier")
    await ctx.send(embed=e)


async def _affix_scan(ctx, pool, flag, label):
    if not pool:
        await ctx.send(embed=make_embed("⚠️  Aucun mot", f"> Aucun candidat pour `{label}`.", C["warn"])); return
    random.shuffle(pool)
    await _pool_scan(ctx, pool, MAX_RESULTS, flag, label, "info", f"Scan {label} ({min(len(pool), 60)} candidats)", "affix scan", n=60)


@bot.command(name="prefix")
async def cmd_prefix_search(ctx, *, pfx: str = None):
    if not pfx:
        await ctx.send(embed=_usage("prefix <préfixe>")); return
    pfx = pfx.lower().strip()
    await _affix_scan(ctx, [w for w in ALL_FR + ALL_EN if w.startswith(pfx) and is_valid(w)], "🔡", f"PREFIX:{pfx}")


@bot.command(name="suffix")
async def cmd_suffix_search(ctx, *, sfx: str = None):
    if not sfx:
        await ctx.send(embed=_usage("suffix <suffixe>")); return
    sfx = sfx.lower().strip()
    await _affix_scan(ctx, [w for w in ALL_FR + ALL_EN if w.endswith(sfx) and is_valid(w)], "🔠", f"SUFFIX:{sfx}")


@bot.command(name="contains")
async def cmd_contains(ctx, *, letters: str = None):
    if not letters:
        await ctx.send(embed=_usage("contains <lettres>")); return
    letters = letters.lower().strip()
    await _affix_scan(ctx, [w for w in ALL_FR + ALL_EN if letters in w and is_valid(w)], "🔍", f"CONTAINS:{letters}")


# ═══════════════════════════════════════════════════════════════════════════════
#  👀 WATCH
# ═══════════════════════════════════════════════════════════════════════════════

def _target_of(key):
    if key.startswith("vanity:"): return key[7:]
    if key.startswith("snipe:"):  return key[6:]
    return key


@bot.command(name="watch")
async def cmd_watch(ctx, *, mot: str = None):
    if not mot:
        await ctx.send(embed=_usage("watch <pseudo>")); return
    mot = mot.lower().strip()
    lst = WATCHLIST.setdefault(mot, [])
    if any(w["user_id"] == ctx.author.id for w in lst):
        await ctx.send(embed=make_embed("⚠️  Déjà surveillé", f"> Tu surveilles déjà `{mot}`.", C["warn"])); return
    lst.append({"user_id": ctx.author.id, "channel_id": ctx.channel.id, "type": "pseudo"})
    e = discord.Embed(title="👀  Surveillance activée",
        description=f"> `{mot}` surveillé.\n> Ping dès qu'il se libère.", color=C["watch"])
    e.set_footer(text="meanings · watch · check environ toutes les 6h")
    await ctx.send(embed=e)


@bot.command(name="watchvanity")
async def cmd_watchvanity(ctx, *, code: str = None):
    if not code:
        await ctx.send(embed=_usage("watchvanity <code>")); return
    code = code.lower().strip()
    lst = WATCHLIST.setdefault(f"vanity:{code}", [])
    if any(w["user_id"] == ctx.author.id for w in lst):
        await ctx.send(embed=make_embed("⚠️  Déjà surveillé", "", C["warn"])); return
    lst.append({"user_id": ctx.author.id, "channel_id": ctx.channel.id, "type": "vanity"})
    e = discord.Embed(title="👀  Vanity surveillé", description=f"> `discord.gg/{code}` surveillé.", color=C["watch"])
    e.set_footer(text="meanings · watchvanity")
    await ctx.send(embed=e)


@bot.command(name="unwatch")
async def cmd_unwatch(ctx, *, mot: str = None):
    if not mot:
        await ctx.send(embed=_usage("unwatch <pseudo>")); return
    mot = mot.lower().strip()
    removed = False
    for key in (mot, f"vanity:{mot}", f"snipe:{mot}"):
        if key in WATCHLIST:
            before = len(WATCHLIST[key])
            WATCHLIST[key] = [w for w in WATCHLIST[key] if w["user_id"] != ctx.author.id]
            if len(WATCHLIST[key]) < before: removed = True
            if not WATCHLIST[key]: del WATCHLIST[key]
    e = make_embed("🗑️  Supprimé", f"> `{mot}` retiré.", C["stats"]) if removed else \
        make_embed("⚠️  Introuvable", f"> `{mot}` pas dans ta watchlist.", C["warn"])
    await ctx.send(embed=e)


@bot.command(name="watchlist")
async def cmd_watchlist(ctx):
    mine = []
    for key, watchers in WATCHLIST.items():
        if any(w["user_id"] == ctx.author.id for w in watchers):
            paused = key in WATCH_PAUSED
            dot = status_dot("idle") if paused else status_dot("online")
            icon = "⏸️" if paused else ("🎯" if key.startswith("snipe:") else ("🔗" if key.startswith("vanity:") else "👤"))
            if key.startswith("vanity:"): mine.append(f"> {dot} {icon}  `discord.gg/{key[7:]}`")
            elif key.startswith("snipe:"): mine.append(f"> {dot} {icon}  `{key[6:]}` *(snipe 30min)*")
            else: mine.append(f"> {dot} {icon}  `{key}`")
    if not mine:
        e = make_embed("📋  Watchlist vide",
            "> Aucune surveillance active\n> `+watch <pseudo>` pour commencer", C["info"])
    else:
        e = discord.Embed(
            title=f"📋  Watchlist — {len(mine)} entrée{'s' if len(mine) > 1 else ''}",
            description="\n".join(mine), color=C["watch"])
        e.timestamp = datetime.now(timezone.utc)
        e.set_footer(text="✦ meanings · +unwatch / +recheck")
    await ctx.send(embed=e)


@bot.command(name="watchpause")
async def cmd_watchpause(ctx, *, mot: str = None):
    if not mot:
        await ctx.send(embed=_usage("watchpause <pseudo>")); return
    mot = mot.lower().strip()
    for key in (mot, f"vanity:{mot}", f"snipe:{mot}"):
        WATCH_PAUSED.add(key)
    await ctx.send(embed=make_embed("⏸️  Surveillance en pause", f"> `{mot}` ne sera plus checké jusqu'à `+watchresume {mot}`.", C["warn"]))


@bot.command(name="watchresume")
async def cmd_watchresume(ctx, *, mot: str = None):
    if not mot:
        await ctx.send(embed=_usage("watchresume <pseudo>")); return
    mot = mot.lower().strip()
    for key in (mot, f"vanity:{mot}", f"snipe:{mot}"):
        WATCH_PAUSED.discard(key)
    await ctx.send(embed=make_embed("▶️  Surveillance reprise", f"> `{mot}` est à nouveau surveillé.", C["check"]))


@bot.command(name="watchstatus")
async def cmd_watchstatus(ctx):
    mine = [k for k, ws in WATCHLIST.items() if any(w["user_id"] == ctx.author.id for w in ws)]
    if not mine:
        await ctx.send(embed=make_embed("👀  Watchlist vide", "> Rien à surveiller pour le moment", C["info"])); return
    lines = []
    active = 0
    for key in mine:
        paused = key in WATCH_PAUSED
        dot = status_dot("idle") if paused else status_dot("online")
        label = "en pause" if paused else "actif"
        interval = "30min" if key.startswith("snipe:") else "6h"
        if not paused: active += 1
        lines.append(f"> {dot} `{_target_of(key)}` — {label} · ⏱️ {interval}")
    e = discord.Embed(
        title=f"👀  Watchlist — {active}/{len(mine)} actifs",
        description="\n".join(lines), color=C["watch"])
    e.timestamp = datetime.now(timezone.utc)
    e.set_footer(text="✦ meanings · watchstatus")
    await ctx.send(embed=e)


@bot.command(name="watchcount")
async def cmd_watchcount(ctx):
    mine = sum(1 for ws in WATCHLIST.values() for w in ws if w["user_id"] == ctx.author.id)
    total = sum(len(ws) for ws in WATCHLIST.values())
    e = discord.Embed(title="👀  Compteur watchlist", color=C["watch"])
    e.add_field(name="📌  Tes surveillances", value=f"```\n{mine}\n```", inline=True)
    e.add_field(name="🌐  Total bot", value=f"```\n{total}\n```", inline=True)
    e.timestamp = datetime.now(timezone.utc)
    e.set_footer(text="✦ meanings · watchcount")
    await ctx.send(embed=e)


@bot.command(name="watchexport")
async def cmd_watchexport(ctx):
    mine = [_target_of(k) for k, ws in WATCHLIST.items() if any(w["user_id"] == ctx.author.id for w in ws)]
    if not mine:
        await ctx.send(embed=make_embed("📋  Watchlist vide", "> Rien à exporter", C["info"])); return
    e = discord.Embed(
        title=f"📤  Export watchlist — {len(mine)}",
        description="```\n" + "\n".join(mine) + "\n```\n> Copie la liste ci-dessus",
        color=C["watch"])
    e.timestamp = datetime.now(timezone.utc)
    e.set_footer(text="✦ meanings · watchexport")
    await ctx.send(embed=e)


async def watch_loop():
    await bot.wait_until_ready()
    while not bot.is_closed():
        await asyncio.sleep(1800)
        if not WATCHLIST: continue
        try:
            async with aiohttp.ClientSession() as session:
                for key in list(WATCHLIST.keys()):
                    if key not in WATCHLIST or key in WATCH_PAUSED: continue
                    is_v = key.startswith("vanity:")
                    is_s = key.startswith("snipe:")
                    target = _target_of(key)
                    if not is_s and random.random() > 1 / 12:  # watch normal ≈ toutes les 6h
                        continue
                    result = await (check_vanity if is_v else check_available)(session, target)
                    await asyncio.sleep(1)
                    if result is True:
                        for w in WATCHLIST.pop(key, []):
                            try:
                                channel = bot.get_channel(w["channel_id"])
                                if channel:
                                    fmt = f"discord.gg/{target}" if is_v else target
                                    e = discord.Embed(title="🔔  Libéré !",
                                        description=f"<@{w['user_id']}> → `{fmt}` est disponible !", color=C["check"])
                                    e.set_footer(text="meanings · watchlist")
                                    await channel.send(embed=e)
                            except Exception as ex:
                                print(f"[WARN] notif watch : {ex}", flush=True)
        except Exception as ex:
            print(f"[WARN] watch_loop : {ex}", flush=True)


# ═══════════════════════════════════════════════════════════════════════════════
#  ⭐ FAVORIS
# ═══════════════════════════════════════════════════════════════════════════════

@bot.command(name="fav")
async def cmd_fav(ctx, *, mot: str = None):
    if not mot:
        await ctx.send(embed=_usage("fav <pseudo>")); return
    mot = mot.lower().strip()
    if mot in FAVORITES[ctx.author.id]:
        await ctx.send(embed=make_embed("⚠️  Déjà en favori", "", C["warn"])); return
    if len(FAVORITES[ctx.author.id]) >= 20:
        await ctx.send(embed=make_embed("⚠️  Limite", "Max 20 favoris.", C["warn"])); return
    FAVORITES[ctx.author.id].append(mot)
    e = discord.Embed(title="⭐  Ajouté", description=f"> `{mot}` sauvegardé.", color=C["lucky"])
    e.set_footer(text="meanings · +favlist pour voir · +checkfavs pour vérifier")
    await ctx.send(embed=e)


@bot.command(name="unfav")
async def cmd_unfav(ctx, *, mot: str = None):
    if not mot:
        await ctx.send(embed=_usage("unfav <pseudo>")); return
    mot = mot.lower().strip()
    if mot not in FAVORITES[ctx.author.id]:
        await ctx.send(embed=make_embed("⚠️  Pas trouvé", "", C["warn"])); return
    FAVORITES[ctx.author.id].remove(mot)
    FAV_NOTES[ctx.author.id].pop(mot, None)
    FAV_TAGS[ctx.author.id].pop(mot, None)
    await ctx.send(embed=make_embed("🗑️  Supprimé", f"> `{mot}` retiré.", C["stats"]))


@bot.command(name="favlist")
async def cmd_favlist(ctx):
    favs = FAVORITES[ctx.author.id]
    if not favs:
        await ctx.send(embed=make_embed("⭐  Favoris vide",
            "> Aucun favori sauvegardé\n> `+fav <pseudo>` pour ajouter", C["info"])); return
    lines = []
    for i, p in enumerate(favs, 1):
        tag = FAV_TAGS[ctx.author.id].get(p, "")
        note = FAV_NOTES[ctx.author.id].get(p, "")
        badge = rarity_badge(len(p))
        line = f"> `{i}.` {badge} `{p}`"
        if tag: line += f"  🏷️ {tag}"
        if note: line += f"  — _{note}_"
        lines.append(line)
    e = discord.Embed(
        title=f"⭐  Favoris — {len(favs)}/{20}",
        description="\n".join(lines),
        color=C["lucky"])
    e.timestamp = datetime.now(timezone.utc)
    e.set_footer(text="✦ meanings · +checkfavs pour vérifier")
    await ctx.send(embed=e)


@bot.command(name="checkfavs")
async def cmd_checkfavs(ctx):
    favs = list(FAVORITES[ctx.author.id])
    if not favs:
        await ctx.send(embed=make_embed("⭐  Vide", "", C["info"])); return
    if not USER_TOKEN:
        await ctx.send(embed=token_missing_embed()); return
    await _check_many(ctx, favs, check_available, "{}", "⭐  Check favoris", "checkfavs")


@bot.command(name="favnote")
async def cmd_favnote(ctx, mot: str = None, *, note: str = None):
    if not mot or not note:
        await ctx.send(embed=_usage("favnote <pseudo> <note>")); return
    mot = mot.lower().strip()
    if mot not in FAVORITES[ctx.author.id]:
        await ctx.send(embed=make_embed("⚠️  Pas en favori", "Ajoute d'abord avec +fav.", C["warn"])); return
    FAV_NOTES[ctx.author.id][mot] = note
    await ctx.send(embed=make_embed("📝  Note ajoutée", f"> `{mot}` → _{note}_", C["info"]))


@bot.command(name="favtag")
async def cmd_favtag(ctx, mot: str = None, *, tag: str = None):
    if not mot or not tag:
        await ctx.send(embed=_usage("favtag <pseudo> <tag>")); return
    mot = mot.lower().strip()
    if mot not in FAVORITES[ctx.author.id]:
        await ctx.send(embed=make_embed("⚠️  Pas en favori", "", C["warn"])); return
    FAV_TAGS[ctx.author.id][mot] = tag.lower()
    await ctx.send(embed=make_embed("🏷️  Tag ajouté", f"> `{mot}` tagué `{tag}`", C["info"]))


@bot.command(name="favfilter")
async def cmd_favfilter(ctx, *, tag: str = None):
    if not tag:
        await ctx.send(embed=_usage("favfilter <tag>")); return
    tag = tag.lower().strip()
    favs = [p for p in FAVORITES[ctx.author.id] if FAV_TAGS[ctx.author.id].get(p, "") == tag]
    if not favs:
        await ctx.send(embed=make_embed("⭐  Aucun favori", f"> Aucun favori avec le tag `{tag}`.", C["warn"])); return
    e = discord.Embed(title=f"⭐  Favoris — tag `{tag}`", description="\n".join(f"> `{p}`" for p in favs), color=C["lucky"])
    e.set_footer(text="meanings · favfilter")
    await ctx.send(embed=e)


@bot.command(name="favexport")
async def cmd_favexport(ctx):
    favs = FAVORITES[ctx.author.id]
    if not favs:
        await ctx.send(embed=make_embed("⭐  Vide", "> Rien à exporter", C["info"])); return
    e = discord.Embed(
        title=f"📤  Export favoris — {len(favs)}",
        description="```\n" + "\n".join(favs) + "\n```\n> Copie la liste ci-dessus",
        color=C["lucky"])
    e.timestamp = datetime.now(timezone.utc)
    e.set_footer(text="✦ meanings · favexport")
    await ctx.send(embed=e)


@bot.command(name="favclear")
async def cmd_favclear(ctx):
    n = len(FAVORITES[ctx.author.id])
    if not n:
        await ctx.send(embed=make_embed("⭐  Vide", "", C["info"])); return
    FAVORITES[ctx.author.id].clear()
    FAV_NOTES[ctx.author.id].clear()
    FAV_TAGS[ctx.author.id].clear()
    await ctx.send(embed=make_embed("🗑️  Favoris vidés", f"> {n} favori(s) supprimé(s).", C["stats"]))


# ═══════════════════════════════════════════════════════════════════════════════
#  📊 STATS PERSO & SERVEUR
# ═══════════════════════════════════════════════════════════════════════════════

def _my_rank(uid):
    rank = sorted(LEADERBOARD.items(), key=lambda x: x[1], reverse=True)
    return next((i + 1 for i, x in enumerate(rank) if x[0] == uid), None)


def _my_watch(uid):
    return sum(1 for ws in WATCHLIST.values() for w in ws if w["user_id"] == uid)


@bot.command(name="mystats")
async def cmd_mystats(ctx):
    hist = HISTORY[ctx.author.id]
    found = sum(1 for h in hist if h["available"])
    vanity_found = sum(1 for h in hist if h["available"] and h.get("vanity"))
    pseudo_found = found - vanity_found
    best = None
    for h in hist:
        if h["available"] and (best is None or len(h["pseudo"]) < len(best)):
            best = h["pseudo"]
    rank = _my_rank(ctx.author.id)
    rank_display = rank_medal(rank) if rank else "`—`"

    e = discord.Embed(
        title=f"📊  Stats — {ctx.author.display_name}",
        description=f"```ansi\n\u001b[1;33m{'─' * 28}\n  RÉSUMÉ D'ACTIVITÉ\n{'─' * 28}\u001b[0m\n```",
        color=C["profile"])
    e.set_thumbnail(url=ctx.author.display_avatar.url)
    e.add_field(name="✅  Trouvés", value=f"```diff\n+ {found}\n```", inline=True)
    e.add_field(name="👤  Pseudos", value=f"```\n{pseudo_found}\n```", inline=True)
    e.add_field(name="🔗  Vanity", value=f"```\n{vanity_found}\n```", inline=True)
    e.add_field(name="🏆  Rang", value=rank_display, inline=True)
    e.add_field(name="⭐  Favoris", value=f"`{len(FAVORITES[ctx.author.id])}`", inline=True)
    e.add_field(name="👀  Watchlist", value=f"`{_my_watch(ctx.author.id)}`", inline=True)
    if best:
        e.add_field(name=SEPARATOR_FANCY,
            value=f"🏅 Meilleur trouvé : `{best}` — {rarity_badge(len(best))}",
            inline=False)
    e.timestamp = datetime.now(timezone.utc)
    e.set_footer(text="✦ meanings · mystats")
    await ctx.send(embed=e)


@bot.command(name="myprofile")
async def cmd_myprofile(ctx):
    hist = HISTORY[ctx.author.id]
    found = sum(1 for h in hist if h["available"])
    favs = FAVORITES[ctx.author.id]
    best = None
    for h in hist:
        if h["available"] and (best is None or len(h["pseudo"]) < len(best)): best = h["pseudo"]
    rank = _my_rank(ctx.author.id)
    # Compute activity level
    recent = sum(1 for h in hist if time.time() - h.get("ts", 0) < 86400)
    activity = "🔥 Très actif" if recent > 20 else "⚡ Actif" if recent > 5 else "💤 Calme"

    e = discord.Embed(
        title=f"👤  Profil — {ctx.author.display_name}",
        description=f"> {activity} · Membre depuis la session\n{SEPARATOR_DOTS}",
        color=C["profile"])
    e.set_thumbnail(url=ctx.author.display_avatar.url)
    e.add_field(name="✅  Trouvés", value=f"```diff\n+ {found}\n```", inline=True)
    e.add_field(name="🏆  Rang", value=rank_medal(rank) if rank else "`—`", inline=True)
    e.add_field(name="⭐  Favoris", value=f"```\n{len(favs)}\n```", inline=True)
    e.add_field(name="👀  Watchlist", value=f"`{_my_watch(ctx.author.id)}`", inline=True)
    e.add_field(name="🏅  Meilleur", value=f"`{best}` {rarity_badge(len(best))}" if best else "`—`", inline=True)
    e.add_field(name="📊  Aujourd'hui", value=f"`{recent}` actions", inline=True)
    if favs:
        fav_lines = "\n".join(f"> ⭐ `{p}`" for p in favs[-5:])
        e.add_field(name=f"{SEPARATOR_FANCY}\n⭐  Derniers favoris", value=fav_lines, inline=False)
    e.timestamp = datetime.now(timezone.utc)
    e.set_footer(text="✦ meanings · profil")
    await ctx.send(embed=e)


@bot.command(name="mybest")
async def cmd_mybest(ctx):
    hist = [h for h in HISTORY[ctx.author.id] if h["available"]]
    if not hist:
        await ctx.send(embed=make_embed("🏅  Aucun trouvé", "Lance un scan d'abord.", C["info"])); return
    best = min(hist, key=lambda h: len(h["pseudo"]))
    e = discord.Embed(title="🏅  Ton meilleur pseudo trouvé",
        description=f"> `{best['pseudo']}` — {len(best['pseudo'])} chars", color=C["og"])
    e.set_footer(text="meanings · mybest")
    await ctx.send(embed=e)


@bot.command(name="myrank")
async def cmd_myrank(ctx):
    r = _my_rank(ctx.author.id)
    if r is None:
        await ctx.send(embed=make_embed("🏆  Pas encore classé", "Lance un scan pour entrer dans le classement.", C["info"])); return
    e = discord.Embed(title="🏆  Ton rang",
        description=f"> **#{r}** avec `{LEADERBOARD[ctx.author.id]}` pseudos trouvés", color=C["og"])
    e.set_footer(text="meanings · myrank")
    await ctx.send(embed=e)


@bot.command(name="history")
async def cmd_history(ctx):
    hist = HISTORY[ctx.author.id][-20:]
    if not hist:
        await ctx.send(embed=make_embed("📜  Historique vide",
            "> Lance un scan pour commencer à remplir ton historique.\n> Essaie `+meaningfr` ou `+meaningen` !",
            C["info"])); return
    lines = []
    available_count = sum(1 for h in hist if h["available"])
    for h in reversed(hist[-15:]):
        icon = "✅" if h["available"] else "❌"
        pfx = "discord.gg/" if h.get("vanity") else ""
        ts = datetime.fromtimestamp(h["ts"]).strftime("%H:%M")
        badge = f" — {rarity_badge(len(h['pseudo']))}" if h["available"] else ""
        lines.append(f"> {icon} `{pfx}{h['pseudo']}` · `{ts}`{badge}")
    desc = "\n".join(lines)
    pbar = gradient_bar(available_count, len(hist), 12)
    e = discord.Embed(
        title=f"📜  Historique — {len(hist)} entrées",
        description=(f"{desc}\n\n{SEPARATOR_DOTS}\n"
                     f"✅ `{available_count}` disponibles sur `{len(hist)}` vérifiés\n"
                     f"```\n{pbar}\n```"),
        color=C["info"])
    e.timestamp = datetime.now(timezone.utc)
    e.set_footer(text="✦ meanings · historique")
    await ctx.send(embed=e)


@bot.command(name="myhistory")
async def cmd_myhistory(ctx):
    await cmd_history(ctx)


@bot.command(name="leaderboard")
async def cmd_leaderboard(ctx):
    if not LEADERBOARD:
        await ctx.send(embed=make_embed("🏆  Vide", "> Pas encore de scans. Lance `+meaningfr` pour commencer !", C["info"])); return
    top = sorted(LEADERBOARD.items(), key=lambda x: x[1], reverse=True)[:10]
    leader_count = top[0][1] if top else 1
    lines = []
    for i, (uid, count) in enumerate(top):
        try:
            name = (await bot.fetch_user(uid)).display_name
        except Exception:
            name = f"User#{uid}"
        medal = rank_medal(i + 1)
        bar = gradient_bar(count, leader_count, 8)
        lines.append(f"> {medal} **{name}** — `{count}` trouvés\n> {bar}")
    e = discord.Embed(
        title="🏆  Leaderboard — Top 10",
        description=(f"```ansi\n\u001b[1;33m{'═' * 28}\n  CLASSEMENT\n{'═' * 28}\u001b[0m\n```\n"
                     + "\n".join(lines)),
        color=C["og"])
    e.timestamp = datetime.now(timezone.utc)
    e.set_footer(text="✦ meanings · leaderboard")
    await ctx.send(embed=e)


@bot.command(name="serverleaderboard")
async def cmd_serverleaderboard(ctx):
    await cmd_leaderboard(ctx)


@bot.command(name="mytime")
async def cmd_mytime(ctx):
    hist = HISTORY[ctx.author.id]
    if not hist:
        await ctx.send(embed=make_embed("📜  Aucun historique",
            "> Lance un scan pour commencer !\n> Essaie `+meaningfr` ou `+lucky`", C["info"])); return
    first = datetime.fromtimestamp(hist[0]["ts"]).strftime("%d/%m/%Y %H:%M")
    last = datetime.fromtimestamp(hist[-1]["ts"]).strftime("%d/%m/%Y %H:%M")
    span = time.time() - hist[0]["ts"]
    e = discord.Embed(
        title=f"⏱️  Activité — {ctx.author.display_name}",
        description=f"> Actif depuis `{fmt_duration(span)}`",
        color=C["profile"])
    e.set_thumbnail(url=ctx.author.display_avatar.url)
    e.add_field(name="📅  Premier scan", value=f"```\n{first}\n```", inline=True)
    e.add_field(name="📅  Dernier scan", value=f"```\n{last}\n```", inline=True)
    e.add_field(name="📊  Total", value=f"```\n{len(hist)} entrées\n```", inline=True)
    e.timestamp = datetime.now(timezone.utc)
    e.set_footer(text="✦ meanings · activité")
    await ctx.send(embed=e)


@bot.command(name="myscore")
async def cmd_myscore(ctx):
    found = sum(1 for h in HISTORY[ctx.author.id] if h["available"])
    score = found * 10
    rank = _my_rank(ctx.author.id)
    # Score tier
    tier = "💎 Diamant" if score >= 500 else "🥇 Or" if score >= 200 else "🥈 Argent" if score >= 100 else "🥉 Bronze" if score >= 30 else "⚪ Débutant"
    e = discord.Embed(
        title="🏆  Ton score",
        description=f"```ansi\n\u001b[1;33m  {score} POINTS\u001b[0m\n```",
        color=C["og"])
    e.add_field(name="⭐  Score", value=f"`{score} pts`", inline=True)
    e.add_field(name="🏆  Rang", value=rank_medal(rank) if rank else "`—`", inline=True)
    e.add_field(name="✅  Trouvés", value=f"`{found}`", inline=True)
    e.add_field(name="🏷️  Tier", value=tier, inline=False)
    e.timestamp = datetime.now(timezone.utc)
    e.set_footer(text="✦ meanings · score")
    await ctx.send(embed=e)


@bot.command(name="serverstats")
async def cmd_serverstats(ctx):
    total_watches = sum(len(ws) for ws in WATCHLIST.values())
    total_favs = sum(len(v) for v in FAVORITES.values())
    total_hist = sum(len(v) for v in HISTORY.values())
    e = discord.Embed(
        title="📊  Stats serveur",
        description=f"```ansi\n\u001b[1;32m{'─' * 28}\n  VUE D'ENSEMBLE\n{'─' * 28}\u001b[0m\n```",
        color=C["stats"])
    e.add_field(name="🔍  Scans", value=f"```\n{STATS['scans']:,}\n```", inline=True)
    e.add_field(name="✅  Trouvés", value=f"```diff\n+ {STATS['found']:,}\n```", inline=True)
    e.add_field(name="📡  Checks", value=f"```\n{fmt_number(STATS['checked'])}\n```", inline=True)
    e.add_field(name="👀  Watch", value=f"`{total_watches}`", inline=True)
    e.add_field(name="⭐  Favoris", value=f"`{total_favs}`", inline=True)
    e.add_field(name="📜  Historique", value=f"`{total_hist}`", inline=True)
    e.add_field(name=SEPARATOR_FANCY,
        value=f"🏆 `{len(LEADERBOARD)}` chasseurs actifs",
        inline=False)
    e.timestamp = datetime.now(timezone.utc)
    e.set_footer(text="✦ meanings · serverstats")
    await ctx.send(embed=e)


@bot.command(name="globalstats")
async def cmd_globalstats(ctx):
    await cmd_serverstats(ctx)


@bot.command(name="serverrecord")
async def cmd_serverrecord(ctx):
    if not LEADERBOARD:
        await ctx.send(embed=make_embed("🏆  Aucun record", "Pas encore de scans.", C["info"])); return
    best_user = max(LEADERBOARD, key=LEADERBOARD.get)
    try:
        name = (await bot.fetch_user(best_user)).display_name
    except Exception:
        name = f"User#{best_user}"
    best_pseudo = None
    for h in HISTORY.get(best_user, []):
        if h["available"] and (best_pseudo is None or len(h["pseudo"]) < len(best_pseudo)): best_pseudo = h["pseudo"]
    e = discord.Embed(title="🏆  Record serveur", color=C["og"])
    e.add_field(name="👑  Meilleur chasseur", value=f"> **{name}** — `{LEADERBOARD[best_user]}` trouvés", inline=False)
    if best_pseudo:
        e.add_field(name="🏅  Plus court pseudo", value=f"> `{best_pseudo}` ({len(best_pseudo)} chars)", inline=False)
    e.set_footer(text="meanings · serverrecord")
    await ctx.send(embed=e)


# ═══════════════════════════════════════════════════════════════════════════════
#  📊 INFOS BOT
# ═══════════════════════════════════════════════════════════════════════════════

def _uptime():
    up = int(time.time() - START_TIME)
    return up // 3600, (up % 3600) // 60, up % 60


@bot.command(name="stats")
async def cmd_stats(ctx):
    h, m, s = _uptime()
    # Build mini sparkline from recent activity
    total_checks = STATS['checked']
    total_found = STATS['found']
    success_rate = f"{total_found / max(total_checks, 1) * 100:.1f}" if total_checks > 0 else "0"
    pseudo_cache = sum(1 for k in CHECKED_CACHE if not k.startswith("v:"))
    vanity_cache = sum(1 for k in CHECKED_CACHE if k.startswith("v:"))

    e = discord.Embed(
        title="📊  meanings — Statistiques",
        description=(f"```ansi\n"
                     f"\u001b[1;35m{'═' * 32}\n"
                     f"      TABLEAU DE BORD\n"
                     f"{'═' * 32}\u001b[0m\n```"),
        color=C["stats"])
    e.add_field(name="🔍  Scans lancés", value=f"```\n{STATS['scans']:,}\n```", inline=True)
    e.add_field(name="✅  Pseudos trouvés", value=f"```diff\n+ {STATS['found']:,}\n```", inline=True)
    e.add_field(name="📡  Vérifications", value=f"```\n{fmt_number(STATS['checked'])}\n```", inline=True)
    e.add_field(name="⌨️  Commandes", value=f"```\n{STATS['commands']:,}\n```", inline=True)
    e.add_field(name="👀  Watchlist", value=f"```\n{len(WATCHLIST):,}\n```", inline=True)
    e.add_field(name="⏱️  Uptime", value=f"```\n{h}h {m:02d}m {s:02d}s\n```", inline=True)
    e.add_field(name=f"{SEPARATOR_FANCY}",
        value=(f"📚 `{len(ALL_FR):,}` FR · `{len(ALL_EN):,}` EN · `{len(ALL_CITIES):,}` villes\n"
               f"🗃️ Cache : `{pseudo_cache:,}` pseudos · `{vanity_cache:,}` vanités\n"
               f"📈 Taux de réussite : **{success_rate}%**"),
        inline=False)
    e.timestamp = datetime.now(timezone.utc)
    e.set_footer(text="✦ meanings · +clearcache pour vider le cache")
    await ctx.send(embed=e)


@bot.command(name="clearcache")
async def cmd_clearcache(ctx):
    """Vide le cache de pseudos/vanités déjà vérifiés. Usage: +clearcache"""
    before = len(CHECKED_CACHE)
    CHECKED_CACHE.clear()
    e = discord.Embed(
        title="🗑️  Cache vidé",
        description=(f"```diff\n- {before:,} entrées supprimées\n```\n"
                     "> Les prochains scans re-vérifieront tous les pseudos"),
        color=C["check"])
    e.timestamp = datetime.now(timezone.utc)
    e.set_footer(text="✦ meanings · clearcache")
    await ctx.send(embed=e)


@bot.command(name="botinfo")
async def cmd_botinfo(ctx):
    h, m, s = _uptime()
    lat = round(bot.latency * 1000)
    lat_indicator = status_dot("online") if lat < 100 else status_dot("warning") if lat < 300 else status_dot("error")
    tk_count = len(_USER_TOKENS)
    tk_status = f"{status_dot('online')} `{tk_count}` token{'s' if tk_count > 1 else ''}" if tk_count else f"{status_dot('error')} Aucun token"

    e = discord.Embed(
        title="🤖  meanings — Informations",
        description=(f"```ansi\n"
                     f"\u001b[1;36m╔══════════════════════════════╗\n"
                     f"║      MEANINGS BOT v4.0       ║\n"
                     f"╚══════════════════════════════╝\u001b[0m\n```"),
        color=C["info"])
    e.add_field(name="📌  Version", value="```\nv4.0\n```", inline=True)
    e.add_field(name="⏱️  Uptime", value=f"```\n{h}h {m:02d}m {s:02d}s\n```", inline=True)
    e.add_field(name="🏓  Latence", value=f"```\n{lat}ms {lat_indicator}\n```", inline=True)
    e.add_field(name="📚  Dictionnaires",
        value=(f"🇫🇷 `{len(ALL_FR):,}` mots FR\n"
               f"🇬🇧 `{len(ALL_EN):,}` mots EN\n"
               f"🌍 `{len(ALL_CITIES):,}` villes\n"
               f"🎨 `{len(THEMES)}` thèmes"),
        inline=True)
    e.add_field(name="⚙️  Configuration",
        value=(f"⚡ Parallèle : `{CONFIG['parallel']}`\n"
               f"⏳ Délai : `{CONFIG['check_delay']}s`\n"
               f"📊 Max résultats : `{CONFIG['max_results']}`"),
        inline=True)
    e.add_field(name="🔑  Tokens", value=tk_status, inline=True)
    e.add_field(name=SEPARATOR_FANCY,
        value=f"💻 `{TOTAL_CMDS}` commandes · `{len(HELP_CATEGORIES)}` catégories",
        inline=False)
    e.timestamp = datetime.now(timezone.utc)
    e.set_footer(text="✦ meanings v4.0")
    await ctx.send(embed=e)


@bot.command(name="ping")
async def cmd_ping(ctx):
    lat = round(bot.latency * 1000)
    color = C["check"] if lat < 100 else C["warn"] if lat < 300 else C["error"]
    qual = "Excellent" if lat < 50 else "Bon" if lat < 100 else "Moyen" if lat < 200 else "Lent" if lat < 400 else "Très lent"
    bar = gradient_bar(max(0, 500 - lat), 500, 10)
    e = discord.Embed(
        title="🏓  Pong !",
        description=(f"```\n{bar}  {lat}ms\n```\n"
                     f"> {status_dot('online' if lat < 100 else 'warning' if lat < 300 else 'error')} "
                     f"Qualité : **{qual}**"),
        color=color)
    e.timestamp = datetime.now(timezone.utc)
    e.set_footer(text="✦ meanings · ping")
    await ctx.send(embed=e)


@bot.command(name="resetrate")
async def cmd_resetrate(ctx):
    """Reset manuel du cooldown 429 sur la route pomelo."""
    old = max(0, int(RATE["until"] - time.time()))
    RATE["until"] = 0.0
    if old > 0:
        desc = f"> Cooldown de `{old}s` annulé. Tu peux relancer tes scans."
    else:
        desc = "> Aucun cooldown actif — déjà libre."
    await ctx.send(embed=make_embed("✅  Rate reset", desc, C["check"]))


@bot.command(name="uptime")
async def cmd_uptime(ctx):
    h, m, s = _uptime()
    total_sec = h * 3600 + m * 60 + s
    bar = gradient_bar(min(total_sec, 86400), 86400, 14)
    e = discord.Embed(
        title="⏱️  Uptime",
        description=(f"```\n{bar}\n{h}h {m:02d}m {s:02d}s\n```\n"
                     f"> {status_dot('online')} En ligne depuis `{fmt_duration(total_sec)}`"),
        color=C["info"])
    e.timestamp = datetime.now(timezone.utc)
    e.set_footer(text="✦ meanings · uptime")
    await ctx.send(embed=e)


@bot.command(name="version")
async def cmd_version(ctx):
    e = discord.Embed(
        title="📌  meanings — Version",
        description=(f"```ansi\n"
                     f"\u001b[1;36m  v4.0 — Enhanced UI Edition\u001b[0m\n```\n"
                     f"> 💻 `{TOTAL_CMDS}` commandes · 🎨 `{len(THEMES)}` thèmes\n"
                     f"> 📚 `{len(ALL_FR) + len(ALL_EN):,}` mots · 🔄 Multi-token"),
        color=C["info"])
    e.timestamp = datetime.now(timezone.utc)
    e.set_footer(text="✦ meanings v4.0")
    await ctx.send(embed=e)


@bot.command(name="config")
async def cmd_config(ctx):
    dict_state = "✅ ON" if CONFIG.get("dict_only", True) else "❌ OFF"
    tkn_count = len(_USER_TOKENS)
    tkn_dot = status_dot("online") if tkn_count > 0 else status_dot("offline")
    checks_min = round(60 / CONFIG["check_delay"] * CONFIG["parallel"])
    e = discord.Embed(
        title="⚙️  Configuration",
        description=f"```ansi\n\u001b[1;33m{'═' * 28}\n    CONFIG ACTUELLE\n{'═' * 28}\u001b[0m\n```",
        color=C["info"])
    e.add_field(name="🔢  MAX_RESULTS", value=f"```\n{CONFIG['max_results']}\n```", inline=True)
    e.add_field(name="⏱️  CHECK_DELAY", value=f"```\n{CONFIG['check_delay']}s\n```", inline=True)
    e.add_field(name="🔀  PARALLEL", value=f"```\n{CONFIG['parallel']}\n```", inline=True)
    e.add_field(name="📖  DICT_ONLY", value=f"{dict_state}", inline=True)
    e.add_field(name="🔄  TOKENS", value=f"{tkn_dot} `{tkn_count}` token(s)", inline=True)
    e.add_field(name="⚡  Vitesse", value=f"~`{checks_min}` checks/min", inline=True)
    e.timestamp = datetime.now(timezone.utc)
    e.set_footer(text="✦ meanings · +setmax / +setdelay / +setparallel / +dictonly")
    await ctx.send(embed=e)


@bot.command(name="apistatus")
async def cmd_apistatus(ctx):
    msg = await ctx.send(embed=make_embed(description=scan_header("Test API Discord", "📡"), footer="apistatus"))
    t0 = time.time()
    async with aiohttp.ClientSession() as session:
        try:
            async with session.get("https://discord.com/api/v9/gateway", timeout=aiohttp.ClientTimeout(total=5)) as r:
                lat = round((time.time() - t0) * 1000)
                if r.status == 200:
                    q = "Excellent" if lat < 50 else "Bon" if lat < 150 else "Moyen" if lat < 300 else "Lent"
                    dot = status_dot("online") if lat < 150 else status_dot("idle") if lat < 300 else status_dot("dnd")
                    e = discord.Embed(
                        title=f"{dot}  API Discord — OK",
                        description=(f"```diff\n+ Gateway : {lat}ms ({q})\n+ Status  : {r.status}\n```"),
                        color=C["check"])
                else:
                    e = discord.Embed(title=f"{status_dot('idle')}  API Discord — Dégradée",
                        description=f"```diff\n- Status : {r.status}\n```", color=C["warn"])
        except Exception as ex:
            e = discord.Embed(title=f"{status_dot('offline')}  API Discord — Hors ligne",
                description=f"```\n{ex}\n```", color=C["error"])
    e.timestamp = datetime.now(timezone.utc)
    e.set_footer(text="✦ meanings · apistatus")
    await msg.edit(embed=e)


@bot.command(name="status")
async def cmd_status(ctx):
    h, m, s = _uptime()
    lat = round(bot.latency * 1000)
    q = "Excellent" if lat < 100 else "Bon" if lat < 200 else "Moyen" if lat < 400 else "Lent"
    dot = status_dot("online") if lat < 150 else status_dot("idle") if lat < 300 else status_dot("dnd")
    color = C["check"] if lat < 100 else C["warn"] if lat < 300 else C["error"]
    e = discord.Embed(
        title=f"{dot}  Bot en ligne",
        description=f"> Latence `{lat}ms` — {q}",
        color=color)
    e.add_field(name="🏓  Ping", value=f"```\n{lat}ms\n```", inline=True)
    e.add_field(name="⏱️  Uptime", value=f"```\n{h}h {m:02d}m\n```", inline=True)
    e.add_field(name="📊  Scans", value=f"```\n{STATS['scans']:,}\n```", inline=True)
    e.timestamp = datetime.now(timezone.utc)
    e.set_footer(text="✦ meanings · status")
    await ctx.send(embed=e)


@bot.command(name="dico")
async def cmd_dico(ctx):
    total = len(ALL_FR) + len(ALL_EN) + len(ALL_CITIES)
    e = discord.Embed(
        title="📚  Dictionnaires",
        description=f"```ansi\n\u001b[1;32m{'═' * 28}\n   {fmt_number(total)} ENTRÉES CHARGÉES\n{'═' * 28}\u001b[0m\n```",
        color=C["info"])
    e.add_field(name="🇫🇷  Français", value=f"```\n{len(ALL_FR):,} mots\n```", inline=True)
    e.add_field(name="🇬🇧  Anglais", value=f"```\n{len(ALL_EN):,} mots\n```", inline=True)
    e.add_field(name="🌍  Villes", value=f"```\n{len(ALL_CITIES):,}\n```", inline=True)
    e.add_field(name="🎨  Thèmes", value=f"> `{len(THEMES)}` thèmes dispo — `+themes`", inline=False)
    e.timestamp = datetime.now(timezone.utc)
    e.set_footer(text="✦ meanings · dico")
    await ctx.send(embed=e)


@bot.command(name="themes")
async def cmd_themes(ctx):
    names = sorted(THEMES.keys())
    lines = [f"> `+{n}`" for n in names]
    third = math.ceil(len(lines) / 3)
    e = discord.Embed(
        title=f"🎨  Thèmes — {len(names)} disponibles",
        description=f"> Utilise `+<theme>` pour lancer un scan thématique",
        color=C["info"])
    for i in range(3):
        chunk = lines[i * third:(i + 1) * third]
        if chunk: e.add_field(name="​", value="\n".join(chunk), inline=True)
    e.timestamp = datetime.now(timezone.utc)
    e.set_footer(text="✦ meanings · themes")
    await ctx.send(embed=e)


@bot.command(name="commands")
async def cmd_commands(ctx):
    e = discord.Embed(
        title=f"⌨️  {TOTAL_CMDS} Commandes",
        description=f"```ansi\n\u001b[1;36m{'═' * 28}\n   CATÉGORIES\n{'═' * 28}\u001b[0m\n```",
        color=C["info"])
    for key, cat in HELP_CATEGORIES.items():
        e.add_field(name=f"{cat['emoji']} {cat['label']}", value=f"`{len(cat['cmds'])} cmds`", inline=True)
    e.timestamp = datetime.now(timezone.utc)
    e.set_footer(text="✦ meanings · +helpall")
    await ctx.send(embed=e)


@bot.command(name="about")
async def cmd_about(ctx):
    h, m, _ = _uptime()
    total_words = len(ALL_FR) + len(ALL_EN) + len(ALL_CITIES)
    e = discord.Embed(
        title="✦  meanings",
        description=(f"```ansi\n\u001b[1;35m{'═' * 30}\n"
                     f"   MEANINGS — PSEUDO FINDER\n"
                     f"{'═' * 30}\u001b[0m\n```\n"
                     f"> Bot de recherche de pseudos et vanity Discord\n\n"
                     f"⌨️ **{TOTAL_CMDS}** commandes · Préfixe `+`\n"
                     f"📚 **{fmt_number(total_words)}** mots · `{len(THEMES)}` thèmes\n"
                     f"⏱️ Uptime `{h}h {m:02d}m`"),
        color=C["info"])
    e.timestamp = datetime.now(timezone.utc)
    e.set_footer(text="✦ meanings v4.0 · +help")
    await ctx.send(embed=e)


@bot.command(name="ratelimit")
async def cmd_ratelimit(ctx):
    delay, parallel = CONFIG["check_delay"], CONFIG["parallel"]
    cpm = round(60 / delay * parallel)
    speed_bar = gradient_bar(min(cpm, 200), 200, 10)
    e = discord.Embed(
        title="⚡  Rate Limit",
        description=f"> Vitesse actuelle : ~`{cpm}` checks/min\n{speed_bar}",
        color=C["cooldown"])
    e.add_field(name="⏱️  Délai", value=f"```\n{delay}s\n```", inline=True)
    e.add_field(name="🔀  Parallèle", value=f"```\n{parallel}\n```", inline=True)
    e.add_field(name="📊  Checks/min", value=f"```\n~{cpm}\n```", inline=True)
    e.add_field(name="💡  Conseil", value="> 429 ? → `+setdelay 0.5` ou `+snail`", inline=False)
    e.timestamp = datetime.now(timezone.utc)
    e.set_footer(text="✦ meanings · ratelimit")
    await ctx.send(embed=e)


# ═══════════════════════════════════════════════════════════════════════════════
#  🛡️ ADMIN
# ═══════════════════════════════════════════════════════════════════════════════

def is_owner(ctx):
    if ctx.author.id == OWNER_ID: return True
    return bool(ctx.guild and ctx.author.guild_permissions.administrator)


async def _deny(ctx):
    await ctx.send(embed=make_embed("❌  Admin only", "", C["error"]))


@bot.command(name="setmax")
async def cmd_setmax(ctx, n: int = None):
    if not is_owner(ctx): return await _deny(ctx)
    if not n or not (1 <= n <= 50):
        await ctx.send(embed=_usage("setmax <1-50>")); return
    CONFIG["max_results"] = n
    await ctx.send(embed=make_embed("✅  Mis à jour", f"> MAX_RESULTS = `{n}`", C["admin"]))


@bot.command(name="setdelay")
async def cmd_setdelay(ctx, n: float = None):
    if not is_owner(ctx): return await _deny(ctx)
    if n is None or not (0.05 <= n <= 5.0):
        await ctx.send(embed=_usage("setdelay <0.05-5.0>")); return
    CONFIG["check_delay"] = n
    await ctx.send(embed=make_embed("✅  Mis à jour", f"> CHECK_DELAY = `{n}s`", C["admin"]))


@bot.command(name="setparallel")
async def cmd_setparallel(ctx, n: int = None):
    if not is_owner(ctx): return await _deny(ctx)
    if not n or not (1 <= n <= 20):
        await ctx.send(embed=_usage("setparallel <1-20>")); return
    CONFIG["parallel"] = n
    await ctx.send(embed=make_embed("✅  Mis à jour", f"> PARALLEL = `{n}`", C["admin"]))


@bot.command(name="dictonly", aliases=["dictionnaire", "dicomode"])
async def cmd_dictonly(ctx, state: str = None):
    """Active/désactive le mode dictionnaire pur (que des vrais mots, pas de combos)."""
    if not is_owner(ctx): return await _deny(ctx)
    if state is None:
        # toggle
        CONFIG["dict_only"] = not CONFIG.get("dict_only", True)
    elif state.lower() in ("on", "true", "1", "oui"):
        CONFIG["dict_only"] = True
    elif state.lower() in ("off", "false", "0", "non"):
        CONFIG["dict_only"] = False
    else:
        await ctx.send(embed=_usage("dictonly [on/off]")); return
    icon = "✅" if CONFIG["dict_only"] else "❌"
    desc = ("> Les scans ne renvoient que des **vrais mots de dictionnaire**."
            if CONFIG["dict_only"] else
            "> Les scans génèrent aussi des combos, suffixes numériques, etc.")
    await ctx.send(embed=make_embed(f"📖  Mode dictionnaire : {icon}", desc, C["admin"]))


@bot.command(name="scanfr")
async def cmd_scanfr(ctx, limit: int = 15):
    """Scan de vrais mots français uniquement (dictionnaire pur, pas de combo)."""
    if not USER_TOKEN:
        await ctx.send(embed=token_missing_embed()); return
    await run_scan(ctx, ALL_FR, "Dico FR", C["fr"], "🇫🇷", limit=limit,
                   min_len=3, max_len=16, speed=CONFIG["check_delay"])


@bot.command(name="scanen")
async def cmd_scanen(ctx, limit: int = 15):
    """Scan de vrais mots anglais uniquement (dictionnaire pur, pas de combo)."""
    if not USER_TOKEN:
        await ctx.send(embed=token_missing_embed()); return
    await run_scan(ctx, ALL_EN, "Dico EN", C["en"], "🇬🇧", limit=limit,
                   min_len=3, max_len=16, speed=CONFIG["check_delay"])


@bot.command(name="scandict", aliases=["scandico"])
async def cmd_scandict(ctx, limit: int = 15):
    """Scan FR + EN : uniquement des vrais mots de dictionnaire."""
    if not USER_TOKEN:
        await ctx.send(embed=token_missing_embed()); return
    combined = ALL_FR + ALL_EN
    await run_scan(ctx, combined, "Dico FR+EN", C["mix"], "📖", limit=limit,
                   min_len=3, max_len=16, speed=CONFIG["check_delay"])


@bot.command(name="resetstats")
async def cmd_resetstats(ctx):
    if not is_owner(ctx): return await _deny(ctx)
    STATS.update({"scans": 0, "found": 0, "checked": 0, "commands": 0})
    await ctx.send(embed=make_embed("✅  Stats réinitialisées", "", C["admin"]))


@bot.command(name="clearwatchlist")
async def cmd_clearwatchlist(ctx):
    if not is_owner(ctx): return await _deny(ctx)
    n = len(WATCHLIST)
    WATCHLIST.clear()
    await ctx.send(embed=make_embed("✅  Watchlist vidée", f"> {n} entrée(s) supprimée(s).", C["admin"]))


@bot.command(name="blacklistadd")
async def cmd_blacklistadd(ctx, *, mot: str = None):
    if not is_owner(ctx): return await _deny(ctx)
    if not mot:
        await ctx.send(embed=_usage("blacklistadd <mot>")); return
    VANITY_BLACKLIST.add(mot.lower().strip())
    await ctx.send(embed=make_embed("✅  Ajouté", f"> `{mot}` ajouté à la blacklist.", C["admin"]))


@bot.command(name="blacklistremove")
async def cmd_blacklistremove(ctx, *, mot: str = None):
    if not is_owner(ctx): return await _deny(ctx)
    if not mot:
        await ctx.send(embed=_usage("blacklistremove <mot>")); return
    VANITY_BLACKLIST.discard(mot.lower().strip())
    await ctx.send(embed=make_embed("✅  Retiré", f"> `{mot}` retiré de la blacklist.", C["admin"]))


@bot.command(name="blacklistshow")
async def cmd_blacklistshow(ctx):
    if not is_owner(ctx): return await _deny(ctx)
    items = sorted(VANITY_BLACKLIST)
    e = discord.Embed(title=f"🚫  Blacklist — {len(items)} mots",
        description=", ".join(f"`{w}`" for w in items[:50]), color=C["admin"])
    e.set_footer(text="meanings · blacklist")
    await ctx.send(embed=e)


# ═══════════════════════════════════════════════════════════════════════════════
#  ❓ HELP
# ═══════════════════════════════════════════════════════════════════════════════

def _lenrows():
    rar = {3:"🔴 Extrêmement rares",4:"🟠 Très rares",5:"🟡 Rares",6:"🟢 Peu communs",7:"🔵 Communs",8:"⚪ Fréquents"}
    return [(f"+len{n} [n] / +{n}c [n] / +{n}l [n]", f"Pseudos de {n} chars {rar.get(n, '')}".strip()) for n in range(3, 13)]


HELP_CATEGORIES = {
    "scan": {"emoji": "🔍", "label": "Scan Pseudos", "cmds": [
        ("+meaningfr [n]","Scan pseudos français"),("+meaningfr2 [n]","Scan FR — autre lot"),
        ("+frshort [n]","FR courts"),("+frlong [n]","FR longs"),("+fraesthetic [n]","FR aesthetic"),("+frleet [n]","FR l33t"),
        ("+meaningen [n]","Scan pseudos anglais"),("+meaningen2 [n]","Scan EN — autre lot"),
        ("+enshort [n]","EN courts"),("+enlong [n]","EN longs"),("+enaesthetic [n]","EN aesthetic"),("+enleet [n]","EN l33t"),
        ("+meaningmix [n]","Mix FR + EN"),("+short [n]","Courts"),("+medium [n]","Moyens"),("+long [n]","Longs"),
        ("+og [n]","OG 4-6 chars"),("+og3 [n]","OG 3 chars"),("+aesthetic [n]","Aesthetic"),("+leet [n]","L33t"),
        ("+underscore [n]","Underscore"),("+lucky","1 pseudo dispo"),("+turbo [n]","Ultra rapide"),
        ("+snail [n]","Lent"),("+burst [n]","50 candidats"),("+deep [n]","200 candidats"),
        ("+mega [n]","300 candidats"),("+ultra [n]","400 candidats"),("+blitz [n]","Vitesse max"),
        ("+hyper [n]","0.15s"),("+flash [n]","0.2s"),("+rapid [n]","0.25s"),("+crawl [n]","2s"),
        ("+checkrare [n]","Rares 3-5 chars"),
    ]},
    "longueur": {"emoji": "🔢", "label": "Longueur Exacte", "cmds": _lenrows()},
    "generation": {"emoji": "🎲", "label": "Générateurs & Patterns", "cmds": [
        ("+adjnoun [n]","adjectif+nom"),("+coloranimal [n]","couleur+animal"),("+doubleword [n]","mot+mot courts"),
        ("+prefixword [n]","préfixe+mot"),("+wordsuffix [n]","mot+suffixe"),("+wordnumber [n]","mot+chiffre"),
        ("+novowel [n]","sans voyelles"),("+palindrome [n]","palindromes"),("+mirror [n]","miroirs"),
        ("+double [n]","mot répété"),("+initials [n]","initiales"),
        ("+streamer [n]","streamer"),("+artist [n]","artiste"),("+hacker [n]","hacker"),
        ("+developer [n]","dev"),("+designer [n]","design"),("+creator [n]","créateur"),
    ]},
    "multilingue": {"emoji": "🌍", "label": "Multilingue", "cmds": [
        (f"+meaning{c} [n]", f"Pseudos {c.upper()}") for c in ("de","es","it","pt","nl","pl","sv","no","jp","ko","ar","ru")]},
    "themes": {"emoji": "🎨", "label": "Thèmes Pseudos", "cmds": [(f"+{t[0]} [n]", t[2].title()) for t in _THEME_SCANS]},
    "vanity": {"emoji": "🔗", "label": "Vanity URLs", "cmds": [
        ("+vanityfr [n]","FR"),("+vanityen [n]","EN"),("+vanitymix [n]","Mix"),("+vanitycity [n]","Villes"),
        ("+vanityshort [n]","Courts"),("+vanityog [n]","OG"),("+luckyvanity","1 vanity dispo"),
        ("+vanitymega [n]","300 candidats"),("+vanitydeep [n]","200 candidats"),("+vanitycolor [n]","Couleurs"),
    ] + [(f"+{t[0]} [n]", f"Vanity {t[2].title()}") for t in _VANITY_THEMES]},
    "check": {"emoji": "🔎", "label": "Check & Vérification", "cmds": [
        ("+check <pseudo>","Dispo d'un pseudo"),("+checkvanity <code>","Dispo d'une vanity"),
        ("+checkall <mot>","Pseudo ET vanity"),("+available <pseudo>","Alias de +check"),
        ("+taken <pseudo>","Pseudo PRIS ?"),("+checkstats <pseudo>","Analyse"),("+checkscore <pseudo>","Score OG"),
        ("+checklist mot1 mot2...","Jusqu'à 10 pseudos"),("+checkbulk ...","Alias checklist"),
        ("+checklistvanity code...","Jusqu'à 10 vanity"),("+checkrandom [n]","Aléatoires"),
        ("+recheck","Recheck watchlist"),("+snipe <pseudo>","Surveillance 30min"),
    ]},
    "outils": {"emoji": "🛠️", "label": "Outils & Génération", "cmds": [
        ("+style <mot>","Variantes style"),("+combine mot1 mot2","Combos"),("+suggest <mot>","Suggestions"),
        ("+from <mot>","Pseudos depuis un mot"),("+prefix <pfx>","Scan préfixe"),("+suffix <sfx>","Scan suffixe"),
        ("+contains <lettres>","Scan contenant"),
        ("+4cfull [n|reset]","Sweep 4 chars a-z 0-9 _ . (2,08 M)"),("+5cfull [n|reset]","Sweep 5 chars (60 M)"),
        ("+6cfull [n|reset]","Sweep 6 chars (2,18 Md)"),("+allfull [n|reset]","Sweep unique 2-6 chars (3,09 Md)"),("+sweepstatus","Progression des sweeps"),
    ]},
    "watch": {"emoji": "👀", "label": "Surveillance (Watch)", "cmds": [
        ("+watch <pseudo>","Surveille (6h)"),("+watchvanity <code>","Surveille une vanity"),
        ("+snipe <pseudo>","Surveille (30min)"),("+unwatch <pseudo>","Arrête"),("+watchlist","Ta watchlist"),
        ("+watchpause <pseudo>","Pause"),("+watchresume <pseudo>","Reprise"),("+watchstatus","Statut"),
        ("+watchcount","Compteur"),("+watchexport","Export"),("+recheck","Check immédiat"),
    ]},
    "favoris": {"emoji": "⭐", "label": "Favoris", "cmds": [
        ("+fav <pseudo>","Ajoute"),("+unfav <pseudo>","Retire"),("+favlist","Liste"),("+checkfavs","Check dispo"),
        ("+favnote <pseudo> <note>","Note"),("+favtag <pseudo> <tag>","Tag"),("+favfilter <tag>","Filtre"),
        ("+favexport","Export"),("+favclear","Vide tout"),
    ]},
    "stats": {"emoji": "📊", "label": "Stats Personnelles", "cmds": [
        ("+mystats","Stats"),("+myprofile","Profil"),("+mybest","Meilleur pseudo"),("+myrank","Rang"),
        ("+myscore","Score"),("+mytime","Activité"),("+history","Historique"),("+myhistory","Alias history"),
        ("+leaderboard","Top 10"),("+serverleaderboard","Alias leaderboard"),("+serverstats","Stats serveur"),
        ("+globalstats","Alias serverstats"),("+serverrecord","Record serveur"),
    ]},
    "bot": {"emoji": "🤖", "label": "Infos Bot", "cmds": [
        ("+stats","Stats globales"),("+botinfo","Infos"),("+ping","Latence"),("+uptime","Uptime"),
        ("+version","Version"),("+config","Config"),("+dico","Dicos"),("+themes","Thèmes"),
        ("+commands","Nb de commandes"),("+about","À propos"),("+ratelimit","Rate limit"),("+status","Statut"),
        ("+apistatus","API Discord"),("+help [cat]","Aide"),("+helpall","Tout"),
    ]},
    "admin": {"emoji": "🛡️", "label": "Admin", "cmds": [
        ("+setmax <n>","Max résultats"),("+setdelay <n>","Délai"),("+setparallel <n>","Parallèle"),
        ("+resetstats","Reset stats"),("+clearwatchlist","Vide watchlist"),("+blacklistadd <mot>","Blacklist +"),
        ("+blacklistremove <mot>","Blacklist -"),("+blacklistshow","Blacklist"),
    ]},
}


import difflib

# ── Style "Help" : accueil + menu déroulant, pages Précédent / Suivant ───────
_ARG_RE = re.compile(r"\s+(\[|<|mot\d|\S*\.\.\.).*$")


def _cmd_names(usage):
    """'+check <pseudo>' -> ['+check'] · '+len3 [n] / +3c [n]' -> ['+len3', '+3c']"""
    out = []
    for part in usage.split(" / "):
        n = _ARG_RE.sub("", part.strip()).strip()
        if n:
            out.append(n)
    return out or [usage.strip()]


def _chip_names(cat):
    seen, out = set(), []
    for usage, _ in cat["cmds"]:
        n = _cmd_names(usage)[0]
        if n not in seen:
            seen.add(n)
            out.append(n)
    return out


def _find_cmd(query):
    q = query.lower().lstrip("+").strip()
    for key, cat in HELP_CATEGORIES.items():
        for usage, desc in cat["cmds"]:
            names = [n.lstrip("+").lower() for n in _cmd_names(usage)]
            if q in names:
                return key, cat, usage, desc, _cmd_names(usage)
    return None


def _build_help_home_embed():
    lines = "\n".join(f"{c['emoji']} `{len(c['cmds']):02d}` **{c['label']}**" for c in HELP_CATEGORIES.values())
    e = discord.Embed(
        title="📖  Help — meanings",
        description=(
            f"```ansi\n"
            f"\u001b[1;35m{'═' * 32}\n"
            f"    SYSTÈME D'AIDE\n"
            f"{'═' * 32}\u001b[0m\n```\n"
            f"💻 `{TOTAL_CMDS}` commandes · Préfixe : `+`\n\n"
            f"{lines}\n\n"
            f"{SEPARATOR_DOTS}\n"
            f"`+help <commande>` · `+help <catégorie>` · `+help all`"),
        color=C["info"])
    e.timestamp = datetime.now(timezone.utc)
    e.set_footer(text="✦ meanings · help")
    return e


def _pack(blocks, budget=3600):
    pages, cur = [], ""
    for b in blocks:
        if cur and len(cur) + len(b) + 2 > budget:
            pages.append(cur)
            cur = b
        else:
            cur = f"{cur}\n\n{b}" if cur else b
    if cur:
        pages.append(cur)
    return pages


def _build_cat_pages(key):
    """Catégorie détaillée : `usage` — description."""
    cat = HELP_CATEGORIES[key]
    lines = [f"`{u}` — {d}" for u, d in cat["cmds"]]
    pages, cur = [], ""
    for ln in lines:
        if cur and len(cur) + len(ln) + 1 > 3600:
            pages.append(cur)
            cur = ln
        else:
            cur = f"{cur}\n{ln}" if cur else ln
    if cur:
        pages.append(cur)
    out = []
    for i, p in enumerate(pages):
        e = discord.Embed(title=f"{cat['emoji']}  {cat['label']} ({len(cat['cmds'])})", description=p, color=C["info"])
        e.set_footer(text=f"✦ {cat['label']} · page {i + 1}/{len(pages)}")
        out.append(e)
    return out


def _build_all_pages():
    """Toutes les catégories en listes de puces compactes (comme =help all)."""
    blocks = []
    for key, cat in HELP_CATEGORIES.items():
        total = len(cat["cmds"])
        chunks, cur = [], ""
        for n in _chip_names(cat):
            chip = f"`{n}`"
            add = chip if not cur else f", {chip}"
            if len(cur) + len(add) > 1500:
                chunks.append(cur)
                cur = chip
            else:
                cur += add
        if cur:
            chunks.append(cur)
        for i, ch in enumerate(chunks):
            blocks.append(f"**{cat['label']} ({total})**{' · suite' if i else ''}\n{ch}")
    pages = _pack(blocks)
    out = []
    for i, p in enumerate(pages):
        e = discord.Embed(title="Help - meanings", description=p, color=C["info"])
        e.set_footer(text=f"✦ Commandes · page {i + 1}/{len(pages)}")
        out.append(e)
    return out


class HelpSelect(discord.ui.Select):
    def __init__(self, current="home"):
        opts = [discord.SelectOption(label="Accueil", value="home", emoji="🏠", default=(current == "home"))]
        for k, c in HELP_CATEGORIES.items():
            opts.append(discord.SelectOption(label=c["label"][:100], value=k, emoji=c["emoji"],
                                             description=f"{len(c['cmds'])} commandes", default=(current == k)))
        super().__init__(placeholder="Accueil", min_values=1, max_values=1, options=opts[:25], row=0)

    async def callback(self, interaction: discord.Interaction):
        old = self.view
        val = self.values[0]
        if val == "home":
            embed, pages = _build_help_home_embed(), None
        else:
            pages = _build_cat_pages(val)
            embed = pages[0]
        new = HelpView(old.author_id, pages, 0, val)
        new.message = interaction.message
        old.stop()
        await interaction.response.edit_message(embed=embed, view=new)


class HelpView(discord.ui.View):
    def __init__(self, author_id, pages=None, page=0, current="home"):
        super().__init__(timeout=180)
        self.author_id, self.pages, self.page, self.message = author_id, pages, page, None
        self.add_item(HelpSelect(current))
        if pages and len(pages) > 1:
            self.prev = discord.ui.Button(label="Précédent", style=discord.ButtonStyle.secondary, row=1)
            self.next = discord.ui.Button(label="Suivant", style=discord.ButtonStyle.primary, row=1)
            self.prev.callback, self.next.callback = self._prev, self._next
            self.add_item(self.prev)
            self.add_item(self.next)
            self._sync()

    def _sync(self):
        self.prev.disabled = (self.page <= 0)
        self.next.disabled = (self.page >= len(self.pages) - 1)

    async def _prev(self, interaction: discord.Interaction):
        self.page = max(0, self.page - 1)
        self._sync()
        await interaction.response.edit_message(embed=self.pages[self.page], view=self)

    async def _next(self, interaction: discord.Interaction):
        self.page = min(len(self.pages) - 1, self.page + 1)
        self._sync()
        await interaction.response.edit_message(embed=self.pages[self.page], view=self)

    async def interaction_check(self, interaction: discord.Interaction) -> bool:
        if interaction.user.id != self.author_id:
            await interaction.response.send_message("Ce menu n'est pas le tien — fais `+help` toi-même.", ephemeral=True)
            return False
        return True

    async def on_timeout(self):
        for item in self.children:
            item.disabled = True
        if self.message:
            try: await self.message.edit(view=self)
            except Exception: pass


async def _send_help(ctx, embed, view):
    view.message = await ctx.send(embed=embed, view=view)


@bot.command(name="help")
async def cmd_help(ctx, *, query: str = None):
    if not query:
        await _send_help(ctx, _build_help_home_embed(), HelpView(ctx.author.id)); return
    q = query.strip().lower().lstrip("+")
    if q in ("all", "tout", "full"):
        pages = _build_all_pages()
        await _send_help(ctx, pages[0], HelpView(ctx.author.id, pages, 0, "home")); return
    if q in HELP_CATEGORIES:
        pages = _build_cat_pages(q)
        await _send_help(ctx, pages[0], HelpView(ctx.author.id, pages, 0, q)); return
    found = _find_cmd(q)
    if found:
        key, cat, usage, desc, names = found
        e = discord.Embed(title=f"Help - {names[0]}", color=C["info"])
        e.add_field(name="Usage", value=f"`{usage}`", inline=False)
        e.add_field(name="Description", value=desc or "—", inline=False)
        e.add_field(name="Catégorie", value=f"{cat['emoji']} {cat['label']} (`+help {key}`)", inline=False)
        if len(names) > 1:
            e.add_field(name="Alias", value=" · ".join(f"`{n}`" for n in names[1:]), inline=False)
        e.set_footer(text="✦ meanings · <> obligatoire · [] optionnel")
        await ctx.send(embed=e); return
    pool = list(HELP_CATEGORIES) + [n.lstrip("+") for c in HELP_CATEGORIES.values() for n in _chip_names(c)]
    close = difflib.get_close_matches(q, pool, n=5, cutoff=0.6)
    hint = ("\nPeut-être : " + " · ".join(f"`{x}`" for x in close)) if close else ""
    await ctx.send(embed=make_embed("❌  Commande introuvable",
        f"> Aucune commande ou catégorie nommée `{q}`.{hint}\n> `+help` pour l'accueil.", C["error"]))


@bot.command(name="helpall")
async def cmd_helpall(ctx, section: str = None, page: int = 1):
    if section and section.lower() in HELP_CATEGORIES:
        pages = _build_cat_pages(section.lower())
        pg = max(0, min(page - 1, len(pages) - 1))
        await _send_help(ctx, pages[pg], HelpView(ctx.author.id, pages, pg, section.lower())); return
    pages = _build_all_pages()
    pg = max(0, min(page - 1, len(pages) - 1))
    await _send_help(ctx, pages[pg], HelpView(ctx.author.id, pages, pg, "home"))


# ═══════════════════════════════════════════════════════════════════════════════
#  ⚡ AUTOSWEEP — Sweep continu +allfull sans relance manuelle
# ═══════════════════════════════════════════════════════════════════════════════

_AUTO_STATE = {
    "running":   False,
    "task":      None,
    "channel":   None,
    "chunk":     500,       # combos testées par itération interne
    "interval":  0.3,       # secondes entre chaque check (respecte rate limit)
    "report_every": 5,      # rapport Discord tous les N chunks
    "found_total": 0,
    "iter_count":  0,
    "start_ts":    0.0,
}


async def _autosweep_loop(channel, chunk_size: int):
    """Boucle principale — tourne jusqu'à _AUTO_STATE['running'] == False."""
    state     = _AUTO_STATE
    all_state = _ALL_STATE           # partagé avec +allfull
    total     = all_state["total"]
    found_session = []
    report_buf    = []

    while state["running"]:
        offset = all_state["offset"]

        # Sweep terminé
        if offset >= total:
            e = discord.Embed(
                title="✅  AutoSweep — Terminé !",
                description=(f"> Toutes les `{total:,}` combos ont été parcourues.\n"
                             f"> Pseudos trouvés cette session : `{state['found_total']}`\n"
                             f"> Utilise `+allreset` puis `+autosweep start` pour recommencer."),
                color=C["check"])
            try: await channel.send(embed=e)
            except Exception: pass
            state["running"] = False
            break

        # Rate limit global en cours → attente
        wait = RATE["until"] - time.time()
        if wait > 0:
            try:
                await channel.send(embed=make_embed(
                    "⏳  AutoSweep — Rate limit",
                    f"> Pause ~`{int(wait)}s` imposée par Discord.",
                    C["warn"]))
            except Exception: pass
            await asyncio.sleep(max(wait, 1))
            continue

        # Localise la tranche
        length, local, base = _all_locate(offset)
        if length is None:
            all_state["offset"] = total
            continue

        size = min(chunk_size, len(_CHARS_FULL) ** length - local)
        candidates, idxs = _gen_valid_chunk(local, size, length, _CHARS_FULL)
        if not candidates:
            all_state["offset"] = offset + size
            continue

        # Scan de la tranche
        found_chunk = []
        checked     = 0
        limited     = False
        sem = asyncio.Semaphore(CONFIG["parallel"])

        async def _check(session, target):
            nonlocal checked, limited
            if limited: return
            async with sem:
                if limited: return
                await asyncio.sleep(state["interval"])
                result = await check_available(session, target)
                if result == "RATE_LIMITED":
                    limited = True
                    return
                if result == "INVALID_TOKEN":
                    limited = True
                    return
                checked += 1
                if result is True:
                    found_chunk.append(target)
                    STATS["found"] += 1

        async with aiohttp.ClientSession() as session:
            tasks = [asyncio.create_task(_check(session, t)) for t in candidates]
            await asyncio.gather(*tasks)

        # Avance le pointeur
        if checked:
            all_state["offset"] = base + idxs[min(checked, len(idxs)) - 1] + 1
        elif limited:
            # Bloqué → attente avant retry
            await asyncio.sleep(5)
            continue

        # Accumule résultats
        found_session.extend(found_chunk)
        report_buf.extend(found_chunk)
        state["found_total"] += len(found_chunk)
        state["iter_count"]  += 1

        # Rapport périodique
        if state["iter_count"] % state["report_every"] == 0 or found_chunk:
            new_off = all_state["offset"]
            pct     = new_off / total * 100
            elapsed = time.time() - state["start_ts"]
            speed   = new_off / elapsed if elapsed > 0 else 0

            eta_s   = int((total - new_off) / speed) if speed > 0 else 0
            eta_str = (f"{eta_s // 3600}h {(eta_s % 3600) // 60}m"
                       if eta_s < 86400 * 30 else "∞")

            lines = "\n".join(f"> `{p}`" for p in report_buf[-10:]) if report_buf else "> aucun nouveau"
            e = discord.Embed(
                title=f"🗺️  AutoSweep — {pct:.4f}%",
                description=lines,
                color=C["og"] if report_buf else C["dark"])
            e.add_field(name="Progression",
                        value=f"`{new_off:,}` / `{total:,}`", inline=True)
            e.add_field(name="Trouvés (session)",
                        value=f"`{state['found_total']}`", inline=True)
            e.add_field(name="Vitesse",
                        value=f"`{int(speed):,}` combos/s", inline=True)
            e.add_field(name="ETA",
                        value=f"`{eta_str}`", inline=True)
            e.set_footer(text="meanings · autosweep · +autosweep stop pour arrêter")
            try: await channel.send(embed=e)
            except Exception: pass
            report_buf.clear()

        # Petite respiration entre chunks
        await asyncio.sleep(0.1)

    state["running"] = False


@bot.command(name="autosweep")
async def cmd_autosweep(ctx, action: str = "status", chunk: int = 500):
    """
    Sweep continu automatique sur toutes les combos 2-6 chars.
    Usage:
      +autosweep start [chunk=500]  — démarre (chunk = combos/itération)
      +autosweep stop               — arrête
      +autosweep status             — progression live
    """
    action = action.lower()

    # ── START ──────────────────────────────────────────────────────────────────
    if action == "start":
        if not USER_TOKEN:
            await ctx.send(embed=token_missing_embed()); return
        if _AUTO_STATE["running"]:
            await ctx.send(embed=make_embed(
                "⚠️  Déjà en cours",
                "> AutoSweep tourne déjà. `+autosweep stop` pour l'arrêter.",
                C["warn"])); return

        chunk = max(50, min(chunk, 2000))
        _AUTO_STATE.update({
            "running":     True,
            "channel":     ctx.channel,
            "chunk":       chunk,
            "found_total": 0,
            "iter_count":  0,
            "start_ts":    time.time(),
        })
        _AUTO_STATE["task"] = asyncio.create_task(_autosweep_loop(ctx.channel, chunk))

        off  = _ALL_STATE["offset"]
        tot  = _ALL_STATE["total"]
        pct  = off / tot * 100
        await ctx.send(embed=discord.Embed(
            title="🚀  AutoSweep — Démarré",
            description=(f"> Chunk : `{chunk}` combos/itération\n"
                         f"> Reprise depuis `{off:,}` / `{tot:,}` (`{pct:.4f}%`)\n"
                         f"> Rapport toutes les `{_AUTO_STATE['report_every']}` itérations\n"
                         f"> `+autosweep stop` pour arrêter à tout moment"),
            color=C["check"]))

    # ── STOP ───────────────────────────────────────────────────────────────────
    elif action == "stop":
        if not _AUTO_STATE["running"]:
            await ctx.send(embed=make_embed("ℹ️  Pas en cours",
                "> AutoSweep n'est pas actif.", C["info"])); return

        _AUTO_STATE["running"] = False
        if _AUTO_STATE["task"]:
            _AUTO_STATE["task"].cancel()
            try:
                await _AUTO_STATE["task"]
            except (asyncio.CancelledError, Exception):
                pass
            _AUTO_STATE["task"] = None

        off = _ALL_STATE["offset"]
        tot = _ALL_STATE["total"]
        await ctx.send(embed=discord.Embed(
            title="⏹️  AutoSweep — Arrêté",
            description=(f"> Progression sauvegardée : `{off:,}` / `{tot:,}` (`{off/tot*100:.4f}%`)\n"
                         f"> Pseudos trouvés : `{_AUTO_STATE['found_total']}`\n"
                         f"> `+autosweep start` pour reprendre."),
            color=C["warn"]))

    # ── STATUS ─────────────────────────────────────────────────────────────────
    elif action == "status":
        off     = _ALL_STATE["offset"]
        tot     = _ALL_STATE["total"]
        pct     = off / tot * 100
        running = _AUTO_STATE["running"]
        elapsed = time.time() - _AUTO_STATE["start_ts"] if running else 0
        speed   = off / elapsed if elapsed > 1 else 0
        eta_s   = int((tot - off) / speed) if speed > 0 else 0
        eta_str = (f"{eta_s // 3600}h {(eta_s % 3600) // 60}m"
                   if 0 < eta_s < 86400 * 30 else ("∞" if eta_s >= 86400 * 30 else "N/A"))

        e = discord.Embed(
            title=f"{'🟢' if running else '🔴'}  AutoSweep — {'En cours' if running else 'Arrêté'}",
            color=C["check"] if running else C["error"])
        e.add_field(name="Progression",
                    value=f"`{off:,}` / `{tot:,}` (`{pct:.4f}%`)", inline=False)
        e.add_field(name="Trouvés (session)",
                    value=f"`{_AUTO_STATE['found_total']}`", inline=True)
        e.add_field(name="ETA",
                    value=f"`{eta_str}`", inline=True)
        if running:
            e.add_field(name="Vitesse",
                        value=f"`{int(speed):,}` combos/s", inline=True)
        e.set_footer(text="meanings · +autosweep start | stop | status")
        await ctx.send(embed=e)

    else:
        await ctx.send(embed=make_embed("⚠️  Action inconnue",
            "> `+autosweep start [chunk]` · `+autosweep stop` · `+autosweep status`",
            C["warn"]))



# ═══════════════════════════════════════════════════════════════════════════════
#  🌐 SITE + API (searchtag.html ⇄ bot) — tout dans ce seul fichier
#  • GET  /            → sert searchtag.html (même dossier que ce fichier)
#  • POST /api/scan    → {command, candidates[]} → {ok, found[]}
#  • POST /api/osint   → {username} → {results[]}
#  • GET  /health
#  Variables Railway (optionnelles) :
#    PORT            fourni par Railway
#    BRIDGE_KEY      si défini, accepte aussi les appels externes avec X-Bridge-Key
#    ALLOWED_ORIGIN  ex. https://monsite.vercel.app (si le site est hébergé ailleurs)
# ═══════════════════════════════════════════════════════════════════════════════
import hmac, io, base64
from aiohttp import web

WEB_PORT       = int(os.environ.get("PORT", "8080"))
BRIDGE_KEY     = os.environ.get("BRIDGE_KEY", "").strip()
ALLOWED_ORIGIN = os.environ.get("ALLOWED_ORIGIN", "").strip().rstrip("/")
SITE_FILE      = os.path.join(os.path.dirname(os.path.abspath(__file__)), "searchtag.html")
WEB_RATE_MAX, WEB_RATE_WIN = 8, 60          # 8 requêtes / 60 s / IP
MAX_CANDIDATES = 20
_web_hits: dict = defaultdict(list)
_scan_lock = asyncio.Lock()                  # 1 scan à la fois → un seul flux vers l'API Discord
_web_started = False


def _ip(request):
    fwd = request.headers.get("X-Forwarded-For", "")
    return (fwd.split(",")[0].strip() if fwd else request.remote) or "?"


_web_hits_cleanup = 0.0

def _rate_ok(request):
    global _web_hits_cleanup
    now, ip = time.time(), _ip(request)
    if now - _web_hits_cleanup > 300:
        _web_hits_cleanup = now
        stale = [k for k, v in _web_hits.items() if not v or now - v[-1] > WEB_RATE_WIN]
        for k in stale:
            del _web_hits[k]
    hits = [t for t in _web_hits[ip] if now - t < WEB_RATE_WIN]
    if len(hits) >= WEB_RATE_MAX:
        _web_hits[ip] = hits
        return False
    hits.append(now)
    _web_hits[ip] = hits
    return True


def _origin_ok(request):
    origin = request.headers.get("Origin", "").rstrip("/")
    if ALLOWED_ORIGIN and origin == ALLOWED_ORIGIN:
        return True
    return bool(origin) and origin.split("://", 1)[-1] == request.host   # même origine


def _authorized(request):
    key = request.headers.get("X-Bridge-Key", "")
    if BRIDGE_KEY and key and hmac.compare_digest(key, BRIDGE_KEY):
        return True
    return _origin_ok(request)


def _json(request, payload, status=200):
    resp = web.json_response(payload, status=status)
    if ALLOWED_ORIGIN:
        resp.headers["Access-Control-Allow-Origin"]  = ALLOWED_ORIGIN
        resp.headers["Access-Control-Allow-Methods"] = "POST, GET, OPTIONS"
        resp.headers["Access-Control-Allow-Headers"] = "Content-Type, X-Bridge-Key"
        resp.headers["Vary"] = "Origin"
    return resp


async def _guard(request):
    """Retourne (data, erreur_response)."""
    if not _authorized(request):
        return None, _json(request, {"error": "forbidden"}, 403)
    if not _rate_ok(request):
        return None, _json(request, {"error": "too many requests"}, 429)
    try:
        data = await request.json()
        if not isinstance(data, dict):
            raise ValueError
    except Exception:
        return None, _json(request, {"error": "bad json"}, 400)
    return data, None


async def _web_index(request):
    if not os.path.exists(SITE_FILE):
        return web.Response(text="searchtag.html introuvable à côté du bot.", status=404)
    return web.FileResponse(SITE_FILE)


async def _web_health(request):
    return _json(request, {"ok": True, "bot": str(bot.user), "token": bool(USER_TOKEN)})


async def _web_scan(request):
    data, err = await _guard(request)
    if err: return err
    command = (data.get("command") or "").strip().lower()
    if not command.startswith("+"):
        return _json(request, {"error": "command must start with +"}, 400)

    raw = data.get("candidates") or []
    if not isinstance(raw, list) or not raw:
        # ex. commande d'achat du site : rien à scanner
        return _json(request, {"ok": True, "command": command, "found": [], "checked": 0})

    is_vanity = "vanity" in command
    check_fn  = check_vanity if is_vanity else check_available
    clean = []
    for c in raw[:MAX_CANDIDATES]:
        if not isinstance(c, str): continue
        c = strip_accents(c.strip().lower())
        if (is_valid_vanity(c) and is_vanity_allowed(c)) if is_vanity else is_valid(c):
            clean.append(c)
    clean = list(dict.fromkeys(clean))
    if not is_vanity and not USER_TOKEN:
        return _json(request, {"error": "USER_TOKEN manquant côté bot"}, 503)
    if not is_vanity and RATE["until"] > time.time():
        return _json(request, {"error": "RATE_LIMITED",
                               "retry_after": int(RATE["until"] - time.time())}, 429)

    found, checked = [], 0
    async with _scan_lock:
        async with aiohttp.ClientSession() as session:
            for c in clean:
                r = await check_fn(session, c)
                if r == "INVALID_TOKEN":
                    return _json(request, {"error": "INVALID_TOKEN", "found": found}, 502)
                if r == "RATE_LIMITED":
                    return _json(request, {"error": "RATE_LIMITED", "found": found,
                                           "retry_after": int(max(0, RATE["until"] - time.time()))}, 429)
                if r is not None:
                    checked += 1
                if r is True:
                    found.append(("discord.gg/" + c) if is_vanity else c)
                await asyncio.sleep(CONFIG["check_delay"])
    STATS["scans"] += 1
    return _json(request, {"ok": True, "command": command, "found": found, "checked": checked})


async def _web_osint(request):
    data, err = await _guard(request)
    if err: return err
    username = re.sub(r"[^A-Za-z0-9_.-]", "", (data.get("username") or "").lstrip("@"))[:39]
    if not username:
        return _json(request, {"error": "username required"}, 400)
    rows = await _osint_lookup(username)
    out = [{"source": r["source"], "found": bool(r["found"]), "url": r.get("url"), "avatar": r.get("avatar"),
            "name": r.get("name"), "bio": r.get("bio"), "followers": r.get("followers"),
            "variant": r.get("variant"), "unverifiable": r["found"] is None} for r in rows]
    return _json(request, {"results": out})


async def _web_options(request):
    return _json(request, {}, 204)


# ── SYNC : config partagée bot ↔ site ────────────────────────────────────────
async def _web_get_config(request):
    """GET /api/config — le site lit la config live du bot."""
    if not _authorized(request):
        return _json(request, {"error": "unauthorized"}, 403)
    now = time.time()
    tk_count = len(_USER_TOKENS)
    active = sum(1 for t in _USER_TOKENS if _TOKEN_COOLDOWNS.get(t, 0) <= now)
    payload = {
        "dict_only":    CONFIG.get("dict_only", True),
        "max_results":  CONFIG.get("max_results", MAX_RESULTS),
        "check_delay":  CONFIG.get("check_delay", CHECK_DELAY),
        "parallel":     CONFIG.get("parallel", PARALLEL),
        "tokens_total": tk_count,
        "tokens_active": active,
        "words_fr":     len(ALL_FR),
        "words_en":     len(ALL_EN),
        "themes":       len(THEMES),
        "stats":        dict(STATS),
    }
    return _json(request, payload)


async def _web_set_config(request):
    """POST /api/config — le site (admin) change la config du bot."""
    if not _authorized(request):
        return _json(request, {"error": "unauthorized"}, 403)
    try:
        data = await request.json()
    except Exception:
        return _json(request, {"error": "invalid json"}, 400)
    changed = []
    if "dict_only" in data and isinstance(data["dict_only"], bool):
        CONFIG["dict_only"] = data["dict_only"]
        changed.append(f"dict_only={data['dict_only']}")
    if "max_results" in data and isinstance(data["max_results"], int) and 1 <= data["max_results"] <= 500:
        CONFIG["max_results"] = data["max_results"]
        changed.append(f"max_results={data['max_results']}")
    if "check_delay" in data and isinstance(data["check_delay"], (int, float)) and 0 <= data["check_delay"] <= 30:
        CONFIG["check_delay"] = data["check_delay"]
        changed.append(f"check_delay={data['check_delay']}")
    if "parallel" in data and isinstance(data["parallel"], int) and 1 <= data["parallel"] <= 20:
        CONFIG["parallel"] = data["parallel"]
        changed.append(f"parallel={data['parallel']}")
    if not changed:
        return _json(request, {"error": "nothing changed"}, 400)
    return _json(request, {"ok": True, "changed": changed, "config": {
        "dict_only": CONFIG["dict_only"], "max_results": CONFIG["max_results"],
        "check_delay": CONFIG["check_delay"], "parallel": CONFIG["parallel"],
    }})


async def _web_get_stats(request):
    """GET /api/stats — stats live du bot."""
    if not _authorized(request):
        return _json(request, {"error": "unauthorized"}, 403)
    return _json(request, {
        "stats": dict(STATS),
        "uptime": int(time.time() - _BOOT_TIME),
        "tokens_total": len(_USER_TOKENS),
    })


async def _start_web():
    app = web.Application()
    app.router.add_get("/", _web_index)
    app.router.add_get("/health", _web_health)
    app.router.add_post("/api/scan", _web_scan)
    app.router.add_post("/api/osint", _web_osint)
    app.router.add_post("/api/badge", _web_badge)
    app.router.add_post("/api/pay", _web_pay)
    app.router.add_get("/api/pay/status", _web_pay_status)
    app.router.add_post("/api/pay/list", _web_pay_list)
    app.router.add_post("/api/pay/confirm", _web_pay_confirm)
    app.router.add_post("/api/pay/deny", _web_pay_deny)
    app.router.add_post("/api/redeem", _web_redeem)
    app.router.add_get("/api/config", _web_get_config)
    app.router.add_post("/api/config", _web_set_config)
    app.router.add_get("/api/stats", _web_get_stats)
    app.router.add_options("/{tail:.*}", _web_options)
    runner = web.AppRunner(app)
    await runner.setup()
    await web.TCPSite(runner, "0.0.0.0", WEB_PORT).start()
    print(f"[*] site + API sur 0.0.0.0:{WEB_PORT}", flush=True)


async def _web_on_ready():
    global _web_started
    if not _web_started:          # on_ready peut se rappeler après une reconnexion
        _web_started = True
        bot.loop.create_task(_start_web())


bot.add_listener(_web_on_ready, "on_ready")


# ═══════════════════════════════════════════════════════════════════════════════
#  🔎 PANEL DE RECHERCHE (style « Lance une recherche » → « Sélectionne un module… »)
#  Mêmes modules que le site : M-01 OSINT Profile · M-02 Username · M-03 Vanity · M-04 Rare
#  +panel  (admin) → poste le panneau avec le bouton. Variable optionnelle PRO_ROLE_ID
#  pour réserver M-04 Rare à un rôle (comme le badge PRO du site).
# ═══════════════════════════════════════════════════════════════════════════════
PRO_ROLE_ID = int(os.environ.get("PRO_ROLE_ID", "0") or 0)
SITE_INVITE = "discord.gg/searchtag"

PANEL_MODULES = {
    "discordprofile": {
        "code": "M-00", "label": "Profil Discord", "desc": "ID / mention → avatar, bannière, badges, création",
        "items": None, "modal": "discord",
    },
    "osintprofile": {
        "code": "M-01", "label": "OSINT Profile", "desc": "Username → profil public sur ~20 plateformes",
        "items": None,   # pas de sous-menu : on demande directement le username
    },
    "username": {
        "code": "M-02", "label": "Username", "desc": "Dictionnaires, langues & thèmes",
        "items": [
            ("meaningfr", "🇫🇷 Mots français"), ("meaningen", "🇬🇧 Mots anglais"), ("meaningmix", "🌐 Mix FR + EN"),
            ("short", "⚡ Courts (3-5 chars)"), ("og", "👑 OG (4-6 chars)"), ("og3", "👑 OG 3 chars"),
            ("aesthetic", "✨ Aesthetic"), ("leet", "💻 L33t"), ("underscore", "〰️ Underscore"),
            ("frshort", "⚡🇫🇷 FR courts"), ("enshort", "⚡🇬🇧 EN courts"),
            ("mythologie", "🏛️ Mythologie"), ("astro", "🔭 Astro"), ("nature", "🌿 Nature"), ("animal", "🐾 Animaux"),
            ("food", "🍜 Food"), ("sport", "🏆 Sport"), ("science", "⚗️ Science"), ("music", "🎵 Musique"),
            ("game", "🎮 Gaming"), ("pirate", "🏴‍☠️ Pirates"), ("cyber", "💻 Cyber"), ("magic", "🔮 Magie"),
        ],
    },
    "vanity": {
        "code": "M-03", "label": "Vanity", "desc": "Liens discord.gg/ disponibles",
        "items": [
            ("vanityfr", "🇫🇷 Vanity FR"), ("vanityen", "🇬🇧 Vanity EN"), ("vanitymix", "🌐 Vanity Mix"),
            ("vanitycity", "🏙️ Vanity villes"), ("vanityshort", "⚡ Vanity courtes (3-5)"),
            ("vanityog", "👑 Vanity OG"), ("vanitymyth", "🏛️ Vanity mythes"), ("vanitycolor", "🎨 Vanity couleurs"),
        ],
    },
    "rare": {
        "code": "M-04", "label": "Rare (PRO)", "desc": "Vitesse, volume & sweeps exhaustifs",
        "items": [
            ("checkrare", "💎 Rare 3-5 chars"), ("turbo", "⚡⚡ Turbo (0.1s)"), ("hyper", "🚀 Hyper (0.15s)"),
            ("flash", "⚡ Flash (0.2s)"), ("rapid", "🏃 Rapid (0.25s)"), ("snail", "🐌 Snail (1s)"),
            ("crawl", "🐢 Crawl (2s)"), ("burst", "💥 Burst (50)"), ("blitz", "⚡⚡ Blitz (100)"),
            ("deep", "🔬 Deep (200)"), ("mega", "💪 Mega (300)"), ("ultra", "⚡ Ultra (400)"),
            ("4cfull", "🗺️ Sweep 4C"), ("5cfull", "🗺️ Sweep 5C"), ("6cfull", "🗺️ Sweep 6C"),
            ("4ful", "🔀 Sweep COMBO4"), ("5ful", "🔀 Sweep COMBO5"), ("6ful", "🔀 Sweep COMBO6"),
        ],
    },
}


class _PanelCtx:
    """Mini-contexte : les commandes existantes (ctx.send / ctx.author / ctx.channel) marchent telles quelles."""
    def __init__(self, interaction):
        self.interaction = interaction
        self.author  = interaction.user
        self.channel = interaction.channel
        self.guild   = interaction.guild
        self.bot     = bot

    async def send(self, *args, **kwargs):
        return await self.interaction.followup.send(*args, wait=True, **kwargs)


def _panel_embed():
    e = discord.Embed(
        title="SearchTag — Panel de recherche",
        description="",
        color=C["info"])
    e.add_field(name="🔔  Utilisation responsable",
                value=("> Respectez les CGU de Discord et des plateformes interrogées.\n"
                       "> Aucune donnée privée n'est collectée."),
                inline=False)
    # ── Services + tokens ──
    tk_count = len(_USER_TOKENS)
    if tk_count:
        now = time.time()
        active = sum(1 for t in _USER_TOKENS if _TOKEN_COOLDOWNS.get(t, 0) <= now)
        paused = tk_count - active
        tk_lines = (f"{status_dot('online')} En ligne · {tk_count} token{'s' if tk_count > 1 else ''}\n"
                    f"{gradient_bar(active, tk_count, 12)}\n"
                    f"✅ {active} actifs · ⏸️ {paused} en pause")
    else:
        tk_lines = f"{status_dot('error')} USER_TOKEN manquant"
    e.add_field(name="🟢  Services", value=f"```\n{tk_lines}\n```", inline=False)
    # ── Outils + wordlists ──
    e.add_field(name="📁  Outils & Dictionnaires",
                value=(f"```\n"
                       f"┌─ Modules : OSINT · Username · Vanity · Rare\n"
                       f"├─ 🇫🇷 {len(ALL_FR):>7,} mots FR\n"
                       f"├─ 🇬🇧 {len(ALL_EN):>7,} mots EN\n"
                       f"└─ 🎨 {len(THEMES):>7} thèmes\n```"),
                inline=False)
    e.timestamp = datetime.now(timezone.utc)
    e.set_footer(text=f"✦ {SITE_INVITE}")
    e.set_image(url="attachment://searchtag_banner.jpg")
    return e


def _modules_embed():
    lines = "\n".join(f"├ **{m['label']}** — {m['desc']}" for m in PANEL_MODULES.values())
    return discord.Embed(title="🕵️  Modules disponibles", description=lines, color=C["info"])


# ── OSINT PROFILE : recherche d'un username sur ~20 plateformes (profils publics) ──────────────
_OSINT_UA = {
    "User-Agent": ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
                   "(KHTML, like Gecko) Chrome/124.0 Safari/537.36"),
    "Accept": "application/json,text/html;q=0.9,*/*;q=0.8",
    "Accept-Language": "en-US,en;q=0.9,fr;q=0.8",
}


async def _http(s, method, url, **kw):
    """→ (status, json|None, texte). status=None si erreur réseau / timeout."""
    try:
        async with s.request(method, url, timeout=aiohttp.ClientTimeout(total=7), **kw) as r:
            text = await r.text()
            try: data = json.loads(text)
            except Exception: data = None
            return r.status, data, text[:5000]
    except Exception:
        return None, None, ""


def _res(found, url=None, **info):
    return {"found": found, "url": url, **info}


def _by_status(url_tpl, link_tpl, info=None, *, headers=None):
    """200 → trouvé · 404 → absent · autre → non vérifiable."""
    async def fn(s, u):
        st, d, _ = await _http(s, "GET", url_tpl.format(u=u), headers=headers)
        if st == 200:
            return _res(True, link_tpl.format(u=u), **(info(d) if (info and d) else {}))
        return _res(False if st == 404 else None, link_tpl.format(u=u))
    return fn


async def _o_github(s, u):
    st, d, _ = await _http(s, "GET", f"https://api.github.com/users/{u}")
    if st == 200 and d:
        return _res(True, d.get("html_url"), avatar=d.get("avatar_url"), name=d.get("name"),
                    bio=d.get("bio"), followers=d.get("followers"))
    return _res(False if st == 404 else None, f"https://github.com/{u}")


async def _o_gitlab(s, u):
    st, d, _ = await _http(s, "GET", f"https://gitlab.com/api/v4/users?username={u}")
    if st == 200 and isinstance(d, list):
        if d: return _res(True, d[0].get("web_url"), avatar=d[0].get("avatar_url"), name=d[0].get("name"))
        return _res(False, f"https://gitlab.com/{u}")
    return _res(None, f"https://gitlab.com/{u}")


async def _o_reddit(s, u):
    # plusieurs hôtes : Reddit bloque souvent les IP de serveurs sur www, parfois pas sur old.
    for host in ("old.reddit.com", "www.reddit.com"):
        st, d, _ = await _http(s, "GET", f"https://{host}/user/{u}/about.json")
        if st == 200 and d and d.get("data"):
            dd = d["data"]
            return _res(True, f"https://reddit.com/u/{u}", name=f"{dd.get('total_karma', 0):,} karma",
                        avatar=(dd.get("icon_img") or "").split("?")[0] or None)
        if st == 404:
            return _res(False, f"https://reddit.com/u/{u}")
    return _res(None, f"https://reddit.com/u/{u}")


async def _o_steam(s, u):
    st, _, t = await _http(s, "GET", f"https://steamcommunity.com/id/{u}?xml=1")
    link = f"https://steamcommunity.com/id/{u}"
    if st == 200 and "<steamID64>" in t:
        m = re.search(r"<steamID><!\[CDATA\[(.*?)\]\]></steamID>", t)
        return _res(True, link, name=m.group(1) if m else None)
    if st == 200 and "could not be found" in t:
        return _res(False, link)
    return _res(None, link)


async def _o_roblox(s, u):
    st, d, _ = await _http(s, "POST", "https://users.roblox.com/v1/usernames/users",
                           json={"usernames": [u], "excludeBannedUsers": False})
    if st == 200 and d is not None:
        rows = d.get("data") or []
        if rows:
            return _res(True, f"https://www.roblox.com/users/{rows[0]['id']}/profile", name=rows[0].get("displayName"))
        return _res(False, f"https://www.roblox.com/user.aspx?username={u}")
    return _res(None, f"https://www.roblox.com/user.aspx?username={u}")


async def _o_minecraft(s, u):
    st, d, _ = await _http(s, "GET", f"https://api.minecraftservices.com/minecraft/profile/lookup/name/{u}")
    link = f"https://namemc.com/profile/{u}"
    if st == 200 and d: return _res(True, link, name=d.get("name"))
    return _res(False if st == 404 else None, link)


async def _o_keybase(s, u):
    st, d, _ = await _http(s, "GET", f"https://keybase.io/_/api/1.0/user/lookup.json?usernames={u}")
    link = f"https://keybase.io/{u}"
    if st == 200 and d:
        them = d.get("them") or [None]
        return _res(bool(them and them[0]), link)
    return _res(None, link)


async def _o_hn(s, u):
    st, _, t = await _http(s, "GET", f"https://hacker-news.firebaseio.com/v0/user/{u}.json")
    link = f"https://news.ycombinator.com/user?id={u}"
    if st == 200: return _res(t.strip() != "null", link)
    return _res(None, link)


async def _o_twitch(s, u):
    st, _, t = await _http(s, "GET", f"https://decapi.me/twitch/id/{u}")
    link = f"https://twitch.tv/{u}"
    if st == 200:
        t = t.strip()
        if t.isdigit(): return _res(True, link)
        if "not found" in t.lower(): return _res(False, link)
    return _res(None, link)


async def _o_bluesky(s, u):
    actor = u if "." in u else f"{u}.bsky.social"
    st, d, _ = await _http(s, "GET", f"https://public.api.bsky.app/xrpc/app.bsky.actor.getProfile?actor={actor}")
    link = f"https://bsky.app/profile/{actor}"
    if st == 200 and d:
        return _res(True, link, avatar=d.get("avatar"), name=d.get("displayName"), bio=d.get("description"),
                    followers=d.get("followersCount"))
    return _res(False if st == 400 else None, link)


async def _o_wikipedia(s, u):
    st, d, _ = await _http(s, "GET", f"https://en.wikipedia.org/w/api.php?action=query&list=users&ususers={u}&format=json")
    link = f"https://en.wikipedia.org/wiki/User:{u}"
    try:
        row = d["query"]["users"][0]
        return _res("userid" in row, link)
    except Exception:
        return _res(None, link)


async def _o_discord(s, u):
    """Discord : ID (17-20 chiffres) → profil public via l'API du bot ; sinon → pseudo pris / libre."""
    if u.isdigit() and 17 <= len(u) <= 20:
        if not BOT_TOKEN:
            return _res(None, f"https://discord.com/users/{u}")
        st, d, _ = await _http(s, "GET", f"https://discord.com/api/v10/users/{u}",
                               headers={"Authorization": f"Bot {BOT_TOKEN}"})
        link = f"https://discord.com/users/{u}"
        if st == 200 and d:
            created = datetime.fromtimestamp(((int(u) >> 22) + 1420070400000) / 1000).strftime("%d/%m/%Y")
            av = (f"https://cdn.discordapp.com/avatars/{u}/{d['avatar']}.png?size=256" if d.get("avatar") else None)
            return _res(True, link, avatar=av, name=d.get("global_name") or d.get("username"),
                        bio=f"@{d.get('username')} · compte créé le {created}")
        return _res(False if st == 404 else None, link)
    name = u.lower()
    if not USER_TOKEN or not is_valid(name):
        return _res(None, None)
    r = await check_available(s, name)          # True = libre · False = pris · str/None = indéterminé
    if r is True:  return _res(False, None)
    if r is False: return _res(True, None, name=f"pseudo `{name}` utilisé (propriétaire non identifiable)")
    return _res(None, None)


_OSINT_SOURCES = [
    ("Discord", _o_discord), ("GitHub", _o_github), ("GitLab", _o_gitlab), ("Reddit", _o_reddit), ("Steam", _o_steam),
    ("Roblox", _o_roblox), ("Minecraft", _o_minecraft), ("Twitch", _o_twitch), ("Bluesky", _o_bluesky),
    ("Keybase", _o_keybase), ("Hacker News", _o_hn), ("Wikipedia", _o_wikipedia),
    ("Codeberg", _by_status("https://codeberg.org/api/v1/users/{u}", "https://codeberg.org/{u}",
                            lambda d: {"avatar": d.get("avatar_url"), "name": d.get("full_name") or None})),
    ("Chess.com", _by_status("https://api.chess.com/pub/player/{u}", "https://www.chess.com/member/{u}",
                             lambda d: {"avatar": d.get("avatar"), "name": d.get("name")})),
    ("Lichess", _by_status("https://lichess.org/api/user/{u}", "https://lichess.org/@/{u}")),
    ("Dev.to", _by_status("https://dev.to/api/users/by_username?url={u}", "https://dev.to/{u}",
                          lambda d: {"avatar": d.get("profile_image"), "name": d.get("name")})),
    ("Docker Hub", _by_status("https://hub.docker.com/v2/users/{u}/", "https://hub.docker.com/u/{u}")),
    ("Scratch", _by_status("https://api.scratch.mit.edu/users/{u}", "https://scratch.mit.edu/users/{u}")),
    ("Mastodon", _by_status("https://mastodon.social/api/v1/accounts/lookup?acct={u}", "https://mastodon.social/@{u}",
                            lambda d: {"avatar": d.get("avatar"), "name": d.get("display_name") or None,
                                       "followers": d.get("followers_count")})),
]


async def _osint_lookup(username):
    """Cherche `username` sur toutes les sources ; si rien, retente avec des variantes (minuscules, sans . _ -)."""
    async def run(s, name):
        async def one(label, fn):
            try:
                r = await fn(s, name)
            except Exception:
                r = _res(None)
            r["source"], r["variant"] = label, name
            return r
        return await asyncio.gather(*[one(l, f) for l, f in _OSINT_SOURCES])

    async with aiohttp.ClientSession(headers=_OSINT_UA) as s:
        results = list(await run(s, username))
        if not any(r["found"] for r in results):
            low = username.lower()
            for v in dict.fromkeys([low, re.sub(r"[._-]", "", low)]):
                if v and v != username and len(v) >= 2:
                    extra = [r for r in await run(s, v) if r["found"]]
                    results.extend(extra)
    return results


_OSINT_LINKS = [("Instagram", "https://instagram.com/{u}"), ("TikTok", "https://tiktok.com/@{u}"),
                ("YouTube", "https://youtube.com/@{u}"), ("X", "https://x.com/{u}"),
                ("Snapchat", "https://snapchat.com/add/{u}"), ("Pinterest", "https://pinterest.com/{u}"),
                ("SoundCloud", "https://soundcloud.com/{u}"), ("Telegram", "https://t.me/{u}")]


async def _run_osint_profile(interaction, username):
    username = re.sub(r"[^A-Za-z0-9_.-]", "", username.strip().lstrip("@"))[:39]
    if not username:
        await interaction.followup.send("⚠️ Username invalide.", ephemeral=True); return
    results = await _osint_lookup(username)
    hits  = [r for r in results if r["found"]]
    nones = sorted({r["source"] for r in results if r["found"] is False and r["variant"] == username})
    blind = sorted({r["source"] for r in results if r["found"] is None})
    total = len(_OSINT_SOURCES)

    checked = total - len(blind)
    hit_pct = f"{len(hits) / max(checked, 1) * 100:.0f}"
    bar = gradient_bar(len(hits), checked, 10)

    e = discord.Embed(title=f"🔎  Profil — {username}", color=C["profile"] if hits else C["warn"])
    if hits:
        lines = []
        for r in hits:
            line = f"✅ **[{r['source']}]({r['url']})**" if r.get("url") else f"✅ **{r['source']}**"
            if r.get("variant") != username: line += f" _(variante `{r['variant']}`)_"
            if r.get("name"):      line += f" — {str(r['name'])[:40]}"
            if r.get("followers") is not None: line += f" · {fmt_number(r['followers'])} abonnés"
            if r.get("bio"):       line += f"\n> _{str(r['bio'])[:100]}_"
            lines.append(line)
        e.description = (f"**{len(hits)}** compte(s) sur {checked} sources ({hit_pct}%)\n"
                         f"{bar}\n\n" + "\n".join(lines))
        avatar = next((r["avatar"] for r in hits if r.get("avatar")), None)
        if avatar: e.set_thumbnail(url=avatar)
    else:
        e.description = (f"Aucun compte public trouvé pour `{username}` sur **{checked}** sources\n{bar}\n"
                         f"> Variantes testées · aucun résultat")
    if nones:
        e.add_field(name=f"❌  Pas de compte ({len(nones)})", value=", ".join(nones)[:1000], inline=False)
    if blind:
        e.add_field(name=f"⚠️  Non vérifiable ({len(blind)})",
                    value=", ".join(blind)[:1000] + "\n> Vérifie manuellement", inline=False)
    e.add_field(name="🔗  Vérification manuelle",
                value=" · ".join(f"[{n}]({u.format(u=username)})" for n, u in _OSINT_LINKS), inline=False)
    e.timestamp = datetime.now(timezone.utc)
    e.set_footer(text="✦ SearchTag · profils publics uniquement")
    await interaction.followup.send(embed=e)


# ── PROFIL DISCORD : ID / mention / pseudo → carte de profil (avatar, bannière, badges, création) ─
_BADGES = {
    "staff": "🛡️ Discord Staff", "partner": "🤝 Partenaire", "hypesquad": "🎉 HypeSquad Events",
    "hypesquad_bravery": "🟣 HypeSquad Bravery", "hypesquad_brilliance": "🟠 HypeSquad Brilliance",
    "hypesquad_balance": "🟢 HypeSquad Balance", "bug_hunter": "🐛 Bug Hunter",
    "bug_hunter_level_2": "🐛 Bug Hunter Gold", "early_supporter": "💎 Early Supporter",
    "verified_bot_developer": "🧑‍💻 Dev de bot vérifié", "early_verified_bot_developer": "🧑‍💻 Early Bot Dev",
    "active_developer": "🛠️ Développeur actif", "discord_certified_moderator": "🔨 Modérateur certifié",
    "verified_bot": "✅ Bot vérifié",
}
_ID_RE = re.compile(r"\d{17,20}")


async def _resolve_discord_user(ident, guild=None):
    """→ (user | None, message d'erreur | None). Accepte ID, mention <@id>, ou pseudo (serveur courant)."""
    ident = (ident or "").strip()
    m = _ID_RE.search(ident)
    if m:
        try:
            return await bot.fetch_user(int(m.group())), None
        except discord.NotFound:
            return None, "Aucun utilisateur Discord avec cet ID."
        except Exception as ex:
            return None, f"Discord a refusé la requête : `{ex}`"
    q = ident.lstrip("@").lower()
    if not q:
        return None, "Entre un **ID**, une **mention** ou un **pseudo**."
    if guild:   # pseudo : recherche dans le serveur où tu es (cache, puis requête membres si possible)
        found = discord.utils.find(lambda mb: q in (mb.name.lower(), mb.display_name.lower(),
                                                    (mb.global_name or "").lower()), guild.members)
        if not found:
            try:
                res = await asyncio.wait_for(guild.query_members(query=q, limit=5), timeout=5)
                found = next((mb for mb in res if q in (mb.name.lower(), mb.display_name.lower())), res[0] if res else None)
            except Exception:
                found = None
        if found:
            try:
                return await bot.fetch_user(found.id), None   # fetch → bannière + couleur
            except Exception:
                return found, None
    return None, ("Pseudo introuvable sur ce serveur.\n> Discord ne permet pas de retrouver un profil par pseudo "
                  "en dehors d'un serveur : utilise l'**ID** (mode développeur → clic long → *Copier l'ID*) ou une mention.")


def _discord_profile_embed(user, guild=None):
    shown = getattr(user, "global_name", None) or user.name
    color = user.accent_color or C["profile"]
    uname_len = len(user.name)
    badge = rarity_badge(uname_len)
    e = discord.Embed(
        title=f"👤  {shown}",
        description=f"> {badge} · `{uname_len}` caractères",
        color=color)
    e.set_thumbnail(url=user.display_avatar.replace(size=512).url)
    if getattr(user, "banner", None):
        e.set_image(url=user.banner.replace(size=1024).url)
    e.add_field(name="🏷️  Username", value=f"`{user.name}`" + (f"#{user.discriminator}" if getattr(user, "discriminator", "0") not in ("0", None) else ""), inline=True)
    e.add_field(name="🆔  ID", value=f"`{user.id}`", inline=True)
    e.add_field(name="🤖  Type", value="Bot" if user.bot else "Utilisateur", inline=True)
    e.add_field(name="📅  Compte créé", value=f"<t:{int(user.created_at.timestamp())}:D> (<t:{int(user.created_at.timestamp())}:R>)", inline=False)
    flags = [lbl for k, lbl in _BADGES.items() if getattr(user.public_flags, k, False)]
    if flags:
        e.add_field(name=f"🏅  Badges ({len(flags)})", value="\n".join(flags), inline=False)
    else:
        e.add_field(name="🏅  Badges", value="> Aucun badge public", inline=False)
    if user.accent_color:
        e.add_field(name="🎨  Couleur", value=f"`{user.accent_color}`", inline=True)
    if getattr(user, "avatar", None):
        e.add_field(name="🖼️  Avatar", value=f"[Ouvrir]({user.avatar.replace(size=1024).url})", inline=True)
    if getattr(user, "banner", None):
        e.add_field(name="🌄  Bannière", value=f"[Ouvrir]({user.banner.replace(size=1024).url})", inline=True)
    mb = guild.get_member(user.id) if guild else None
    if mb and mb.joined_at:
        e.add_field(name="📥  Sur ce serveur", value=f"Arrivé <t:{int(mb.joined_at.timestamp())}:R>", inline=False)
    e.timestamp = datetime.now(timezone.utc)
    e.set_footer(text="✦ SearchTag · profil Discord")
    return e


async def _run_discord_profile(interaction, ident):
    user, err = await _resolve_discord_user(ident, interaction.guild)
    if not user:
        await interaction.followup.send(embed=make_embed("❌  Profil introuvable", f"> {err}", C["error"])); return
    await interaction.followup.send(embed=_discord_profile_embed(user, interaction.guild))


@bot.command(name="discord", aliases=["user", "dprofile"])
async def cmd_discord_profile(ctx, *, cible: str = None):
    """Profil Discord d'un utilisateur. Usage: +discord <ID | @mention | pseudo>"""
    if not cible:
        await ctx.send(embed=_usage("discord <ID | @mention | pseudo>")); return
    user, err = await _resolve_discord_user(cible, ctx.guild)
    if not user:
        await ctx.send(embed=make_embed("❌  Profil introuvable", f"> {err}", C["error"])); return
    await ctx.send(embed=_discord_profile_embed(user, ctx.guild))


class DiscordModal(discord.ui.Modal, title="Profil Discord"):
    cible = discord.ui.TextInput(label="ID, mention ou pseudo", placeholder="ex: 123456789012345678", max_length=60)

    async def on_submit(self, interaction: discord.Interaction):
        await interaction.response.defer()
        await _run_discord_profile(interaction, str(self.cible))


class OsintModal(discord.ui.Modal, title="OSINT Profile"):
    username = discord.ui.TextInput(label="Username à rechercher", placeholder="username ou ID Discord (ex: zeus, 123456789012345678)", max_length=39)

    async def on_submit(self, interaction: discord.Interaction):
        await interaction.response.defer()
        if _ID_RE.search(str(self.username)):          # un ID Discord → profil Discord
            await _run_discord_profile(interaction, str(self.username)); return
        await _run_osint_profile(interaction, str(self.username))


class CountModal(discord.ui.Modal):
    count = discord.ui.TextInput(label="Nombre de résultats (1-30)", default="15", required=False, max_length=2)

    def __init__(self, cmd_name, label):
        super().__init__(title=label[:45])
        self.cmd_name = cmd_name

    async def on_submit(self, interaction: discord.Interaction):
        try:
            n = max(1, min(int(str(self.count).strip() or "15"), 30))
        except ValueError:
            n = 15
        cmd = bot.get_command(self.cmd_name)
        if cmd is None:
            await interaction.response.send_message("⚠️ Commande introuvable.", ephemeral=True); return
        await interaction.response.defer()
        arg = str(n) if self.cmd_name.endswith("ful") else n   # les sweeps attendent une str
        try:
            await cmd.callback(_PanelCtx(interaction), arg)
        except Exception as ex:
            traceback.print_exc()
            await interaction.followup.send(f"❌ Erreur : `{ex}`", ephemeral=True)


class SubSelect(discord.ui.Select):
    def __init__(self, module_key):
        self.module_key = module_key
        items = PANEL_MODULES[module_key]["items"]
        self.labels = dict(items)
        super().__init__(placeholder="Choisis une recherche…",
                         options=[discord.SelectOption(label=l[:100], value=v) for v, l in items][:25])

    async def callback(self, interaction: discord.Interaction):
        if self.module_key == "rare" and PRO_ROLE_ID:
            roles = getattr(interaction.user, "roles", [])
            if not any(r.id == PRO_ROLE_ID for r in roles):
                await interaction.response.send_message("🔒 Module réservé aux membres **PRO**.", ephemeral=True); return
        name = self.values[0]
        await interaction.response.send_modal(CountModal(name, self.labels.get(name, name)))


class ModuleSelect(discord.ui.Select):
    def __init__(self):
        super().__init__(placeholder="Sélectionne un module…",
                         options=[discord.SelectOption(label=m["label"], value=k, description=m["desc"][:100], emoji="📁")
                                  for k, m in PANEL_MODULES.items()])

    async def callback(self, interaction: discord.Interaction):
        key = self.values[0]
        mod = PANEL_MODULES[key]
        if mod["items"] is None:
            await interaction.response.send_modal(DiscordModal() if mod.get("modal") == "discord" else OsintModal()); return
        view = discord.ui.View(timeout=180)
        view.add_item(SubSelect(key))
        e = discord.Embed(title=f"📁  {mod['label']}", description=f"> {mod['desc']}", color=C["info"])
        await interaction.response.edit_message(embed=e, view=view)


class PanelView(discord.ui.View):
    def __init__(self):
        super().__init__(timeout=None)   # persistant : survit aux redémarrages

    @discord.ui.button(label="Lance une recherche", emoji="🔎", style=discord.ButtonStyle.primary,
                       custom_id="searchtag:panel:start")
    async def start(self, interaction: discord.Interaction, button: discord.ui.Button):
        view = discord.ui.View(timeout=180)
        view.add_item(ModuleSelect())
        await interaction.response.send_message(embed=_modules_embed(), view=view, ephemeral=True)


@bot.command(name="panel", aliases=["searchpanel"])
async def cmd_panel(ctx):
    """Poste le panneau de recherche (admin)."""
    if not is_owner(ctx): return await _deny(ctx)
    banner = discord.File(io.BytesIO(base64.b64decode(BANNER_B64)), filename="searchtag_banner.jpg")
    sent = await ctx.send(embed=_panel_embed(), view=PanelView(), file=banner)

    # Anti-doublon : si une ancienne copie du bot tourne encore avec le même token et a posté
    # son propre panel, on laisse 3 s à son message pour arriver, puis on supprime tous les
    # autres panels du bot dans ce salon. Seul celui-ci (avec bannière) reste.
    await asyncio.sleep(3)
    try:
        async for m in ctx.channel.history(limit=30):
            if (m.id != sent.id and m.author.id == bot.user.id and m.embeds
                    and (m.embeds[0].title or "").startswith("SearchTag — Panel de recherche")):
                try: await m.delete()
                except Exception: pass
    except Exception as ex:
        print(f"[WARN] nettoyage panels : {ex}", flush=True)


async def _panel_on_ready():
    if not getattr(bot, "_panel_view_added", False):
        bot._panel_view_added = True
        bot.add_view(PanelView())


bot.add_listener(_panel_on_ready, "on_ready")
HELP_CATEGORIES["admin"]["cmds"].append(("+panel", "Poste le panneau de recherche (bouton + modules)"))
HELP_CATEGORIES["bot"]["cmds"].append(("+discord <id|@mention|pseudo>", "Profil Discord : avatar, bannière, badges, création"))
HELP_CATEGORIES["admin"]["cmds"].append(("+tokentest", "Teste USER_TOKEN et affiche la vraie erreur Discord"))


@bot.command(name="tokentest")
async def cmd_tokentest(ctx):
    """Teste USER_TOKEN et affiche la vraie réponse de Discord (admin)."""
    if not is_owner(ctx): return await _deny(ctx)
    if not USER_TOKEN:
        await ctx.send(embed=token_missing_embed()); return
    msg = await ctx.send(embed=make_embed(description=scan_header("Test du token", "🔧"), footer="tokentest"))
    lines = []
    token_ok = False
    async with aiohttp.ClientSession() as session:
        try:
            async with session.get("https://discord.com/api/v9/users/@me", headers=get_user_headers(),
                                   timeout=aiohttp.ClientTimeout(total=8)) as r:
                if r.status == 200:
                    d = await r.json()
                    token_ok = True
                    lines.append(f"```diff\n+ Token valide — {d.get('username')}\n```")
                else:
                    lines.append(f"```diff\n- /users/@me → {r.status}\n```")
        except Exception as ex:
            lines.append(f"```\n⚠️ Erreur réseau : {ex}\n```")
        r2 = await check_available(session, "zzqx" + str(random.randint(1000, 9999)))
        st = LAST_POMELO.get("status")
        pomelo_ok = r2 in (True, False)
        dot1 = status_dot("online") if token_ok else status_dot("offline")
        dot2 = status_dot("online") if pomelo_ok else status_dot("offline")
        lines.append(f"\n{dot1} `/users/@me` — {'OK' if token_ok else 'FAIL'}")
        lines.append(f"{dot2} `pomelo-attempt` — **{st}** · `{r2}`")
        if not pomelo_ok:
            lines.append(_fail_desc())
    e = discord.Embed(title="🔧  Test du token",
        description="\n".join(lines),
        color=C["check"] if token_ok and pomelo_ok else C["error"])
    e.timestamp = datetime.now(timezone.utc)
    e.set_footer(text="✦ meanings · tokentest")
    await msg.edit(embed=e)


# ═══════════════════════════════════════════════════════════════════════════════
#  🖼️  BANNIÈRE DU PANEL (JPEG 960×540 encodé en base64 — ne pas modifier)
# ═══════════════════════════════════════════════════════════════════════════════
BANNER_B64 = (
    "/9j/4AAQSkZJRgABAQAAAQABAAD/2wBDAAUDBAQEAwUEBAQFBQUGBwwIBwcHBw8LCwkMEQ8SEhEPERETFhwXExQaFRERGCEYGh0dHx8fExciJC"
    "IeJBweHx7/2wBDAQUFBQcGBw4ICA4eFBEUHh4eHh4eHh4eHh4eHh4eHh4eHh4eHh4eHh4eHh4eHh4eHh4eHh4eHh4eHh4eHh4eHh7/wAARCAIc"
    "A8ADASIAAhEBAxEB/8QAHQAAAAcBAQEAAAAAAAAAAAAAAQIDBAUGBwAICf/EAE4QAAEDAwMCBAMFBgUCAwUFCQECAxEABCEFEjEGQRMiUWEHcY"
    "EUMpGhsQgjQsHR8BUzUmLhJPEWQ3I0U4KishclRGOS0iYnRYOTlMLi/8QAHAEAAgMBAQEBAAAAAAAAAAAAAAECAwQFBgcI/8QAOREAAgIBAwIE"
    "AwYFBQACAwAAAAECEQMEEiEFMQYTQVEiYXEUMoGR0fAjQqGxwRUkM+HxBxYXU2L/2gAMAwEAAhEDEQA/APIHagxFECiaMBUis6hzQgUNFhQFdX"
    "VxpAdXV1AaYA0GK40U0CBnPFdNFnNdQAM0HNCEmjhIHagAqU5owoa6gdAV1DXCgKOowFclNHAoAAJzRqCjRigGwBQ0KRmhANMiF7TQgZowBoQB"
    "QASh7UoUiKAJoAIB612eTRgM0baeKAoJXAUqGp4NHFuo0x0NwKMkd6dItFKp0zpylRSChk1IVNPMOIzzUla6MpcU/R066QYB/CmBUHmyhZxSfa"
    "p7VdJeYBlJxUItCkkg0hNBK6hg0IFAUFg0IFGiuIzigKAoSBiM10UfYYnIFIdBIropQJrinMU6HQnFdFKFGKFKTOaKAT2mhCacQAkCM+tBtjPb"
    "0pisR2HmKEA9qctpCuKN4JOYoFYgPelURETR/AJTuTn0rg0RgigTOAnFK+H+6MZOK5tszSxJRkjPAoEhipJKqc2NupxZ7JHegCMhR9aeWTpaV5"
    "cjkiKABfQsLPjjzBIA+QED8hTRaglRBmRUteak2EQ0nz9t3Yf3FQjqi4sqVEn0xTYAAlboIHyFWXp/qG90tSxblKg4dywUzuPb5fT1qCba2IlU"
    "ScmhS7sVuTjMigD1L8Nus+jdJ6Nt2+qLi4u9fdufGuGkQgNjf5RIgYEqzkkkTECrjr/T3RfxOurW+VqRtrhhHheCknxCAvmN3l++ORyPTnxgzf"
    "vpOVGB+fzqd6f6nvtNvBdtXLqHRgKBMx75p2Sv3Jb4zdNL0Dq+701plSG2V+VJVuVBEgk/KqfaIdZdAWNk4IUK9Daf8ROl+o7lpOpackXX2QNO"
    "Xz6wHBDZkoEBKSVHGO84qvdS9BdK3Duq3Oka22saZbh0sg75jJ3KwJgQEp7lMxmQGvYyZTaVAhRMHmKAWCtgLe5ap4ipl/pzWSg3S7F63t0+bc"
    "6nbjGc57j8R7U1s2btV2LdIUVKwAQEmKdEBu3ZPpRhIk9pp0zZOAjcARMSDzV303o5a7RLrz211SJ8PaZnsP8An298OLDplf2jw3FobbAhbhOf"
    "cAU9oiL0PT0uthxwLFukwpSe/sJ+lWf7O080FNk7ZyCCDNTWj6JYPvpbOptMtNJ3IaKgeD3Pafr39KteldI+IvxvEYfaSjcnwzKTPf8ACD9afY"
    "KbKEOi0avZqVdpdSiPIlPJMSP5VkHVuhXmkao5avJSdiZlEmBAOZ+dev7XR31ISgMqRu+6Y7UTV/h9pup6UrT9rbTbqy48sD94ox/qIMZj8D6z"
    "SfJOjxb4EIMCCRmaaOq2ymZitU69+HN9ojL12lk2+nBxzwnbhwJW6kEQdv8AxPsMTmV3ZuI/eKEA8AjJFJoiMXHIEDvSU0ZxPmNAB6VGhj/TNM"
    "evWVuNqbSZCUJUsJLiiYgScxTO5aWw8tlxJStCilQPqKFC1JIIJEcZoLhxTzy3VgBS1FRAECT6CgBMR60PhKWCUJJgSYHA9aCIxSiXFpQtAMBQ"
    "hXvQFjcjNAQBSmyTQFHoM0AmJChiaMUZodhpDbChIiDmuAo4RQ7MUUIJ3oRRgieBRg0e9FAEFGHFHDVGDXaKYBUcUaBRgyTxS7FopascDJJpUR"
    "EUx60qjjmljZqBEJMHgUq3YuKO1KStfAAE5qVBYk3AEDJpROCD3qTttFuVJSQkSrFSSOlrxQDbaZB5X9T+H9/KpbWRciBbIBBNOW1CrQz0ZceL"
    "tK20tIRuW6rifQetG0vozUNUvyENKt7YKjxHUkEJ9Y57/KfTtJRZG0ysFUmRSjc9+KuF/wBFvsPKbYQVhJhIkFSx/qj0xxzTR7pq7aCvFbKWx/"
    "GP4scD8/wqW1iuiukZoFCOM1LKsUIty4ppf3tqT2B9PemqrYpysR6CKNomxlsBxGKJ4W44HNSCbNZAJSoA/dkfeqz9M9E6vqb0JtChCRK1qPE9"
    "o5J/v2pUNMpjVm64tISk5MAd6tej9B65qaGxa2q0lYCipwEAJMebjjv7xia2PpL4asreShDai8BtK1iA3/zmYz6e53DROj9PtNPZYUFNNISnxF"
    "K5WQZj0jPYfzmLaRZGLl3PPXwy+Fd1bsK1C68RWQEJiN2ZBHrBH1ieOdU6a6GRp0XFwXEtjKAr+ETMc+w5/wC+laq/pOjaeLl3w0oH+WkY3d/r"
    "xM/WqTq3UC7gF91xLW7DTU5n37ACckx/RW2WbYxD609bWFvC1GAnyDuRWB/Em/N5qLgQR4CfKhMZSck5+ZUfr+Fp6y1q/VduNuXCBxPhKwgcjI"
    "5J9qzPXrzeTJEJPlA9fWppUUTyW6IG6WGwR39KjHlblbj60rdvSsyJP6Uxc3qUdpMd1UmKxPUQpJKCPnkUwDRI9qeKSpUCCfSaOi3/AITPufSi"
    "h7hmhqTxmnSUjwhHalwwARtBjuY5pdm3xkH60BdjLw1ciZ7ClkMKHm7qH4U9RbGdygc808ZkeUolJEQR2poTMJSmKNQTigmsxsDE100QqgUG+K"
    "ADzXTRCqgmgVBiaEUQGaUQnFAUAaLkmldprgkUBQRKKPtilEiuUBFACddXd66kM6urqECgKAo6RmgjNHSKYM6hAkgUZAk0dKBQIJGaOlNH296E"
    "JoFQWOK6M0eMxXFOKAoJGK6KORXRQFAV1DFdFAARiIoRQkUBBoGKNkA04Q4mIkUyBxQiiwJJt1I70+YumxBkVASaMFK9TQBbrXU2myJIqRTr7S"
    "URINUELV6mjb1nvQmFFp1LV2H0kGqxeFKnCU0QlR71xSe9AUJRQgUoE0YJAooOEJhFDtpSPwoQjHNAWhOBRhOB2o4TihCfagVhQme1K2tup50N"
    "oIk+piiRml7dCt0+lAhFxooUUntQJTJpw4k7iCZzRUJyMUAFSieRRg2AaclACfKBPf2oyWwpM/lTAa+Ht8wymnTA8s4NGSyIjkGuShTZ77FYkU"
    "xWLssleAISfWgcRsEHn0p1YqaClNmdpEj6c0m5L75KcScCmRG5a2yrBAxI4NEKQqlHVH7oPlHFA2kgExzQNCS0CRg0BWUCQBNLOAxiiIR6jHuK"
    "QxquVKM5J5NGS2pOePenJbCiJABHtQqTxOY5oASS2Rknn1orm2JxTnas4CdvueaHwx94iigoZhC15GBRm0KCkkkmKccHMVysk4A+VMGzkXDzKS"
    "W1FJOCe9T/AEl1VqOiupNq6QjxELW2eHCk7kg+0j++RXljB5FczG4KFCFZvPTXxBF+HrbqRVulp7c42994MECQAOFZ7d8jIISJDpiy6QN26uwv"
    "/ttytAWt24QEFWZkGZ7gfQngicUt1b7JoARyMetA7qF5aoht1ba1AjelUH0/nVhGzVeous7a2v1saUv97/5roUnYlAM8n2HHGc8RVa6i+JlxcB"
    "KGLRkLSkAukyXCO/sOOD/IDO7i5V4fhgqiZUZ+8femhXiTUGxk4nWLu4uStT6itXPoO0Acd/1q+fCn4jah07qPhreQ6w84PHcdlW1EyqBxuMcn"
    "+tZYysoQViM4E1zTpSsZMTmiwvk+hHw26k0Xq7SmluFti6uSrw7eZeLaTG8jskmf7mrbeaGnxkG2aaQ0ExB9fU+tfPnpTr/XOnEuf4NeqsnXgA"
    "u4ABWkf7Sfu/TMj8PTPQP7Q2lJ0Gzt9a+03+pu+Gw21boJKiYAkRJJJIESScEcEp36FsZJ9zReseg9P6obaF20HEtJO1KxuSVZzBx3/lwTOOfF"
    "b4K6ZpmhnUXX1BCXAu6uVKAWowAUoB7EzHyHJIjedD+IHTer6va6PaXbT9+9a/anRbqDrbCNoUNzifLJBkQT68FJMl1loTPUOhO6e8lCwfMhC8"
    "oUqMbh6f3kYJud8g4prg+aGqaf/wBW4202pKEEx8qYqt9hgCVV6y+IXwKRZaZqGoNPM4WoMMoO0rJI2CDMDknM8nEGfOPUWh3ej3amL1hxpwnA"
    "Wkifx/TkHBzUqXcq5XcrP2ZR7j50cWyQIMzT9ooQTuTu7Ck4SFUqAaItEgFSpJ7CjIsZEk5PanqEGfWlkI3YAqSiQciOVZbjtRiOT6UYWTaUzk"
    "mpVDJAgCl27UHMVJQIubK+qwMEjKlcD0rnNPWiAmSaszVnJKgMjnFLM2O4ztJp+WLzCqosClJKxuV2Apy3oywnc8ohShITERVrttNCXCsoJUeJ"
    "HFPxppUNy0nPtT8tC81+hR0aMoxCvpFLJ0RcxuP4Vd06bkbEKPqSmuXpdwcBv8KNsQ3yZSjohSJLn5Vw0gD/AMz8qtzukXu7LZj3op0a5TBUjv"
    "2qLSJLd6lYb0pAxun6U7t9M2kQDM1aNM0Rd0pxKVNoLaSs+IqJjsPU0/tLBpKgVtlYTlQopA2ytI0xx9wSlJkcntUhZ6SkAIaRsRyVd1VZGtNR"
    "yhIKTx/SpO1sGy4lTgGMBAPPzpglZCWOlplPl2gn04HrVn0bRQ8raolDQMFUZUfQf3/wq3aoduEpKwCR5UCMgf8AcVZNKQwttLrK23EmFJLagQ"
    "AeOKLJqBHDRUreBUPCaR5UtxBqYtdNbZYO5pJBI2jvjvUgylorQCtvesk7d43fhTouNBiLlLbaU4CiYn5n3JqNssUEiCTZtgq2oG5XeIpBei27"
    "8IcRvByo8VZbayW+vyACTMjgVN6f085eQxbCEgDxHVd/YCjcx7EZ/fdHt3yG3FMJQwwNqQEAHOQE/kcUtZ/DCxulC4dtgpYgpT5juMCO/uP7Nb"
    "fpXRTFkx+8eXcjdIaIwTxJ/Op7TNHRbrD76tzsYSOE/wDNReShrEjH7H4SaS3aoddtkMvOZUrwkkpSDwmUmFZyauXTPQrNnbMtu2rVs02PI0iD"
    "tHcqP8Sjxme+c1eiyyLo3DitywkBIPCAP75pje6i2FKKleGy2JUe6j6ClvbHsihi+zpui2/jBtAVnaTypR7/AD/7CqL1L1Zcfa/EUStlCoQzO0"
    "H5/wB/8yHUuorvnt0FBCSlA/0D+tUHVbdx0qgFKEg7VVKK9yE264Eupupr2/c+0Xz6lEEBCUGNoHAH4/j9Iq2qa1cv3LjzqwXVCEJmQ2P5mlNR"
    "s7guKWkkhIhIwNvOaq94S0paVSSO0VaqRldsJrWoLdbSkbUgYJA5Pr+VVm7c3IGJUKkLp1UneAT6VFupUtZ9KLEkRbrfiKJOBOT3optyfKlJNS"
    "YaRERzyaN4QgBI+fyqNEiJbt+8fM04QwQI9e1Pg0mYCRHuKO2gFQjvRQDb7MlIAgH6UdLOCdv5U9LKsbQPlilfBJKZAUe5/nRwAxQ1HmUJ9qMU"
    "wUn9adFJnyk7TzR0WwcV5jiJmmB5v3Gumg+VcnJxWSzcD2oCaV2Cg8PNACYBPFKJbo6UilUwBxQISSiDSiIiuNFoHQZRoo5oKMlM0AHTQL4pRK"
    "cURY/KmR9RKhA9qPtPpQxikSsIBQgUdKc0ISSeKBWBHtRwnyzRijM0ohODTEFbTEUoE5ozTckAUqECaA4QjGKMlOY9aXKJSDQoQdwPvTFYgUGu"
    "2SPenRRBxQrQVEkxJzQG4Z7KEoily2RiKAtmaKDcIBPrRvDzSyW/anDbOOKAsZ7McUQpp+tsdxSOzNAJ0NAg85ihCM042GPag2e1AbhAo9qEJp"
    "Yp71wRmgdiO2DkUo3t2mRk0cojtXJR2oBu0JhOZihCaVCMxFHCJwBQIRCe4rtsnApwUgA+1FbTJkjigVMSCeMUqWxAg048LyyK5LMnigKG4RRV"
    "Aj506WiBmkts0qChNCPUVJW1qQAQO1Is26lJ3Z9hVks7VxbaSgJGBBj9akkJ8FduWCHiJikktwsd45xU7q9sW7mNuSBJqLLexwjFDQJjpm0Upj"
    "eNoHoOaKq1U3CtpKakbRr90hURIp8hoKTJiIiD3ppWRbItu2Q6zuHEYikihCE/Z3EZJwe4p8+w5aKLrWWp8ySaQK1PurWpI8MDg/wjt9aGAyVb"
    "qaeLa1BIB+9yAPXFD/ltkzlWBHpRnNyzvV37mm617l4iOwpEha3ZLyw2kSpRgCpHUtOTbWwKFEkYNH0O3SB46wQrhH9a7UrhaypC8oCTE8/OpV"
    "wKyDc8s/lXJcB4SaBySqfwog8qQpO09o71EYooKORQoWRAUj6g0DboIiPN6TRpzCkEe9ADrawLTxfE826NsZ+dNi42f4qI4pI7j8aIc8EGfegL"
    "DFQn1opNJwRIH40Cy4vkxFAULTjiuSYVzzRElQMzj0NHIJTQIkrBxQaWIwDPNFunkllaRn50lYkhRTByKI+g7lGDBz71O+CNcjJ0krCjRSoEQa"
    "FRO6CJiiGSr5VEnQdKzMTjtRiTGMUlxQlZIiigoBajOc0KX1jkk0ms5ogPpRYUWTprqTVdJvEP2N28wpKkqO1ZAUQoKG71yAc9xNbG58cviQzZ"
    "AOXCrRq4Z2sLUxthOJKDAB4gHMCQI7ef2XNhk4q065131DruiaXo2ram7d2WlNlFk2tKf3STGJiSIAGSYAAFOwaZpdn8XdZaYbaFwtb4O9d284"
    "XXVKnk7pBiT2/nNT601+213Vd7Lzty4UBCrh/BXAyY7e3tWeu3ayCQrNNjdOFUbzTciO1ku6kblBJBziKSAg+YYqKVdLSYCzA96RcvHOd6vxpW"
    "PaywtKPYflT5lUidsH5VTReujhxQ+tGTqD3Z1f41JTIPG2XtoBRyiPlT1pIMDbWfN6i+P/OX+NLt6jc/++WP/iqfmoj5TNGZYk/dOewFSNlakk"
    "fu8H2rNrS8vXVAJec//UauPTWnaleuoCVPEqMDJqUci9it4mXLT9NccPkZUZ7xU7Z9OrUPM2d1THR/Q194Tbtw48M8Sa0Oz6cFo2ErScDJUaUs"
    "q9C3Hp2+WUDTulGzCnGwfYCpFHTVqyJUyCqJ+lXC4LNpEbQR37VS+p+stLsQsF1LiwcgVXubL3CMRjfaPbwopA2p9armppt2GVFxTaQeBOaq3U"
    "/xBuLha0sKShucRM1Q9R164uVlRWTPvRuoqasvl3rFhbx50qUOwHNRt11i20hSGWkQfXvVBeunXDJVSMk/Ok5sagXG4631GAGXAgDjaKa/+Mtc"
    "KS2m7ICjMkAn+/79arGfWpPQdNuNR1Fi0tkBTrqwhIJgST61Hcye1IdoudQvX8uuOvLHmKlSSPc+lXDonR+qtRtHW9OuLxqxCx4ikOEAqA4EZP"
    "IkDPGDArT/AIc/C/TVt27KnUP+KoF64QTKo/8ALTiNpnJ9h3iPSXTvRui6ZpzVuxYMMpQAUBDYBTz39cmi6HGLZ5m6b+GHVFm60U3Fy0u9gNMt"
    "KUlakjcSpRgFMEdgTBPY51Lpf4PXDFmj7ZqSri78Ql5TxKgmcnbPeTJPc/ntDNpbtL3obG6NsnJiZ/WkLjUrdpCilSdqTlc+X8aW9+hLYiuWvQ"
    "enMW1sy0SypsS6tHLp7fL+/pNWOl29o8rw1CEjyj0Hf61BXnWdsh1SGVQmMuqP8vw/7c1LqPr5xLBtbQBsrkKcV94j+XP98UcsdpF91rqux01X"
    "gtp8ZwGDCoA+v8qibn4hWDDO0tuLuMQgH7x/kP7iscvepkJCwhalvGSd2QPc+vP9963qXVy7YKWlaHnTME9j6n1p7UQeQ3a/66tmxtWpLjqjwj"
    "v3AHf+/wAEL7W7feyzc3LTbzgBQyVgqz7DmvLt51Ve/bC8m6dL6vU8f0FMrjqzUkPOXCrp1y6cMqcKzI95mZqSaI72enNQuETCcmSYmop9O8EG"
    "DPM8VimgfEC8YdbafuUobUqXF8k+qiTyZ/XPvpHTvVFlqa1q+0JbQpIDYJkq+fvj6/SnQ1JMkb+2SpoNkDcfTtVSv9AcJUGQFqVxPOf1/Kri5q"
    "OnuXgsw62t5SshKhKcx+uKeLsA2RC9wUnsKE2gcVIx7Vem3mkE7VTHmVzH0+eKrV7aqa3BBUU/6jW/32lNP25BQk+qT3qoa302lSSWW0pOZAFT"
    "UiuWNrsZL90cD8KWZXsAUTk9u1SmsaPcWjnmQUpmRUK9vSYMkjn5VKyoMB5wSMd6cNbRJAPoKaJdISU8A9po3iRAnmlYD9e2AVfM471ySlKDtV"
    "j9aYeMUiVkweKEP70zPfPalYx2gjxEFYKhOQPSnReBeUtKENA8JHAqMS7KRBgp9e9A5ckqgGIxTsVnn4JGe9GSkAYrhQishtBNFmuNdQAI5o0V"
    "yBRyKQmxMmgoVUFBI6JNLNJkUknmnDQx9KZFhgmKIsSTFK0BEmgBLbRwjymlAnAoyU8j2oASQjzUcJijbTSm0T7GgAmwlINHQggT9KUWjaogUd"
    "ABQod+aYrAZCQoH3pUpAVE0lwKM6cz2iaYu4sAnYeKABPrSLa+fehSuDQLgdK2kg+1KqZCFALiSARBmm6FApFLoyBB4pgxNSBmilI45pZYzx86"
    "TPeBQAKECJpwhIpFGKWBkYxTEwHEg803UjNOFGZB/GkVzMUAggSJrtk8CjtiTmjpRnNKiQiW5APNcGSRJFO0JwRFH8InEUUKxipr2rktkEYipI"
    "WxUgbQZFKo051xhTyEEoT94+lFBuItTSgcCjst+tSaGQAQocjFC7bHK0I2g5+lFBuRGOpQBt4PNIbSheKkEoSpW2RnHmovgcwnBIilQ7Otm/EQ"
    "dszIgetKoZUBtAG44zR7MqS442sQdsCP4SKB90SVnE06ENLpBQdpEGgs2FPOhKU45J9BQpBcVmrX0/oS126XHCWQ5yo5MfKhcjbpEOllKVJShB"
    "HaOZNXDTG23GWVIQAhSZlQ4j+c1Iafp9jaFJQhK3Ty6sSZ/lT2zbttiXEqEGUyDPFTSoqbsqPVFttuAogJAT371VrkBDqh6Grr1m4kFoSknafn"
    "z3qj3RBeJkZqLJR7E7pCwu1Lc5AB/A/80vKVFYIKVJSSI7xTLSVNLsS2sNyFEgmAfxpW4aJbhDykpIgq+8TUkuCL7jS4fXeOJZalQnA9fem9yh"
    "Laylok7RKiTSikKtP3qVJKpxFM1EmVK7UqGgrrm1G0cnmiWwC1AKJicmilBUTnNOrVrZzO6lRLgkX3vCYAbI2L+6Acgdx86aLf3hYUoGRwrmPn"
    "R3QoswJ8uRTRTQUjuTTEqG4Mn2BoXWFeAX0/c3bT84mhUwoChIV4ZRJ2zMe9JEuwzJNHS+pIg5FctkpMjigDO7g5oYxYOJWPKfpRSRHakdhSYy"
    "KGTwqkFBlqnGaJE8qNcc1wmgYqgqiJBpVs7hkU3TPrR2htUKYnEdNK2rSZpdcQZqPUVA4NOFbiJ3SDmKCNUIXACXDH40iOaPcgiDxSO4nFF0SQ"
    "pH40Bou4nvRkbd4CjCe5osYmoE0TKTTnUPARcKFq4pbQGCoQaZKUSc0iIdSz3rkr9aRMzzQA+9A6F1qwRNNlqzzSk0g7M4pAjlLzSLquM1xJik"
    "lkmixnFVCFZpMilmG1KUABk0rGLMgqVgTUzpmnuvrSAkmaW6e0dVw8kbCZOfet86E+Gttf39u5ZIeNupKQPFHmKu9SSI9+EU/4fdA3WpvtnwTs"
    "kZIxXpfoL4a2mnWyFutALicjNW/o/o6z0OzRLaS4BjGB8venev8AUFrpVssq2mMETkUOXoi2ONLliFyxZ6dbxKU7O/FVHr/4g26Wkh9TKQ0CE7"
    "cFX5+1UP4kfEtKfEat3BJxg4SP51g/UvVN1fvqK3lKkzyaajXchLJ6RL11t8Q37oqQw5tREQD+tZdrGtv3SySsk1G3Fw46ZUTSEE0+WV03yznX"
    "FuSSSfXNJwTThthau0U6ZsFrIB5NXY9NlycRQ6I8JJx2oyWz6VMsaYkK8wmnzOntJEbJPyrpYuiZ59+B0yus263FgBJn5Vq/wh6NOp36F3Cyww"
    "ghTqp2kpH8IPv+k0w6W0H7U8mGQBPpW6dD9Pi3QgrTsYBG8DBWfQe9Q1PToadfFK2Spmn9C6Gwyhu7LSQEDa2kfdA9Y/v883G5vhbsyZKz29Kg"
    "NFvkMMJSW/DkABMQEpH9/wB5pn1BqySsNMKJWQZPYCudHC5yokL671KrwlNNAhG3zAHJ+Z/pVE13qB5TCUPvqSyjCGk9z7x8/wA6LqmppSgpkd"
    "+TyapusX6W1rU8sF35cCtsNBfqKrA1fWlJSp1wEFU7Ug8fOqVq3UC3nClLkqAhZBwKZ65qyH7lbTSyUn7yp5qCuClRgYkcVe+kTq0ytp9hfUtX"
    "c8PYhQBIiBmoW5vggHcqVq7k0N62oElBJPaod+3fU6cFSiJPsKxZNBmh3RGmKvXG5W5Csnk0it7b97zUhtUISkknOKa3DyyopGI5PpWNpgkKvv"
    "5KiYTSzPUN6yYadKQIichJ9Y9ah3nSoxMikszSsbRonQ/VLtldeO6UqAcStx5wkqJH1z/xWqdK/ENF9c+JfKASow2kcAe/vXmxDqwAkKVtHYGp"
    "TT9TdacG1RTHoampe5Hldj2LaX9rftoWhaSkiBtOBQv26XJC0kK+XNef+jOuLix2NrcKkTJBNbJ0z1Pb6rbgEg7YBUePlTZbGafcjuo9GDrZGy"
    "U8mBmsy6g0lbLqlBPl7RXoG5SzdNJUgJIj0qpdU6Ei4t1KSniYAFCkRnjvlGCv7m1ZTtA70RhTjziW2wVrUYSAJJPyqc6h05xhxSVIWnaYyKqY"
    "vbrT7wP26lNOJMoUOR8qkU0PbhxTayhZKVpJCkkcUn4hSAZgfpUQ9fLdcU4pSlKUZJJyTRReKwSZ9KQ6Jo3R43QPWkxcgGJqJXdbokRQpfAPJN"
    "AtpltcK6urMbADXUMVwHegiKoxmhJFckYoFccUxBFCaKBR64CkNHIGactDIBpNCRzSyBHFMXc6JoxGQfajFME0bbKU+3agAAnyH2NCkFMKI5o6"
    "k7VEAmKOkDwuODTCwrKZWR6ihCaM1hwcDNHHMAcUEGc4iQk8SKBAyU+opeNzaT6GKKlI3Ax3pgNooViUClloAJxRdsp+tIBuAQqjJMHmjqT7UV"
    "QzQNsUbPantokuEIAlRMY70wR96ndu7sIINNESb6m6c1vp64at9a0u80551sOtouWi2pSDwoTyKhAJURUrrev6trf2f/FdSu7427QZZ+0PKc8N"
    "A4SmTge1RqMH51IOxyEkZpTAFB3oaCNhFTRSCQDSpT70CkmJkfKigTAaEE0ttM0mkQRTpoDnvQMMw3P17U7tbYKgnikkQIFO2lbCUipxRXJtDx"
    "u2SELCYSYkUklpxtBSCUg8pGSf6U908FboCyPOCPenlpZqfWGWxuUo7QlIkk1Ztsq3MimLTeyJH3VZ9u9Fv2vDYwlUqUEjHPyq1r0S4sUlu+t3"
    "GXFEEtOoKT7GDmoDVUpU+EJVhGZB7+lJx4JKVsr6mwowUkD3H5UohI2qG3IMT7VO2VjaPNOi7MERECef6Uwes/s7YKvNGIBqGwnvsZK2h0LSDu"
    "UjaqO1RlyrcqI4qRcCpkcmmbludwiagyadDvp61D12FuCW2/MoevtVvuNStUoSGnFlaTuUEHBHpNVext1bdiThQPfk0uhlaVAnAHPyqcU0iEmm"
    "+Re/1W5fdKfF2tCQEowDS2kaw81arYUZgygYx61EuNr2yB5s811s0oLCTyQaXINof65eC4tGiTPmMyIM1XH5K+3FSN824W4HrTL7OskYNEuWSi"
    "0kKWqtrURJJxT5jxPDgrIkeUe1I21m4qIE+tPVWrm0DvUopkJTGLoKjAzFE8ArwO1SSNOXIO4QfSn9ppC1EcZqSxSZF5ooiLTT1uGYEe5pw5pz"
    "xSFbY+XNWq20TY0CCJIo67GIzwOauWJVyUee74Kg3aOnETGDmiqs1yTtAjHNWV21QFlUgEiDApncMAAkRik8SJLKyurtjP8AzRDbmTxUs6hIP3"
    "hSGwSZIqlxo0KbaI420jNIKt1JNSxQmcmuU2gpIPPao0PcRBY3jMU2fYKDUo5CFGM1HajcIaTviZMVFk4sZKlJxRkq9cGnFrbOXts4+yW/3cbk"
    "gyrPcDvQGxdSTuC5ByNkH86W1j3qxKYrguCO1LiwWUzuUDMbZANcLFRkFOR2K+1Paw8xCJck4FAXFkATT1FhMBKUknsZNFuQwykJ8BhagRuWJG"
    "fTmns4I+ZfAyUpREE4+dclM8fhRCdypEAHIFHSD9ar7llhdsH0oSMUpsJFAGyfWm0B1nav3lyhi3bLjqzCUjvTd1BQogjIMEU58Jfak3Gld+9I"
    "SGpFC02p1ZShJUUiSBR1oIpXQkbrrxI4M+o9c1JcsTfAiq3eSMtLH0pBxlz/AELH0q1ptA6iFIQ3IBIAifekfsym1KEAAiJmam4EFMqimXeyFe"
    "+KRU2ocyKtrlpmNqyrn71HZsPHcCUoVJOPQ1Hy7JeZRUWbdbiwACTVm6f0N24cSAgyTzFWnp3ptNw4N3jYPZIzXoP4a/D2ycUwlFolaikHxFJE"
    "/UcT/SpeVStjU3N0kVf4ZfC66FxaO3LCTvAWkAzI9/SvT/S/T9lolkEpbQHCnzEDj2FOtB0i10i3QEJRvCYUqAMCqr8QesGLK1dbZd2pE7lD+V"
    "Vt32NEY7VY86z6ws9LacbacSVJGVzx7CvNnxJ+ILl1cOpZdJQomQDzUZ8Q+snb15aW3VBIwADWY3a37t2TMk1OMG3SKZzcuANW1R67dMrJmo0I"
    "Us5BNTdnojzoB8NaifQVPab08hEKebJP+kprraXo+bPy+EPHBy4iip6dpb928lppMqPE4pdFjtUUqAkGOK0pnp5EIS1bFtZGFt8q9qtPTnw0uL"
    "9xJU2uCYg7f6V24dIwadXNm77BNfedGM2+nrJGxE/SpfT+n7+5O1q2eWTwAgmvVvSfwd0plAVdWu4x/EQT/wAVo2jdG6JpgT4VqCpPBUZrPm6r"
    "ptP8MOStwhDizx/058Lte1JxIFhdIR/GoNEx9Ks2nfA7qp5e8aepKAcFxQSSPka9dNtNtiEICR7Ck7l5LaCZ4rmZOu5pP4VRByXojz3pPw01DQ"
    "WfHvLdKEoGSFg/pV70HR7nwEvKZACfuJP8P/Jq0vuqvLjwxOyc+9StnZpRt8oCUjA9a52XUzyu5kCnXtvcoKR4agpQkJgyfpUDq+naom0cft29"
    "6ihTjsqAKEp75M9jwPT6a8W07SIGRBMVHarplm/pr1stmGVJlaG4TvjME/zkfPmp4dUo8UNJM8ya3qa7ZannVFfOxEwD/wAYrPtb1p9/fKpUo5"
    "IJrUviT0w82+t9SgklUJZCICBHBP0/KsY1a2fbu1MeGrdz8h7+1er0uOLimiWTDKKv0GLlztBmZ7D1PrQ2KLi5uAltJUoglR9AKXsdKevHmm22"
    "nXHHFbUpSmdyjwK1TpD4fhqX7jKgnc6E5S0TI27hzj++9apyhiVsrUeTMl6bcJWUuJMRM8gj1pu7btFCmwNoJ7Yn51s2r9M2zbDzpAS0hIKWxy"
    "fcmss6j8JF440zAcSohUfdTGIHqaMLWfiixYt3Yrd3btpaU0wIPKlHk+1QN1ZL2yBtSeT61ZlpPpOaBNoVkFScGnqOk4syqqG9M32KdcWhR9wE"
    "+lNygpMHmrq/pRUPDSFEqPbk1G3+j/Z0Q6DPt39q89rOiZMXxR7FE8M4d0V5ttSp2JKoEmigkd+aeOsuNAlBKREEU02HdBwfeuFKLi6ZVY6trp"
    "bZHt71c+murLy1tvsqHtrRWFEepqggxSrLxQoETSToTR6Z6J62RcJbbuFgx61pFm7bXiPLCwRP4+teQNB1hbLqf3hABrYugutSNjDqpT2Ual37"
    "E4Trhlr656VFwwt1tCTMwfSsM6m0S4YeVuQZGM16dsbxrUEfu1hQUO/Aqt9X9JsXTalhtO4/dPrUov0YZMd8xPK13buNrJiADmmoJFar1J0eWX"
    "VgAhI9e9Uy50FxCzCTHvTcH6GfzK4ZXwFCjgKipxvRF90Glxoaowg4GaagxeajGQK5ScUpHtXRNYzcIgUdOa4pM4owoFYIFCciuGaOE9+aYCe2"
    "YxRkpk5pQJo6UwQaQBQgpMERSiR+FCsGdypM96FBwR3poA6YLmfSig0IUAoH3pNSvMQKYhda+D2gUTxRtUOT2oiULcgdhTli2AMgbj70ITpBbd"
    "LjipAMDOEzVks+m7q+0q51GzdYuDbDe+wk7XUI/wBYSfvJ9dsxycZplaWTiynYhSzwQkZqW097UdGvmXkl61uGjubUQUqH/FWxivUpyOX8pAFO"
    "1Cge1Jkirlrml22sWr2raS0lm4bSVXlikQUwJLjY/wBPcpH3eR5Z20twFJioSW10ThLcrDuEFc+tAAIINEUrANC2qFAUiQZTcJnsaSgAZpRxcS"
    "KRJxQRBxPtR0maSJmjIFADhETSycxTdAk08bGIpg3YSRxFAlUH2px4UjH1pu8Npx2pgkgwVNdPJNJJVBHalCoRSCjgQMgClm3MehpmpWaMlwgg"
    "c07BxJJtzuTTpDhUsEx74qLaWYFOW1/T1qSdEHEmmHlMuJMgEEEe1Tekai7aXjd0w4ptbawtCkGClQMgzVSQ6SOfzp2zclJEHjnNXRmiiWNmj9"
    "bdY6j1RqA1LV7gXd0EBG8NpR5QIGBAqnrYZJlwAnkJHE+9MP8AEFZBP50Dl+okEQD61O4EKmP3HUoGPL9P0plduqcUBnaKTNyVJwlM+1clRB3F"
    "M0cMatCfgqUQduPlTq3skKSSs/ewnHFJreMwBH1ozD7gI7/WkoxsHKVDmzZS2sSTg+nBp79kQtSgICR3pK3C3D92D86l7S1cKfu/nV0IIonNr1"
    "IpWnJlatpJPM0kq1QhYVtMJqbuLZ0Iw3ifWou73pGUx9acoRXYIykxndWyFoVsHFNre1SoiU0u8vcImfrR7QjEms7psvV0SWnae2eUDiadPWTe"
    "0w3FDZOJAJJPHM805uHUlvBHpzWqKjXBjm5biJDKA4E7TFS1gGEZIyOBUPeXO1R2gc0i3fkCai5xXBPy5SVlvDrOCSRnsabXTrQnbhJFV5OpLP"
    "Bj60qm7Co3Kk0k4sPLaD3hUqVBMRxURdOLEgzFSy7poIjntUPeuNmdp/Go5JKuC3HF32GTiyeTSBcINEuHkp701VcA1jbs1KI7Lp4JmuDhIzTL"
    "xRzNCXAUzuikTpA3CyBmoPWFfuwAf4qk31+XmofVVSlInvUWWRQbRLu4t7tJaWpJ4+YPI+VXiy0i9vSpdtb3DqSJOxBOPnVB0zF43HrXuT4LBx"
    "j4WaShbjTax4hZSgyS0TuE+5WXDHyq/Cr4ZTm4do83WXQvUV2f3Oi3zucHw1fyFS1n8LOsLlspb0N4JRBUFIIIn516v+0Ni0KReKcWVhSkIbKQ"
    "CREk/wA6UaSxcRDr7jYID5UOVdh6kCrtkUU3JnkTqboDXeltKb1LVrUW1q+4pkLSsFaSACryz6H9ay3VFhLhSlRIBgYr1t+1SptHQWlpAUAm8d"
    "AB9NiT/MRXj25XL6U8mZqjLS4LsS7jhCgkxSiF5imqZ5mjDnmqS8fIcIFSWh2rWoakxaPX9rYIdXtNxclQab91bQTHyBqGRPrS6VEYoFwOrgBt"
    "1aAtKwFEBSeD7im63BMmgKztmm7i+aGHAlduDYc84q4/CzSW9U1Ky091krTc3KQSOSOCB75qi3CipwJHatu/Zx09dx1hpQ8VLSW1eKFKMBJgkH"
    "/5au06uZRqW1jZtdp8Hej71LjTGlag02YUlSbgKU37EEeY4oj3wK6UeSp1q61NpsHbKmkmPU/L3rZ7Bi3R4oddUEJ8MJUhclODMkdiZ/GnKEWo"
    "ce8N94uxKkr429iJ/hrVOauqM8INq2zA3fgP0yptLreu3KEnG0WpWqfoRilLf4BaOlwG01910xkqtSiD+JrXfALywuGUNobPhqR5UTOY9amLVi"
    "QgLUlQwnaOAB/OhtR9DTp8Tn3My6c+D9vp6kLN4hwA58hrT9A0W20e3lBkgfeIjFS/hIbSDMwM+1U/rXqRFowq2ZWnI8xrO28jOtiwpLgadd9X"
    "tWdu600oIjCiDzXn34kdYL1kttWzCWUtp2EoP3/c+9S/WN1d6i6uN2w9hVUY0V59+VI+pHat2m0DyE5aaeRqMUUxGj3moP4zNWrQ/h3ePqRLrY"
    "3dvStA6W6TUoolnYiASo4kT2q8W9m2yCwxboQkcg5JHv716LBocGm7q2dHD0jHBfxOWZ9pvwwug2lTWoMARkbiP5VYtE+Et2+5571tIJ5En+Va"
    "Z05o63FJU4kJ3DsP5elXawsW2WwlMCKx6vq7xXGBDNkx4PhgjPOnPhVZ2SUl66UtUyQBj9a0HSNBsdPbSlpsY7nk1JtoCRR5rzuo1+fP96RzMm"
    "ec+7OSAkQkRQzQTRHHAkc1jqymrAfdShJmq5qd6pxzw0KMmnmp3YAIBppp1qHXPEWO/erVGkTargfaRahKAtWTUwkQKSt2whIApWarlyQYNAqI"
    "M96AmikzMUkhJFM6y0Jt9L93cK3IIgAYPtH4/lWN670Qw+4u4WyUKglq3QrJMfxT+MTwK9D6kz9oQEqRuj7voZqpa1ZNMqCVoCnDkwO1dzR6yU"
    "Y7bNryXjSZm/SfSllprW5bW504K1j73yHYf387LrOqWun6cQ34SUZK1rHkRiST6nB/Cm/UeqW2m26lOL2kYmJ+nz/rWHfEfq271O4Nql1bVog4"
    "b7rVnzHH5dv06WLFPUzt9jJXPIv1l1pdag4sWzwSlyYESQn1Pac/pVJQslW5Uk+/emni+Ynk0o26nE816PBjjjjSNWOSQ7V5gBOT2pyynaQEkE"
    "8VHodBV7U+tFBTkEZmr1MvhNWSKGyVST5u9Eu9PS6StaUlWI3UslYSr1/nSq3IEwJ7zUnUlTNu2OSLUiqaro5bSNrZ2wST61WL+yKSY4rSrnI8"
    "xBAEROKrur2aFgqQIxXC6j0qGWLlFcnF1ekUHcCjOIUk+1JiOKl7u1UCcVHPNFBxXjc+nlilTOeFadKFenrVg0XVXGVJ2rgD8qrYB+VLW6ygzO"
    "Kzp0FWb/8AD/q9bam2nnf3YgfKtgtrxnULTcjasDEk5z3FeS+l724U+lDMqJ9PzrY+geqFtrbt3VEp4SZ4qzvyShOntZbupNJS4kyk7VSASM/W"
    "s+1nQ/BMlGCJHuK2BlxN3ZKXCSkpg+tUrqiwfLa3Gp3cJHoKlCVcCzYk1aM0cCGSZCYGOKSccZSmRtB5pPXGbhpaiJHciqteXlwlwyatcjEocm"
    "RbRQKECaU2muUBXPOmIkd6MEEZI+lKITmSKUWBsng0AICJjNKJHegCc8UqgA88UAAB/wAUfED60VUAwKEnyjsKAOM7YHBooJBxQLcgbR60CEqW"
    "YFOhWACVGB+lOGGCo+bPtS1rbyqADnvVr6a6Wu9QPiEFm3H3nFDJ+Q71OMHLhFc5pdyD07T37p1DLDanFqMBKRJrROm/h2spQ/qyygKG4MtwVR"
    "6k9qtvTOg2mmW4+zstiDC3CPMr69vlVltWHXUQWSlIzC8eo+ma1xwqPLM0srl2FemNIsdLtk/YLVq3gA79glXzJzSXXHS9p1FpHnUlF40FFpYE"
    "5/0n2qSaYcQjxCtayMJQsRHr8/8AipSxtzsEhQWkkq9ZPp7DNSZCnZ5oCb/RtX2jxGLy2XgE7Tj39fSnPUWg22q6cvXNDZ2OpSV3tmlOEgfecb"
    "A/h/1J/h5HlnbrPxR6PTq9sb+xaH+IMp8wSf8ANA7eu709RWSaVqVzpN6m6t1KZdaMrSMT/uHofUVTLGi2ORlIdQoGCODRE4PvNaH1L06xq2nv"
    "69oLCEeEnxLu0bM7E93Wx/o/1J/h54+7QXGikwRVEouLpmiLUlaEyDJ9a4JMUqE+1CRGKQbRII9q4nbweaUMAUnE0WDBSs05t34IChIpukZoxH"
    "pRY6JthKXkDYYo11pxLeBBNR+mPFDoBq6aW0m7aBPMZmmuRFDfYW0uFCuTJj1q36zpW0FQRUB9m2uQRFIaZHlsk8c0CWtqjMippq0nO2iv2sDi"
    "gdke0mB34oVDEpPFKOo2cCKR39hiaEI7xFjvNHS6sGATXNoBAp0hhPpUyLaG29w/xH0pVnd3JpyhhIImlEsJBkZmgi2mCwkgBUmnYbPgFzxBIM"
    "bTzXMNJBAJAPeacpQ33IirEnRFtEesKnk0pbiT3ntS60t5kj2zQshG+SfzopphwSOntqKoCjVisW9iApSyMVEaaWQJKgQO9Sar1G0ALA+ta4NJ"
    "GSabdCz6gUnJj51BaklW6Zp/4wJPnEfOm99tLcyn8aJtUKEKZBOfdVKiFTxQWyvNBJrrggrjFCkJSPvCfSax2bNqofN3CkCJJAoHLsmBug1GOO"
    "qC43d/WjJUVwJqayMh5avkXJXcOhKVCT/qVApF5BbCCpSTuEiDMdqXbYcIBCZoFWVwo+VBJ+VQbsntS7DQPBPejoeJzup4xod0+sSgifapzTuk"
    "LkkK2hQ9KSbHtK6FrIBAn0pBxh50k7DWjMdN2qUhL7RQR3pK60m1szuQ6lQHah2NRRld5Z3DclaDHyqOXINa647pdywbZ9vwyr+KKp+vdOOWq1"
    "P2yUvNHiM1BliRUh7EUbO0AGufZcbWQpMH3oiVdjSGEf8AuxNRWoTuSJ9akrgzNRl+fMn60mwrk7T1BNyg+9eyPgdq67jomyZbQHF2ZIIP3eZj"
    "554968Z2k+Mn5169/ZtW2joS7UpSTN0oqSowkgNo5/OtGnfLKNTHhGwvKYCPG+0KUgqSUpUBMDkGKPYXjn2x8Wb4bDr6QlIV78QflzVf8Vhd60"
    "lS9m8+UqEA+kk4p7e3TDt8hSEobhYQopT6cn3JzWllEWjMP2prh1z4c6cXSSf8Sfj0/wAtFeR1jdcqJ7CvVP7TbyF/DvTggYF+6ZBkGW0R9cGv"
    "KgP75R96yZu5pxdmxdI8vNHSJNFTwIpZCFbdwSYHeqS2uDhzRpIzM0UkA0aRFFkNpyleSfWmzqzmaWcMj2po+YBHrQTSE2ZU9J9a9KfswWJRq7"
    "96A0tLNuQCsSEKUIk/KTXnDTkb7lA9VCvYP7KunKb0m5vEspcZcUlpSVkDxV5UlEe+M+1adLw2zLq05RSRt/T9mpNrdIuUutofWlKVEBIATk+X"
    "sB6071y0sHmgtS3XHCN0tKwpQiPbAn6TUDqmr2tsw68tbNjaWoIeurp4hhs8+Gkn7xP+kST6QKpmo/GfpFi4Qhi41HUX0+RS7baw0AOyZBKh9B"
    "8qul3uyvHdbaNSsE21yrxHrYOLCdsIQQlA9I4zUw2hjwEeGnajmNsVnfTXxNs9XfC7fSHEJGElT8q+uM1ernUUI01N4tPh7hISVSfaqnbZ2tNj"
    "4GHVGtp061UEqAcIOO4rLrLf1B1GxZqKghxwbo7J5UfoJNIdddSpTcOeISpXcVI/Bhxu8dvtXU3tSykMtk9yrJI9wB/81bsWCobjq48aceC6Xn"
    "Q/SD3NrdsY4ben/wCqaZJ6H6RtzvD2oCP9ZQR+QqXe1AFUbsCiwm6VtDqE7uSowBV+JZMfO5o049PKHLbRFXiemrB4od1s25CRCVWqjA+YpKw1"
    "Lo5Lxd/8RW7hmBvbUn589qjuqenf8SWkeIUBB5Amf+Kpj/Q98HQEuSkc7e/1Nd3TabTZsf8AEzNP8P0PRaTpuhz47yZpJ/h+htVl1R0u2gJTrN"
    "hj/wDNAqRR1f0yG5/xqwx28dP9a883PSOqstkhK17hiOUn6c1Xb/T9YthuWw7tPBAmpQ8MaPO/hzf2L4eD9DqH8Gdv8j1T/wCMum5j/GbH/wDy"
    "Ef1of/GHTnfWbD//ACUf1ryCt+7SSJVI59qT+13U/eVWleCMP/7GaP8A8fYfTKz1+esunIMavZEj0uEH+dAddsblvdb3CHAeChQIP4V5n6M0y/"
    "1W+RhXgpMrJ/Stz0LT029u2gJgJFcHq3R9N074YzcpHmet9F0vS2oxm5SJneHHN7qwE+ppwrqLQtPR/wBVfssgDO6f6VXeo75NpalQPbAFYN1p"
    "rN3daisqWtKeyTOM1LpPQPt7+J0ifQvDP+pO5ukekHfiV0e3/wDzZKsdmXP/ANmo+7+LfSrP3Hbl/wD9DUf/AFEV5bN08f4jQeI+rua9LDwVo4"
    "/ek3+K/Q9hj/8Aj/Qx5lKT/Ffoekb74x6IVtIt27ltClQ644gDYPUQTPyj8Ygt9D+L1vqGuPNO2amNNDa/BWE7nVKEbd2YE5HsSMwCa8921vc3"
    "DgbQCSfU1ovQug+Gytd6kFwxCD2E+30NR1Xh7pulxNtW/r/UjrPC/SdHhbat/Xn6m0aV1S5qDwuE2ykW2QlJAKlnsfx/v1j9f1FALoS75yJUuJ"
    "imOmNm3sytxSWkpTiRISB7CqZ1H1AlsrtvE33agCO5SCMH6jNeSnp4Ry1jXB876lp8cMiWJUiofErVnWlGzQ4UwYACp4gyT3M1kN+VuvqUSSZ5"
    "NXnqUF24dWZLysuKJwn0qk6htSCkE5MzXotLGMIJI52aCSoZBUfKjTnHNI70kY5rvE9qvWSjKpUOGzCpmpK0VBCjgCopteZI707ZeIgTAqyMi6"
    "EkWFJaNsHC9LpV9yOB6zXBR28yKimnjM5J9zTpNxuSDme1TUrNkcl9mOwUqPy9aYXLRJM5g9qP9pAMJz6GaIXd8kgZqb7ckp/EuSMfsg4DA+lQ"
    "17YlP8Me9WlIlUxzRnbRt9B8smubrNDDPH5nPzaa+YmeXNuUqpBIO4JAk8Yq1anp5BJCflUDdMFsynBHevF6vSSwSMPZ0wbO4dtnincpByDFW7"
    "pnWXWlIQFQAcGqLKt5JmeaktLvHGHBCsDtWOLpilE9K9EdQb1ttvuypSZx/FVu1NhN3bJcCJVEkg8j3rz30fq+15sKcKTP3p4reOkdRbvrGCuF"
    "KAAkcetSZZjlapmcdc2BDqloa8NMYrKNZZUhZP8AFXonrTSQthbqIKkJJI9flWG9UWZacVCDE96sTtFE4bZGImiqEmjClEtkmshpCoTImhKdyg"
    "BS6WylNETO7HFMVhiwlDRUFAkdqbAkGDinqlpSiPSo92M8+1AJh1YTNAVygZwO1Eb3Lx69qWatzuiBJ7UA2JoTJ780/tLZTiwhCSSTgAU90bRb"
    "nUHtjKJAypZ4FaP0x0w1bIltAddx5j39varseJyKMmVR4RGdJdLNn97fIUtwCQ2kYHzNabpOntQ23KCVIEbsDaB+XzqK13VLLpayQl5oP3jidz"
    "dvuhKBGFLIznsOff1p1v8AEfW7e43qXbOoJG5tbCSFD0JiY+taN8YcIp8uU+WamFJac8OEnwlbiR3UP6U8YvGPsPhpVtWThackKPc+o/rVF0rr"
    "bStacQzdIGnvEQIX5VK9j2+v41abVJSCElRb2kExgg/896sTUuxFpxLLaIu0OJUva4koASkqmSAQZ+fNO2XXlJS6JUtRhcmT7j2qO0vVPCtfs7"
    "yUKZEJClHIPvUqU7roPMoSpLkEDICj6j3/AFqL4fI+64HDjBcaDyFbFEELHcD2HtWV/Fjo1LYXr2lMqJnddIHGf4h7HvWuMQ2EFIJQoSr0PvNH"
    "uNO3MKagqS4ClMnkHkGkueGDTXKPMGg6nc6bqbdxaOeASuTBgIUe3/pPGcZzUv1D0gjXrJ3XOmbBQW0krv8AT2ElXgju62Mkt+o/h5+6cSPxT6"
    "LVoN0dR09tS9PdUQpP/u1H+A+3oahuhOpLzQtVafs7p1h1CpaeSqCk+hpbVL4ZBucPiXYoi2S1hQiKbLInFbb130hbdU6S/wBU9MWqUXrKS5q2"
    "mspEJxJuGkj+Dnckfd5HlMJxS6bLayCIrNODg6Zpx5FNWhEiTQgCilXmg0ZJzVZMNQmgFD3imhgtHasEGr10c+VlCCZzNURJ8wqy9KXRauk5jN"
    "NEWahfaGbiyDjaAUxmqPqulKYfMojPcVtXRyU3ulBBAOBVc660LYsrSMc8VbtTK9xmaLXExPypN+2IExUylgoMeh4oj7IUmYpOA95U7xiCSB86"
    "jnGwCcZqxahbqjCTj2qHdaOcZqtosTsbMpg4p8190cU0CVJIwqnDe6M1JEHyOhxmK4kDgj50h5h6muG48TTsjtHIWpWCRiuCiMA0ilK1dsUs20"
    "ruDmhMGgqyojmO1EQpQPNLONqAkSQaBthWZFHIIcMulCcn86XN1GO9NFNqCQBTdS4Pei6FRYtNQ/dFXgNLcKRuUEiYHqaRvFKI25M0fpvX77RS"
    "49YveGpxstL8syD2pTSkPXV4FrYBbyspWdoIHMqOBU1b4QnS5Yy0/RNT1K4CbW2dck8pST+FbRcdG6dddFXehWnTbNleW7jTyL5wbrh1aUhLiS"
    "rskhRVtHcd4FWD4V6h014CG0tBh8ASsCB71sF7aaQmw+1WqEq3uKx7QP61YqgqaI7XNppnl6z+D186dynU/gas+kfCZm3QPtbHifIVpV/qzVoS"
    "hLYSRjFR6+olKAAcCRHeqEaGkQTXw00RCJ2bD6E0hcdEaVbjypSSODipu41ZSxuUuR6g1CajrIRMkk+1PlkXRHu6VY2RgpCgO0VF3d5a2/maAR"
    "GKS1fWd24AgT71UNR1Eq3QokTUroEmyZ1XWCtO3duBqrX12Sqdx5pq/elRImo64uCpXNKw7DzxmnHkoecKUk5V6Um9qn2G7i1fNwyOQoRNRjjh"
    "OeBUe+syfaoMki4XDWja1b7w2GHyMxwTVJ1zTjZPqAIUnsaeabdqbc27iBTnUx9ot1buQOaiya7FPdV+tML4gqTtHan90NqiPQ1G3J8wpAgLP/"
    "OHzr1l+zoxZr6JuF3BUpw3RQG5wQUI/v5V5Ns/84D3r1T+z+podBvKU5sV9rIBiYlKPzq/T9yjU9kaBqF1bvpcRdPvqSl5BbRPlSQefkIpVN3Z"
    "lbKmFKWC8SZM5z/KohH2d55d23cJdQgpKwEgZJ7z3oyLi22PeHeI8qyraE7SkzkD15H41qbMMG+5Sf2i1MOdCWxY3Cb1SiFe6Bx7f1rzAvDh+d"
    "elPja6F9E+Cl0LSL0EiPuyk/0rzY/IeV86yZ+5u07tDi3BWQkRJ4pZTjjaVMlRAnInE0xbWU96MXqpL6HG6TQhQimyXJxSgJFAUKKViKZXSvNA"
    "pwpWKZrO5ZoBIlOnUbr1swDBmO1evel+sNC+Gvwktb3Umm7m91Lc5Y6fu2rXHkU8uMpblBSO6oMYk15C0G8TZPC4KUq2D7qhIV7GlNX1u91C4W"
    "9c3Ljzq/vKUqT7D5VbHJsjwVSxb5cl7+JXxN1/rbWFXOpXZLYMM27flZZT2ShPAH5nuTTbpO2evLpElRk9zVQ0e3U68kkEzW8fB/pn7VdNuqbJ"
    "SIJFRTbdssUUnSNg+EPTgSy0XEAAJ3LPoKsXxA11DTS22lBLTSdojirDaW7eh9JEABLzo9Mx6ViPxL1dSUqQlw5J3Ca1aaDyyN0Z7Y0UnqrWFX"
    "V4RunMZrVNF1u36R6GsLGYu3WvtTyQcFbgBH1CdgI9UmsW6VtBrXVlpavbiwXC5cbTBDSAVLz67QasvVWqv6lqj77jgUFLJAT90T6e1e46P0yO"
    "ql8S+FHt/CXS1r5yyZfuosLnXl3uKiXCqf8A3hGPSnWn/ES5bWS8CUdkiP8Ais7CVqSVYj50ACvWvXy6TpZKtp9Kl0nRyVOCNjs/iPaloFxTiV"
    "9wB/yKmtN680u4UlHjNlZ4Ckmf0rBhv9TSjalgE7ojt61gy+HdLJccHPy+G9FNccHpBvXdKuG9wU2tJ7gwB+NN7w6S+ZUooPH6Vh2j379upRQ8"
    "vxFYCM+bHM06Z6h1C3fWXH3Eg4KZkj3EiuY/D0oSflyOX/8AWXCb8qZo2oaFZuO+K2WXVAQTtBMH19aYf+DrJpQc8JLzasr2xKDUVpetDUWilu"
    "4DD8+STBXj0796ndF6hQHhZ6kXEPpJKVtifTB9efy+lRnDV4U0n29Anj1uCLUZPjuvUuXS+m6Vb2yU2Sm0p9BVjcKW2I/Ss6vrt6zcTcO2xWw4"
    "QlLrEoXOeRxHA/pxUvoetofV9lUq9LieUPNSY7ZTivN6nQZMkvObtHkNZ0nNlyfaJS3IJ1cFPN4IEfrWX3/TpeuSt64TtnJnIEcSTWsa7pdxqb"
    "iSLxVrbAELSEg7pGJJ4/v1qJb6U6YZuVO3urMIKkjaHLwJg88yD6V1+n66Omx8S5+Ss7/S+o49Hi+879krMuRoNh4pKr5Cm/RBk+2MzV86V+Gl"
    "tftIccLsK9UkSP5VcdA0To1l5ITeaW64ZJJuELP4zWh2L+lMMhLN1a7QOziazdT8TZUtmFuzH1jxfkS2adtP3ZT9N+GugWgbV9hSpTZ3gkkkq7"
    "T6/Km+o6C1aureTtQkr3QAAEgCAkAY9BV5f1jS0JUDqFpuCSojxkzAEk89gCahNaUHmypIBx5BOJrgYNfqcs7ySb+p5nTdT1efJuyTb+pAtlZY"
    "WGmy6tKSQmYkxxNYT1SNS07X3FaoppN0+pTziUKCimSYkjHY4BNehtPtCnLiRJMx6+5rzn8UFIY6nu1r8X7UXlbwoYI7Ht+g+Q4rdimpZKRT1T"
    "IqtFf1W5LjaoVgn6mqhqZBUdpkVL3z61o5A9R6VA3alKn867UXUTjTybxBsCc0onaknEmgQ2pWe3rRi0uODRDgqugzcAEHvS7SZVxSDKSD/eKd"
    "NhUzFXR5JxH1s2Dic8R6U+uWG2ikNuh0ESSBGaZ2StriVKRuCTkHvU71FqVpf3fj2elWumN7APAt1LUkEcmVEnPzqcW9xrwNEItKYIHJNKWvhB"
    "f7wFQGdvrSasH5j8KAEpMkf81c5V3L5S28iitqnFKQNo754pzbLSCPWYqOQ4fEwBFKtuQoCY9faowmV4sy3WhzqFqlxKsR7VU9WtClwyKtzTsm"
    "FZ7GovWGkmSE/Q1g6ho1ljZm1mBP+JEpDraQslQIA7CkkqKVCpO9ZAMRUapJScGvDajC8cqOemTmi3S23EkKgVu3wYvLfUdSZ0681FFkw7JD68"
    "hJAmORz8686WjhS4OZq6dK6o7bPJSJBntVa5VEb2uz1Drdg0pT7LL7NylslIdQQQoetYn8QNOcQtyG/KpUjHatB6K1lN3bpQqTgBVRvxJtAtkr"
    "AUT2jtTjw6LMiUo2eMm0kEAmPnT1tAxiBTUpO08H0zTlp7cnsCKoJB34j0A7UiDHalFqCszxTdxzcYQAR60CYm8ufYdqSIKgNw+lLFIUZOfrR2"
    "GFOrCUiVE00gsIy13wKsnTmim9PjPyGExggy57fL3pfRenv3jTtwkKB+62RiZ/i9qvuk6Y2lKHHF4XwOx7f1/vnTjxerM2TLfEQ+h6eWkHwUNo"
    "Tg7AnmrDc6jb6Dp72ovNGEeVsEffcIwPwBmlNOsUJl1LSktk57R6Z+dUf4vX86hb6eypfgsNBXm/iUoTu/CP7NWzltRCELZVNd1S51XUHr27dU"
    "486rcpR9f6VDvggT3o6Fzk0m+oHHpWFuzWl6CbbqmzIP0q+9B9dvaXts9QLlzZZ2gEb2iYyCeR/tOKz5Ud6ALIVINOE3F2hSipdz09p11Z31qy"
    "/ZOMP2SuFJmN4H3c5B9j6+lWnSbrwkttOpCmZ2lRxt+fvXmPojrHUen7k/ZnAphwjxmHMocjiR6jMEZr0J0prGma/povbBR8IkJeSfvNEjhXz7"
    "Hg/OtcZqaM0oSgy4MJ8NwOT+5IxAqXYaC7VcoCEGASTJHoQKhdOV4CFIQZbWZlRnYY7CpKyceDqWSlKQtXlcjn3oLFyiG6o0lnUbZbFy0HW3QU"
    "rQDG7/nFec+uemLrpvVynapds55mXB3H9R3r1hdMB1KmXpKgYJT3iqt1V0xaa9pz9ldFKUqVKV90qjCh/Om/iVEdlO0Yh0Frupabct3NvcOMrY"
    "UNjyDBJAmPwE1LfEboO36k0u66u6VtWWnGUFzU9MZEFuPvPtD/AN33UkfdyR5fupdP2f8A4b6rf0HWmCu0uk+CsJ7j+BaSeO+feKsjB1HpXVUO"
    "212+h1Kyq2uUYC88H39R3+taFjWaFepgeR4MnyPNt0wppRBFEbJnNbd8S+hbTW9LuuremGkNuIBe1LTEI2+DnzOsju1OSkZRP+kEjFlsqbUQRE"
    "Vz8mKWN0zpYc0csbQYDGKBWJHejJgCFTSa1Qah2LgQINSWmOlp1KuKiQrM96ctOEEEmhEe5v8A8J9YQQhkq5gc1ofUdi3d2e4JnE15w6C1ddre"
    "oG4jI716V6cu06lpKSDJ2watUvVEHH0MZ1xpFpeLTEZph47SkwV544qy/E3T12761pECs4U+USFHNWuZUoslLotZkg+s1D3HgEnaEzPEU3u31q"
    "TgnFRD9woSAapci1Ik3lNiCSmPpRftDAMgpMVCXj6HVti2C5KQFA581L2On3L6/OFY5SDED39KFb7BLhWyZYX9oVtYaU6e4QmYpVxJYWUOt7FA"
    "wpK0wUn0I7GltLZbt3EeGlDikEEIKiEq9sZNaXp50HqvSxpWvW5TdBI8C/tW0/aLeE7drg/85GJj73JnNbMenU4cPkw5dTLHNWvhMuD7WANuPY"
    "U8YuGQJJQfpSHW/Ser9MXSftAQ/auqULe7YVuZe2nO0+vsc1VjduIVkxWd7sbqSNMduWNxLiX2AoK8nuIpxblggrKkAVRPt6ifvUonUlj+M/jU"
    "fMTJ+UW68cayElET6CoZ98eJsbAWr09KZWq7i9cS23uO44HdVWGy0tm1c/eXVmpxCh5U3CCkH8fMR7U4xc+wm1Dhimh6c46lDri1FK5gJGT8h/"
    "M1bdG0q7v32dPsrZx1JVLdu3KitX+r5+8U8+HPSmodVakmx0xppx0JLjzm8Q03IEq9hIx716g+HHQum9JW+5lhT98oQ5drHmz2SOwrQqhEq2yn"
    "IgvhV8J2NKtW9S6iYD12U7m7QZQ2Mc+p9qgfjD1krpvru6tCAGS4CQDEyhJrfmUlKNw79pryR+0dpzt98S9TfUT4DTqRHvsTM+g/XtVEW8kqL5"
    "RWONlysNXsOprULtVJLiuw5n5U/wBP6bt7VwOXNwpxZVlttIUURyCTj6Csw6Caa05lt8XSkNqKkjw0nxHfbPArcOldC1fWkNuO26bG2jC3RJI9"
    "hVnlrF94o3yzcRQbqPQ2tS0h+0YsUI1FDX2m0LTIQVgAeIyQnBVHmTifxNYFrVy4w4UKMfPtXpLX9GvOn27e4avlOtB4LS5s8zTgGD/6YwfYn0"
    "rC/jbpqBdM9RWLSW7PUiorbQZDFwmPFb5xkhQ9le1VumrXYti6e19zN9Svid0qzUFc3RUfvSRSWpXJClebnmohy4Vu5qhsvHrzxmZps4+d0k4p"
    "u45I5pHeT3ppiHa3SRP5U0eJmTR0qxE0RfpHNAkqE2gorkU+cVdMWyXVpPhrwD60Rhr92VRmi3y3Qz4a1EoGQJwKiTRBaioKckCPWoh/78T2qT"
    "uDKzUbcD94aRI60H75PrNelfgm1v6DdUn7322fwQP7+tea7T/OTXor4MP3KejH0s+HAdWfN7pTx74rRp/vGTV/dLnbsptrZy2SVnercpM4JGf5"
    "US3t3fta3BuWTJUr6/pAimovXRfrUlQOTtnOJipFtxRWmClBOFFPcTx+dbJWc9NUU/4wWimOiHSUny3rcKAwZCzXnK6nxlfM16a+MbTyugHyta"
    "lbLxoR6YXz68CvMt6IuVj/AHH9aw6i2zpaWtokMGuJJORSlswt9wIQmZPpVs0vpchaftZ2HnYBuUPp/WqowcuxonNR7lTAIAJSR9KMFE1pL/Tt"
    "o9p6GGkpQsTK3CNivb2PNU3WdAu7B1QLSk8HarOP51ZLG4lcMym6IVa4HNNplUzilXgpJg4+lIkZAxVTLxwVBDIA5PNdaoLropAmTUvotvuWn3"
    "pIHwW/orS1XN02kJmTXrv4KdNpZDEiCIUox+VYJ8ItJS9eslSJE16/6MtGtM0BVwpKUrIgSKtqlSFjVuyP+Il+0hstJOEpiPT3rzP19qLa7xxa"
    "khxBJ8skVs/xHv0ht0rdBEGCO9ebOsbwquVkqjJ4Nd3Q4FGO4tycIsvQFsGNC1PWHVBCXVJs0KUjylMpW6d38JA8Me4WRVU6j6ttrdSmrBIcV/"
    "7xXAPeB3qM1LqO8vdIsdCaU1bWdqlWAY8VZUVFaz3OYHoAB71T3Qt50gmc11ZdeyaXD5On4fq/0PTYfE+TQaJaXScP1frfy/Xv9CUf12/unJcu"
    "HFD03QPwpe3u3omVT86a6fpzjhACSas2m9O3D0Q2TXn56vV5Jb3J2eV1PUtRlnunNt/UbWd47BJKp7ZxTpF2vnesfWpew6XuV3SGg2qSY45PpU"
    "qroq9Bj7OuTkYprUatfzGN6nUd1JlYRqNyggFaiOxmpzSbkvzPIE0d3pe6SShTCh6Y4pLTLZy1eWhQiE/zr0/Qs88ueCl7nqPBvVs2bqePDOXq"
    "TFhcFm5QsH7qgeJ71fPGU4LXU7Yr2/cXsEEE8H8+f+azhs+er70/dJe0C4YDZhFuoiYMqA5Fe06jjpKSXy/M+4dQjxGaXy/Bl+0G5ddshb3TYW"
    "XIKEFRBnH4c1ZdA09DaQrapKircqZ9f6Vn3Rrz1x9n8Z9QI2BBIPA5/Ic961Mvi00x2/XkNNKcKAQJASTXheqJ4ZuC9T571lSwTeOPqeUfi1rq"
    "l9Z6stl5SmjdOBCgqdwCiBHtAqj/AOOXWf3pn51K9YIXcai86cqUuagPsS4BCT+FcHPky72onzfV6nLPNJqXqSmndR39s6HG7hSSODV40T4saj"
    "bpCLnzpiJnNZn9iXiEmirs3AYBNZ3HJLujFKWSXdl26o+IWo6jcK8F9SGjG5PyIMfiBUh8O/iK5ourI1DUBcXDLagUWbT+zxnAkpTJAkJEn1mS"
    "DMmczdYcSfMMmkdjqE7xKfSrMc8mPijRp9TmwP4We4Php8QrLq3T3G1LZb1JrYlwNoltS1zAQNxUoJAG44AyZjI88fEa7bR1NfsIfXcJFwpRfW"
    "RuekyFmAPvcx2n2qG+DnV73S3UlvrCz+6tGXilsGN6i2oJBMHlUdo9eMQ+q6w9rGqXV/dOKcfuHVOOLJJlRMnnJ+dbtJW9SXZmzPqFkxp+4vdP"
    "70GMetR607lz29BR9xUnA3HgVJaRpD14sT5ET5lEYFehit1IphFzdIaWNsp1YSlJJnFWpvpk3dip/wAUs3MjYhxAS2vnAPrxUppul21khIYhay"
    "PMpQ+7jt7VKJV+7SAlak8LUpOFVqjjjFcnWw9PSjczNLuyetrhbTzSm3EmFJI4NOnbJ+1aacuWloS4nckEfeHrV+vbZi9tg1eN+OgAhtQw8j5H"
    "ukehqoa9p19bgPKdN1bRtbeEkAdgR2+Rqlxadox5tNLHyuxHNOJSmAM8T2FLhSNvmJPp7VHFcDIz2pRt0zuImmpFEcu0fSmJ9KRWpKvu4PpTZ1"
    "+CYP0pNN04hQWkgEcGiU7JSzOXYO4oo9QaIh05hRpu6+VKJVndzSaFKJgSajGRVGVEo2/+7UdxxR7dt+/ZcLDRc24ML8x+nemSLO4W2lUQlS9s"
    "z93+lWPTLb7IgbF7F7foR6fXn8KvgnPv2NWKMsnEuxStTYgxBSe881DOteYpx860bXbZu9aLjrY8Uid3Cvr61RdQ095l8oUCqTiK831jRU90UY"
    "c+Hy50RoCQAd2QeKl9FuPDcSSTUXcNbFlI7e0Ue0c2rE8V5enFlD5Nl6A1bwnkb1EpmD6VpmttovdIC0AFUGTFYP0jeKbdQTlPpW39N3Kb7Tdq"
    "DtBTlM4qT9yWN2qPEqR6j/ik+CSCRFOUKgDA96RfMg+9UEkCVeTJzRQ2ogk49KBopgCTPyp5ahpQIeWQSYSAOanCO4jOW0JbMF1W1AJgSfWrVo"
    "dpbW3hlQ8QhW5QjKs8cTTzR9IcZsUp8IFboQ5IIOCJTMcGD8+1TQ0MslsJSCVAb3InbjsPrWrFjrkyZcm7gdaUpLziyNn3ZIWnJg5A7e+fSe1W"
    "a2uUXKnXX0JDTTX3Wsp3EBI2j155J9exNV+1tbZm3d8RMwFK3kxB9Yqe0R6wXZpedQ4SglDaVqncnbkx2weR3A5MVfVlUXRY2bXY004AtTbiCo"
    "gDATkZ71l3xe09sXLF4wvduSW1g8nbwflED6GtO0y8cQ4EILazI+/MT6SO1Uf4pWlwthm8UlJG5SFhIwmcj+f4VVkjcWXQlUkZDuIMUUmac3tu"
    "pte5IMGmxB+VYWbLCq4gCiGRk0rGKTXzSGgoWU8Yqy9E9Vah0/qSLmyd2n7rjavuOp7pUO4NVdw9qK2ohWKak0+BbbR7Q6J13TuodDTqul7tgI"
    "bdtyoFVuuPun/acwe8eoNWO3KvCQzuJ2nc1Hqe2a8ifDHq676a11m8Zhxv7rzKidrqDykx+XoYNestLu7DVLK2vtPW49a3LfisqUIWBJGY4Igg"
    "/KtUZblZU406JuyR47afEPhFcjcTGR2/5pO4tgWFEEeKJgkyVfKO8Uqoi3Qm63qI2+bPcHkeppubpq4c8VUtImFlOSj3JpkzMPjHoi37FjWW0h"
    "LlqsBflxsJwfeFfrUxpFvZ9QdPW3iLUtu4bhaVpghX+oHsQf75qz3zVlfoft7t0OIWCgb0+SfWs06Y1QaFc6horyvGGnXbyVQZPhpO1SscgTOP"
    "WtGKT7Iw6mC4bQ9bs9S6c1HepTjd0yr/AKd8fduBnB7THIPOazj4k9I2V8w9r/TVmGAhJXfWKDuDQ7ut9/DnlOdnrBxvNvdWWt2i7QoD9utA55"
    "AjCh3SRVL13R7zS7lC7R+HgT4FwnHiD/SRxujkcEVo+HMts+5glv07U4co8wvgoVFNFrJNaH8RdBYUXtT022TauNn/AKyySCA0f9aAc7D3H8JP"
    "ocZwrKorlZsMscqZ2MGohmjcQyZpZKjFPtJ0a6v2y40lKWwoJK1qCQCeOamdZ6G6g0xxTb9kFLQgLWGXEuFIInO0mMZiiOGclaQ55scH8UkiF0"
    "u7UxdIWDwa9GfBvXkXFsGVuCYwK8yrSptcERFX74Xa45Y6ggeIQJHeorjhllJ8o3/4j6Ui401biElSgJxXnfW0m2vXELBGa9RWzzeraFuwolFe"
    "e/ippi7O/cO2MntTvgHHkpFzckggGPrTFLLlws7QQmcqpezYVcOb1AlIVtA9TU3bNJUkeCNpSIKo5/pTjHcRlLb2Gun6WhspMFRGVQc/U/w/rU"
    "7YaW5dOJt2kKeKyAlCEmQfarN0B0Hq3Uj6dsWlkkje84CE++0fxKr0j8OuidC6XQTYtovLv+N55MlQ9vStUYJIzuTk+DOPh38DLi+bZu+o1qsb"
    "YjeLZsQ6pPeT2pbrf4Ral06v/EunC7d6eBuQoKlxoehIz9RXo2xtGyjxkKVuP3isHn69qc3Dtjp1kbi9u2be2/iU4QEqJ7Ad59BUPO2vgs8jdH"
    "k8ldPqTdKXpGo2to6zcKActLqUsuHhSlkZbWRwtPfms1+JHw3Vp6XdQ0FF47aoUrxrW5QBc24GdxA++2RkLGOZ9T6+60+GGl9QWv8AiuhIVaXa"
    "yVwsbQ4PkePWsovbLUNMvU2WuJu2Hm1f9Pdt/wCdbxjag/6YMFBwRxEVq3wzqmYXjnp3a/6PIVwlbKvMCIpJD0LBrcvjF0FaOPm80tlSLp5Jea"
    "XtCGb9HJLaf/LcSeW+/aMA4Y8yW3FIUII9aw5sLxv5G/TZ1mXs13Qt9veZ/wAtcAiKUttTuPFEKEk8xTKN6Ck4ii2wh0D3rPyakkeyf2MUhbmo"
    "pKNji7Nwqc7q87cD6Z/GvStmmHCEgqCUpUmf4sf1mvL/AOxncbdddaJO1y2WkjsfMiJr1Y1thZUODIUfTmrpOkVRQsgYkpgTP5Vjvx76etdUum"
    "trbTS/D3rdEIBPqtRxx3PFa+hxKndqQCMzmvLH7ZXVl/Y9Q22jNulu1RbocKUmN6jJlXrHaliltlY8kN8aNe+GHwq0zRGbfU9W2X18ptKkoJCm"
    "mjyIjCvnWluNwJHbiK89/sofFN7XrZrpLVH0rU00RZLP3sZ2Ek5EcfKvREjZJOKjOUm7ZKEVFUhhq9q3qOkv2byijxEwFDlJ7GsE6gbsEnUOld"
    "fKLazvFeH9oWDFvdCfCfjsCDCvafUV6CuVBKSUq2msY+POlLetk6vbJ3q2+FciMKT2P0/pVuHnhlOdV8S9Dx/1O29Y6lc2dwgodZcU2tJ7KBgi"
    "q+u4IJ5rQuvtPGoacdYD6De24SzdtbIKkAbUOiMHACVd5g5JMZm/gmlmx+XLjsR02bzY891w/r++V8hfx1cUZtZPAmmEqp9o98qwv7e7S0y8ph"
    "xLgQ+2FtrIMwpJwQe4PNU2X8DtHqYzRwNyhBo+taorVtWuNRXbWlqq4WVlm1ZDTKJ7JQMJHtRbJO90HkGmRokkICGgOMVGasoJaMnNSziYRz2q"
    "taw9ucI4pE6I9Zk0wuBKifanS1ZOaZuElRE4oGg1ph5Nbl8K1OI6ZX/mQp4pG3j7orDrT/OTW8/CVaB0k4F7SA+SO0HaK0ab75l1f3CaZt7pTy"
    "4TmJgHnNWfTLV566KFhRTJKQnsN1R2lqty4VKUJIwDwc1bunhZ3K230KUhQyUg/eE5/Wtc5NHPxxTdCXUOhdP6h0pesdV629otnvQsXKLcu7XI"
    "VtTtTmDmYrx1rDKf8RcbbO4byAfXNevfjUytHwuvnNwKUusklXP3jx+deXdI043eoKuHUS2F8epPaseVW0dLC1GLH/SeiKbQ2+4ghxeUf7R/q/"
    "pWw9AfDfXupG9un6aTblfmunAQI9JOCKsHwB+GL/Ul+3qmoMkaW0uXCoR4ih/CPUCr5178fNE6av2dC6TtrZ5q3JbcdWghAgxCAI/E8/nRu2cI"
    "FDfyyMvP2erxrSlvM6o27dxJtwiEq+R9aoPWtkxYdPI6c1HovT7e4YcTuvR4odXEzkqgT3ivV/Q/Utj1b05ba3YJWhp3yqQvlKxEj5elG6q6X0"
    "jqSzUxqdqlSohDoHmT/X60o5efiCWHj4T5y9T9FPAqurBYdR/Eg4U3/wCoen+7iqJd2j1u6pt1BQodiK9m/Ev4S6loDqryxSq4sgfKpPI+fp8j"
    "WN9T6Hp+otFu7YRbPpTtSsIgEzJKo4OTmrHhhNXFlcc84PbJGJMIKnAKtXT9tucTjk021PQ3dKvyw6Z9PWO1WbpCzLjyIE+1ZtrTo1OakrRsnw"
    "htXm3EKQkQBya3rxNauNFfLAQWLZve6SsJgRPc54rOfhnpng2bZ25Imp/qW5KGVpMiBV8I3Lgni7GedeazcOqcYVG0d6xvqBSnHVeYHPIrQOrb"
    "pa3V58xqkN2v22+DIUlG5UFSjAFepw4qxUTnyyqv2yt3mSc8GnelaWp1YO3k+lXTrfpe20DVW7K01S21NCmkuFxkyEk/w046Y0xpy5bS4Ibkbo"
    "qiGijL4n2IqDk6Q86P6WLxQfDkE8kYNa5oXSNswwkrQlajwYpPorSkISgbMTg1on2YNNBO2PLGD+dVZYJul2L46WMWVSw6dZbv21BpG/eDMVor"
    "vRbAWooEJPonNQVqdlwlQ24IIJrU2SHGG17gdyQZHfFc7VylhqhZIKJkXU/R6GGHClAgznb+dYn1VpiLF1agADuCT+f9K9YdTsFy1Xt+8UnFea"
    "fimPCvfBKYJVMjvH/evSeGMnm54nqfB+nh9vhKC5/6KCgS5V70Bh1HT77ggl1AbAMk+YhIgGPX5VS7JlTtwlCBKlGAPWtUsbDcmy05AyiHnk5A"
    "EcAx/fl7V7fquZQjFfj+R9Z6nnWOMYv6/kS2hto0rTGvtBaCyAAVQnaBHJ/OpPqzqFS/h5f3KISpxgI3AYhSgkgfQmqu7cNajrfjIR4NpZJ2II"
    "iVqPMnjj9KYfFfVWB0zbWbaVBS3twPaEgg/wD1CvI6vT7mpSXxd/p8jxHVcC8t5Jr4u7+Xy/sZLdspubkmMkxNPWdEhAUpInkCKRsErdfCG0lR"
    "JmAJqyW8AAkEwB9KxLEr7HzGOJZJtkIvREbxsTuChMAcU2f0ptPbI5xmrRcXKEedASkxjb2qGunidypkg1oWJexdLTRiiDdsUx9wH2ionU7FKU"
    "FXh7nI+ifnVkcc8pkQY59Kh751KpbggHmPSlk00ZR7GeeNIqwQtBKQrAp9pzLi1BKEkk8CKMq3QVxOJyauXQ2kKfV9qAhtHkbHcnnd+dY9Lpds"
    "+ew8GF5ZqKDaH0+AEuXKT92Qjv8AWrbp+lvPKQwyzucUqENtp5n2q+9G/Du91FlN7en/AA7T4nx3hleP4E8n58elWvVLzRejdLcGg2qWninab1"
    "8b3T2xiEj5VvesTn5WBbpf0/Fno9HpN01iwq5fv1KzpHw2vWrUXWrpS2oDeLULHilH+ojmB371Pt2diLQ2XgslgD7m2BPE/wDNZHd9Y6qrWE6i"
    "m9eTcIXvS5u80+57/WtF6V6qtupmfAUWrTVwJKBhFz7o9F/7e/I9Bp1fT9XhgsmR2vl6f9fM9F1Lw5q9LiWWT3L1r0/6+ZDdQdKuMk3GnnxEcl"
    "AGR7f81VLphYU4naAVJ2qQRKVj0V6irdddcBOqotLFkoSlWx111PmOY47VYdc6as9QQVsJDNxmYEA/0NZVnlGlM8zkTjxIwPXOn071u2SChQG5"
    "TEzj1Qe49uarZlswRPzrXtY0i4tLgtXLJQf4Vdx7j0NVLX9HN4qENpF7mFAhIfHoR2X+tWqW7scvPp/5olIVOSBIPFFiQAOTwKUebW26W4KTME"
    "EcVNdKdPXus6kzZWbJccdOCcAACSSTgACST2ANRc6MuPHLJLbEjrLRru7Q482w6420kKcUlBIQCYk+gkgT70s3Zu2ag6pMEcSK2aw6usujbUaP"
    "0yltxtA/6q7UkH7Y5wSQR/lgSEj0zySabXDPR3V7ocb8LpvVFHKFGbJ4/Plr808VetNqYR8yeP4fzf4rv/f50er/APqerxYllnB1+bX1Xf8AfN"
    "GZaZZqQPHdnesyBOEj3H9/nWpfDnpG0v7Nd9rNu44y6NrCSSnvlWOc49OahL7pTUtN1puz1W3XbJOQ4RKFI/1JUMEfL5Vb9P6/Ro1+rSLyz+1a"
    "WxsaSgHa6wUpSlRQfmCdpwT3FXZYZM2KtMr/AB/sa8XSMmfG46ZXSv6/Qj+qvhqtt1xejE3DQTPhrA3gfLv8xWW6xpzun3gUn9282ZBIylVbdp"
    "11q1rZO3HT1w11NpCCHFogi5tgTkFudye+RuTgn1qE6quNE6mYbuLdTYuIhxlY2Og5+iuO2fWscN+T+HP/AL/Fehzc3TpTvHNU1+H5r0POms25"
    "Ly3CPOoyT6molaS25nArSertFShfi2zQDYEbe/1qh6iwpJ3RxXmep6N45XR5vUaWeCW2SJPp+4KFpjnHFbL8PdTSVBDsyQIj9awnS3NrggxWn9"
    "D3iUqbwSrdgzxXJrgxr4Wecpg80RRmhUPMcV2AJ9qoLuwlndNKsO7HEqOYNIq5mihVJOhvk0jojWrS4QjTX9rajOxxa1R6wBkDuZx64MzedNW0"
    "m7ZtrlKfEU4GylZ2/ejMjPGfftmKwS2uC2rnFXrovVvtV2GF3Fyu7d3HeJVCUpwnnjK/YTnuRsxZfRmPLirlF41O28Atgo86EnclSFQoeuYI9v"
    "1olndFDISAFJWoEQI2nv7/ANM/Vxpd20bZ1jUVLddWqUOOKVv7DBOOB3pvqtulCFKQQpsKUkTGRgdvatJkfct3TiS/ZhLi3trqipDbihnyhQPs"
    "ADn/AIo+rMt3lm4y8kPBKih5KeI9RPvTTS3yixZ8NslCGyQMKPP0nIOYzz3xK6fbF++3tvJCXSpX3SRzwcTzIoS9ybMd6j0FzT7tTa0nwVjc2u"
    "OR/fNVW+syy4fT2r0XrGgo1S1WxcNJbWVQNp8rWMKHt6j+lZD1Lpbtjdu2V03DjaiJ7H/ismXFXKNGLLfDKKrGKRUZNO71osuqSeKYLWZrKa+4"
    "CwJwaDE0Qqpe2bLqwB9aAsWsgoOpgV6o/Z4F+noq5+1E+Au4SbILGJAV4ke33PqPnXn7Q9FCS2t9EKVBSFEJEHuZ4FbV0D190707or+l6prBeT"
    "a/+y/ZmStKiTKkpJiBk8960Y47eWVOVvg2P92UkEB7dxJgAetR145aNqUA6SlRA2AySfpyKyPX/jlpzXiJ0vSFrJBKF3L/AN1XrtTg/Ks9174z"
    "9U3anPs98iySsQUWrYbH48j8am5xXqFN9jeuu+stM6U0hx+52m7eRNtaclZ/1LH8Ke+eePevNzfVl3/ijl2q5WXXVlTi5ysmZJ/GqjrOv3upXC"
    "n7q4decVypxZUT8yajkXSwuZquWXngPLtcm2fDv4g/4PfoFwg3FsVTEwpPYEHv8jit10290jqTQv3rqLy0dIQHCAgtrPCVf6T6GvFVpeKDghRr"
    "Tfhh1DfMamLZjxHTdtqt/BCoDhUISD2ACtpn2q/DmcmkzPmxKMW0XX4o6Dc6a4blx/Z4KCpN6+sJ8RMf5ZHdY9O4rGBp6LzUlvt25S1MlAwPcx"
    "2HtWqdV3Lmo6QFate/bbq3UWkNJVLdtkkgZlSuRuMjnkxVP06zdduEpYtXHVOL/dtJBUpRJ4xkmrtQ7pMo0uNQTaRLdPWPhWinklhMSEKUPMfQ"
    "JT2H+4+tWexWzbvFKCHLct7VbzDm4jzFKogScf1FPPhibLSPimzoHWembWmloQu2dVvSlwpH3gO+RAmAYkYr1fqfRXS2s6cllemMoZUgFtbSNp"
    "g8GP61Hz1jqi77N5qdnibrHokaot680tCVlKd64TDiEgSSsd+PvD8uKztDFzo2opKogK++kyD8jXsLq74Zal05vuNPC72wCpASYUkdoPIPscGs"
    "s6u0LTNRt3Qm1asnkbi5DW3eqBtStP8ABxyOZmpzjDPyu5Xj36fh9h58L+trJNim3unYnGahfi9c2F+VOW7iFSKynWbW+0e8UhtK2iD93dj6Hv"
    "URe9QXbyPDdUqRjNYZJxdM3xakrRYtDsnrgt+CypZCyiAJ3EgQK9E/Cj4TW7BY1LqJkXDoG5FmMJBiRvPf3FYL8FeqGtH6rsbm5Sl1pDwXsWkK"
    "zxgHEkEgTwSK9r6Fq+luPIebbfFstSHGimDubOQPSJKf7FacSSjaM8+Z0yQsdDQpCGR4Nu2hAhPhhKRPp/L5VM2lgzatpSGN61TKQJXHAM/w/O"
    "mw1NoIDO1Bdd3LSqcISCSVH6T+Fea/2i/jRsL/AE10xeLFmMXd0DC7pQ7TzsHp3qM5P1LYxS4Rp/xT+OGgdJJdtbO4Y1jUUFSC2g/9Oyf9x/8A"
    "MPsMc15qv/i5r3VHVjFzqV+6+hLySlsqhCRumEpGEj5Vj2r6vcXjylOOKJPvRumXT/izRn+IVm8y3wX+XS5Pqj0jcoveltLukK3By1Qr724iRw"
    "T3ovVPTWmdRWpavmR4oTCHQIUPb5VWP2fXA78L9MVJJlyZH+41oNKTcZcAkpRpnmP4p9OalodmrSdYZTd6IonYQkBaMYWhXIUnt65B5rzH1/oa"
    "bTU1rKt+1QKnkpgPNn7roHuOR6+9fSTqPSLLWtMcsb9sLaWMYkpPqK8TftEdJv8ASeo+A62pTKSsMrOQtpWYHsJJ+ZrWsqyY2n3MrwvHkTXYwr"
    "W2rBi+KdPuV3DG0QtaNpmMiPnTBEB0HnNA+drikzicUDapIHpWM20esv2NQVdQuKkjbbqV/wDMivWVvuh1LnATAg5wMz+NeSv2LSV9RvAJBItF"
    "wfQymvWjS1oJUpIMgwAOTP8A2q2XZFUV3FmW0wlxB/hIA7Sea8g/tg6Tqmv/ABSRpuj6fc392q1aS2xbNFxxUJkwkZPevYbSt7QOwogYE144/b"
    "E1K+0z4nrvNOu37O5ZZZLbzDhQtJ2DIIyDVafck+KMc+Gmsap0d1s0Voes76yudq2nUlC21pMFKhyDIII+dfRnSNTZ1bRrXVLUhTN2wl5BA4kS"
    "fzr5cae/c3OseO444684vcpalEqUScknua9+fAH7dafCWzVdlxJdeWplKk5KSAJHqCalFWhy4ZoerX6UsqWklMQDVb1Rxm/s3GFoUW3QUqTGFT"
    "gz6VWPiZ8QdE6VYWnUrwLudkt2bJG8nsVf6RnvmvO3V/xn1XXrlbDK02dmTAYaUYI/3HlR/L2qxVErb3cBfiUq10DWryxZfYvLZxlxkraVKVhQ"
    "JRkd0mD8xWN3EFw1adYu3L6XVK3k+tVi4QUrNQnkcyMMahyhu5gQK5sGeKHwzPvUvoukOXbw3AhPJJ4FQSbJNpdxGxs37g/u0TVm0rQrwNeLsT"
    "tiSfSrN0zpHhJQ2htCiM8x+HoKvVu2UW6BLq4/0kRWiOFVyZnqHfBjWrMP2raipP1ql3y97yia3rqq2sry3LV2gFw/+YjC0/1rJeoumLq1Sq4a"
    "Sl1mTK0ZjjkcjnvVc8bXYuhlUu5U18H1IpDaIJGacPIU2raoUVxvYhDkpKVzEHOPWqkWidsIeFbB8OFRoSgv7vifyrIbf/PBHFbH8MW0L0UhTa"
    "lfveQPYVp033zLrP8AjLr07YhRdBcdWUplG5UQExI+tX/SbBarguSEpMABODMD+tVDpu5UhLzRaSfFb3J3Dmcx9a0fRdjimHCClG6YPJxk1pyc"
    "Mx4opvkZfEzQbvVvh7qFnZ27jzyg2oIBAEJVKjJ+lYn8M+jHtf6ttNDt7day46NzicBtE+ZZ9gK9UXrAuNOeZDSjLSxsQCSTGBA5/wCa8x9d9f"
    "2vR/TFx0t0w+n/ABHUUf8A31qDZyUmYtWz2QP4lD7xJHAzTkpKzZFNui2/G34yaXoXTy+gOgHC1p7CVM3V4kiX/UII/hPc9/lz5ZutWffvfFU4"
    "SZnmm2p3zly6pSlEyaZA5rJKVm6EEke1/wBiXq8XAvumrh0kvNh+3BP8SfvD/wDT/wDTXqNPmFfPP9li8dZ+JWhhDik7r5lBjuCtIP5Gvobwqk"
    "yFUwFoStCkKQlaVCFJUJBBrKviX8INN13xL/SSm0uwJS1wgnnHpPocfKtXGMUx1x4NWK/LuKhEA/nThJp8CnFNcnz0+KeiX+l9SqtdRty0+2Al"
    "QKYmO8VK/DTS/tF80kpxuE/jVy/aXH2nrK2WrJFq2njsARSXwlsv+qQvsParH3bK4rhI3nQNGVYWTZdZdZAaC07kxIPBHrVY6tkpUFcE5rRLe/"
    "u77SUfbXPFS2jyeUY7emfrWddbqKWnJ8qv0rVo1cuTbjiY31ZAccLYKkJwTHeqU4v96T3nirV1Q+sKcRuOwmYHeqkskqmvWQj8CRFrke2BU4rJ"
    "JrQOkLYBxJUJSqJFUjSGhKZEzmtJ6YbI8JSREelSl8MeTTpoq7NW6TYaCArdtS3lIqcvLpkqTCioTkentVZ0p8ItypRiQPrRri7CcpJzia5slc"
    "rLn3Jd2+Y+2Ej5YrUOnblFzots4hQMICT7EdqwZy7KXwZ5P0Fa18MbsP6E40CJbcn3yP8Aiud1LH/Dv2M+ePBMdRrSLNZ3QdpgzFeZfiwQdSRA"
    "PKhJ78V6P6oKPsS/FwCDt+dea/iLucuWtxnzr/8A9a7nhGNZk/32PYeCo1rIv6/2IzoKzNxq4MkBKfNAnFX5rxLbSru/BWbi+WWbYgcAbgmPQR"
    "n86g+jrZNnphcCCl26cDSRI3DsYkdhJ9Kn+pLu3YSUshKGLFjagTKd5kfiAD/+qvRa/K82o2pcfp/3R7XX5nm1G1Lj9P1dfkVLqDUmNN22LKSd"
    "mcq+9mSZ9z/OqV1drD954SVk7EzCSZM/hR7l9VxclTzmTyYqu9SvsDVXEWzji2UmElwAGPcAmD9a09Sww0+kp936mTxUoaTpUr+9Klf9f8D7Rr"
    "162dK2XCgqTtJHoealhdnw4KjMfKq5YuSBHbNO3HgEHPPIrzmNcWfHME2lY+uLkQVZngUyeuoCoETzTO4uD65imLr6s5MGrbLZTbHFzdKIO0yS"
    "aYuOTgTxmiLUVEwaKP8AbPpQ5UQbHOn2yXrhO5srQDJSDzXqj4faJonTfT1lf3jNveahcMofQhSZatkKSFJEfxLgyTwDxxJ849FtMjXrNq92fZ"
    "luJU8FEjcgZKZTkTxPae1aN1L1fdXSlNtLKW1AgdiBwB+FLF07LrXUeI+p63w10HJ1FOa4jdGyXfURu1Fxb+8kSJ/l6Vn/AMRje3TYDSCUFJUo"
    "Htj078/2aqfSF+65qJcfdUWkplRJ8o+f4GpTr34kaba6ebbTmUvvpTtW8r7gMdh3+fHzq2emh0nMpd0j0+fFh6BmjOVUih6g0u1US+C3/wCrFN"
    "mb1xlSVtrUMgpIwfY1UL7W7vVNQLrzqlknueKtOoANqQ1B3NIS2r3KQAf0rt9N6x/qM5Riqikdbo3iN9YzTjGNQivxb/dl70bVLbqS4t27sIb1"
    "lCgG3+BeeiHP/wAz0V/Fwc5rXrS6DjfnKfFR/mA4IV6GvMFq+pp0fjWx9DdROapZoLpJvWgG3Vk/5qY8qj6nBB+QPJNc/qnTox/iQ7e3t/0cfx"
    "D0aEYvPiVL1XsX7UtOttRs/DuQFhXePMn5VlvWugr0xzw3CHbdeQ4O3v7VpibhCUJSXtxIMxMVH6xa292wtm5HkIwSJg+tcLFcXR4Fxe7aefX9"
    "Nu9R17w0pXcPvLCE7EyXCcDjkn86t1zfNdPaO5oWnOJXcOp2X90gzuE/5KD/AKARkj7xH+kCZfXnbbpND9vbbFay+gocdjNo2RlKf/zFA5P8Ix"
    "yTFAO512EyZOAO9en6T0/zX5+Vcen6/p+fsfQPCnhuONfas6t+l/3/AE/P2C3D5CgVcH34pRp4jKVSPY1FdSLVauIbVAV4YVz6iRUXY6o62olS"
    "oT6GtWXrMMWoeKSuJv1ni/DotdLT5VcFxfqvc1LpvrjUtItTYOBu+0xRlyyuRubOclPdB5yO+c1WNVvzdX71wE7C64pe2ZiTMTTC0vWLtI2EpX"
    "/pPf60LoIMV0tLj00m82Gue9fvueg0L0WoT1Wlp7u7X+fn/UkdN1e6sbhD9rcusPoMocaWUqSfYjIq033Umm9Qaa//AI7bpY1ZCFLZ1S2bCVOL"
    "EkJeQICgeN4hQxM5qgAndtByDQ373hae6rdHlj8ahrdHhzQc5rlevr+/l2Kup6PT58EsmVfdTd+qrnv/AI7BH+plrUWrpHipjbvGFf8ANQWspY"
    "dtw6woqCjkxFRy1KcdO2SSfrUjboC9NM5KVHyzmvnOuk8txZ8L12aWWT3OyEtoQ7n8Ku3SdwpKkEKiqS4kpfnAE1Zum3Nq057815ZqnRyJdzJH"
    "EkYFILwM05cTuyommzk/WsxchJRFJbs5o54g0moYk0AGJgYqQ0TUn9PdK7Rzw31JKN8CUpUIMehgnIqLCsUE5xTToTVm59GdRI1dnabcKTbsgX"
    "bp27VLkhICfQgSTgA/SrMwm0eZDaUMpWg7VbxKeTI9Tk9/SvOdhduskIZUUbgUqIMYIg/iK2bpDUbW8sbVhpcuNNJSUqI8QpT5QogEwMcHIx2g"
    "nbiy7uGY8uLa7Lqbb7HvcYYUG0ALda+7I2yc9xM4FPtLUH1tLaX4ZSSuEmXEGTI+RxE+tMLUXrTbbLHiJIkoiBPE+YD1FTukBwBh91DRe2ZK8q"
    "KMweQZzE8R9Kvk6KUiTuAbi4bDWxDwSC5AkODmB78fjVW676eb1dgrbUkXiEfuhHKR/Ar0qdWlxdyp9RkEbSlDcZGAfngfhTmzefeTD1rKpO7H"
    "3oGBHbvn2FQa4HfNo806zYPIccYdQUuoMEKEH5fOqvdtqQog16X+JPRidVYXqlgyo3gG5aQI8VIHI9/1rCdYsNwXKYcTzjn3rHOFGyEyqFR7U6"
    "0+6bZXuWmcYzxTe6aU2sgikCqqS4mXdTcIgqx2kyabu3rqh94mo3f70JcgYp2FC7r6jkqpqtwmgUqTmklE8UiSQZSs4ooVmijmnuksJeuRvSVA"
    "SSKdDfCHWk2TtwsKMob/ANVX3RrRVm14aEEKVhSByRjkjt7Uy0m027NoG7uRiPYf1rYfhX8OdS6hLd5dtuWultnzOFMFz2QO/wA604o12MuRuR"
    "CdHdHa11bqKbTT2FOkQFuKEIbHqo16V+Ffw60rpRbCmEB/UpSX7paBKcg7UjsPerH0lpFpoOmf4XYWCLa3++kJypX+5Z5IqecfZ0zSru9UtChb"
    "sLdKgmMJTNWSkOGNI8DfF7W3rf4vavfh394dRdVvSf8AeYj8q9l/s/dZN9VdD25WoKuLcBKz3IP1zB5+Yr57/EO8VcdQPuqUVKLhJM85rbv2PO"
    "uxo/VLFhduqFvdfulZMZwJHfMGKovdaLdu2pHuNUEEEAyII9azX4k/C/Ttdt3LrSv+i1CCRtMJV7e3y4+VaUglIzntNFfRvSdsT78VCEnF2ico"
    "KSpngb4ndK6rpF29p+p2qmliQHNuF9wf+R61iOqIUl8hYhQ7+tfTP4gdP6Xr+mrttVtA4B5UKKfM2e20+lfPr4v6B/gfVV/ZpQUpaeUEg9kzI/"
    "KKuy/FHcVQhslRTbG5VbvJWkwQe1er/wBmn4ijUmGel9XvEBaJGnqcAASTJUgq7bjx6K+deRpIM1M9M6w9pl80+0spKFAioYsm18k8uLcrR9GH"
    "0vXOlX2nsuFq4urd1tDgT521FBAj3MARXz2+ITV1b6zcMXCVocbWUqSoQQQeDXrDoP4+9Jv6Ci66puLxOrsALV4TAIuiOII+6riScHn1rzF8ad"
    "Z0/X+tNU1fS/FFrd3K3kB0ALG4yZAxyTVuZpx4I4uJGfKP41K9L51VnH8Q/WoqCTUx0on/AO9WZH8Q/Wske5ql2PpP+z2P/wCFWkkiJDmfXzmt"
    "B4/CqD8AB/8Awo0f/wBK/wD61VfvSKnk+8ymPYTdI2GZArzj+2ayyronTnlNjeX3diz94AhMp+U16MuhuaME4Oa81/tmLI6O0dBgkuvyR3wip4"
    "+wTPEl0YfUPegZPnBFBd/56vnQMHzj51XRa1wetP2KPEHUT6kZi2Xj1ynFeuWWiWygkEiYkzGcR+FeTf2JglOr3KiCT9mWAB80161a2ytIJSZI"
    "J7yKsnwkUw9RZI2tpTyQO1eKP20ZX8R7sEcNtAD/APppr2yoYmvE37Z52/Ei6PA8Nqf/AO2moR9Ry9DKvh702w9dm/1S9t7CyZQXluvkjeAQNr"
    "Y/iWewrSOofjzd2HTjfTnSratPsm29njLgvwRlIIwlPyz71hOoatcPJDRcV4aMJROBUY46pXJqbyJKkQUHdsmNd6gvNSfW6+8txazJKlTNR1vc"
    "KDg8xppzR0TI9aquyaVFs018ON7CeaF+0U4vyjNNunGHLhwJQO9aroPSzTtv4rqC4sp8qE8j3NThByK5zUSh6ZoSlkOvJUlESDHJq16dYFO1hp"
    "hW5X3WkiVKP9atml9Jajqt+Lawti4sZVjytj1J7VqvSfQ1l08pLiouL5X3n1DA/wDT6VoUVEo5mY1aaujprqsWuraUlbDQT41q8YJ3AGZ9YIxW"
    "86Nd9P6npiLzTGbRxhxPIElP+0jsfavMXxuvivr/AFR5KuHiifXb5f5VG9C9e6j07eBy3e3NLIDrKj5Vj+vvVbnzTLI40lwj051L01oussKbVb"
    "otns7XEDg+49KxvrHpjVNEWtTiC4wZCXEiQoen/BrVul+pLPWtKZ1C2WlbDogyZU2rulX9+lPdQuLV+2U0+EutqBBSoSmppsqkonk7X9NtrglT"
    "aUsuyZH8Cv6VUb2zdt3ShaSCK3/r7ou2UpdzoxMwVLZJ4Hse/wAuayjWNPeShbDjZStGQFCIIqGSDRPFkTVIqVv/AJgFa78N1KGhYUr/AD0gAK"
    "isl27LiBMTWn9BFR0koC1AFZMAYmMU9O6mLUq4GqdMN3j1y3cutKS00AmF8GO/41oelKvHLVReaUozjcoE4IH0wRiqT0mi4Fk44+tSi4pEAngC"
    "c/mKv+mMNplDalpCVBOVTJKp/v5VpnK2ZcC9hv8AGnU9R0j4aanf2Dz1ndFTVupba4PhkQoeomB+Yrwzrd04/dLKlE5r3D+0OS78JNVXJB8ZiQ"
    "R945rwtqH/ALQr51lzM6GFdxma4UJFd3qg1Gr/ALO145ZdfaRcNFO9u7bUJEjChX0hWkLJSRg8j1r5kfBtS0dT2akBRIdTG3mfavpu2QtCVpJh"
    "SQQfmKk+yKX94EFezBG88nsDVc6zuotW0mUpgk59jB/WrBsBMtuRDkqHrjis96zvi8y4kSEoUEgjhQBPPvmpY1zZCXsedvjpNx1RbKOSbdH5E1"
    "PfCizQlkLUDzg1EfFpvxtdslEEnwgk/Qmr38OLZKLRoFP3hMjtU5riyMO5pDaFMacNmUrTk9jWc9cKVCwpXmAnOZrTbopGllvaOMY9KzDrMNlC"
    "gZHPHbFbtF3RvxdzEuqFb3V+voKrraJWBVh6lQA+sf7omoZlHn+vevXY18KIyXJN6Uyg+HG7d3nir/oAKEoIxxVL0lCAhBSvzd0xxVz0R1SSEx"
    "MgDNU5TXgVIu1s6PsyUCd3rT1vTHr9krswpSwMo5nvioJLyWW0+ZKlEZzVh6P1VKLgMrClJXiU8g+1Y5Ra5RNp90VzUbW7tlpLrakScT3rTPgz"
    "eFX2y1gAFsLPrIMfzqva86zcN+G+2h4AyFCAuPmKT6L1NWi393eNp8Vlm1dcW04YVASVCD9KjqdNLNgaXcvekeaHw9zQ+t3yizcggmPwrz9rKR"
    "e66zbLRgLKlJKo3AkY/KtfHUeh9WWy29Nvkt3ygdtpcKDa1n0SeFfQ/OKyTqS1uLPqi3tL9l23WpI3IWNp++Yj6gZFdHw/hlhk4TVSSf1PUeF9"
    "PkwaiUMi2ySZb7hOmt6u0bNhVvZs2/i+G8qTuMQQeDG0/iKpPW+pLOlstlZLt0ovOHA8pyAfoR+frUnqClO39zbNx+8SwxE9iCTn5etVHri+Fz"
    "qakoWS20NoEQB8vyrvdO0v8WN80r/f5/0PY9O0lZIXzSv/AD/d/wBCulcrqpam/wCLqLqog7uPlVmUsIaccJjakmapC3NzxUSZPrUvEmZLHCB5"
    "r/5E1VYMWFerbJmye2t5zR3LhShMxTK1XAg96MpRPA+tcDFH4UfMYLgVW6tfyHekiTuMmSfeuTuAiYBoQJIxmrGidABJ470KkbRgRSiAkCDPzF"
    "CoeoqElwVyl7DVq8dt3wWzBHB9Jq32lz9rtUOhQKiIVHY1QtQK/FlJODzUj03q32ZwtvH92oZ9vepdH6qtLqdmR/Cz1vhDry6bqfLyuoS4fyfo"
    "/wB+hZda1J3T7EBBKQ7KTnmP+9VR1x27OVEg/pT7qq/trxq3bt3ivYVSII5j1+VR1h4qEbU7oP5Vg6/qftOsajK4+lGTxjrvtfUJPHPdFVVduy"
    "HPSWmKuddt7dSSQt5KCI7EwaturhS33FE+ZSiST3zXfD6zC9VS84kqKELUYH+0gfmRR9UCTcL2pIG4wD2HpXoPC+BY8M370ez8Aafbpck36tf0"
    "/wDSOQkngmrh0LuYuVPb9o2hMeoJn+VVuzYK3QlKSdxhP41a9NaNsWkrSqFiQfU/9/1rf1fMsWBr3Ox4l1CwaKS9XwaJYXq3Nm6BP8PtS/Vust"
    "6FpSHWSleoPp3MJUJDQ/8Aekf/AEj69s1211a1020Xd3CS8UJhtuMOL7AnsBkn1iO9SekdS9EXfQGqtdRW4e193xS06WlKcUop/dlKxhIBgRgY"
    "4zXm9Pgm6yyg5RtKl++y9f8A08V0fp0m46rJjc42lSV/j9F6/wDpkWoXLtzcLW6tS1rUVKUoyST3JqU6V0o6jfoQUKU0ky5CgCBmOaibiC7Iq3"
    "9Gq+yaZe3ilIY8FpTqFr4WQMD3zH417fV5Hh07ceD6tq8vkaZyXHBnHWqhe9QXXhLWtsukIKpnaDA/KodyyWn1IHGKt1hpa7y5LhyVkkzU5c6A"
    "gskiMR25rwksfmycn6n5+12ny67PPJfdld+G2kpvddQy+FFoNOKVH/oMfmRTnUrfwLhxo5KFFPHpV8+E+ioZ1S+eW2CUWxSJGAoqH8garXWVuG"
    "dXfhKU7iTA4r0Xh/JtlLEfTvAkHp9O8D+pWQAFZ71H9SveHpoQBJUrmpFQ8xqv9YuH9yyD2Jiuv1XL5Wkmzv8AiTP5HTsrXqq/NkE26sObkKgg"
    "8jmp/Qmy9aXCSklQhXzFQLLckY57VoPw0sW3rh5LkbA3J+hr5zKP8zPhWRNsp93p7wenw1Z4xUvoVi+HRLagAc4rcdL6f0Z5xHiNIV8xV30TpH"
    "px3agtISe0AV53MkpujC4tnz/eCvaB+dM3BnvJp44Ce34UmUHbMVgLRkpM/OiKSSAKdKRGdse9JqSR3oGNVoCaCMillJxMUmBBoEck7FTiRVq6"
    "P6juNEuvtFv4K1kpKg6jcCAoGPWDwfn6xFWJAoGlbVhXpUoya7EXG0eo+mbk6vpbeoWjDqWnmt3hkFSh5cxPOZg/KrhoViw8sDcXVpBUlK15jA"
    "HGCKwX4S9buaao2+oOPuMpA8EJyhnzKKoT2ncfrH03fpzWdN1a1J02+tnPD8ivCXBSr0KYGOYPeJGK2LJuRm2bWPH7VDLiW1ouAlcE7juUB9Pm"
    "Pzp3aaZtZSEnfmELOMelLtXiFPFlSminb94cj2yc8/rUlZ7EW6EbgthaAppUcEcz6H2+lFsahFsbptiEjcIURgkzHvWTfFvoYFDmtaWylKkjdc"
    "NtjH/rA9PX8a2lLqPCCljcUgSJkx/M/pTa9Sy4ClQEEEARgD0qPfgskjxVrWnlW4hO1Q5AqtPtKbUQoEGvRHxf6Ib09X+M6UgfZXDDraf/AClf"
    "/sn8uKxnVdO8TcpAyO1UThRKMirGgpV9pSFEEEEUlVRcdzXbKGlEJke9CGIFFTvS9uVuFQMGQB+NRCk5+VXP4fWC7u9tLdCZU66An58CpwVshO"
    "XBvXwn+GVu4xb6xr6gsOIDrNmk8g8KWfzivQugMFDTbDfjBtPCGxhsCJgdhBqoaLpSbK2t2LcuANNpSJ9Pf8KuWks39ugPKUQhJCliZWDiMfWt"
    "zpKkUQXqyy2gSlQSHUqOwiEpgkicg1VvjHqw0v4ba466+pKjaKZAjIU5gA/QGrHYNEsEIfWpKcJBPAmBIGMc1nH7Udwlr4UXKSkh+8um0CPRIU"
    "f51R6l/ofP7qV0u6g4ZnJqU6D1V3StZt7ltakKQsKBBiKjtUtH1Xiz4aufSgtbW4Q4lQQrHtVHN2TbVUfTn4UdUW/VPQthqSFpLyW0t3AByFAc"
    "ke4zVrSryBR4nmOa8kfsedZv2upr6bunAGb5IS3vMBLoyj8ePrXqB65eceS0onyjcoSQEgf6vQc1Y4W7FGXArrjSVpQVZSvyEgT7j+f4140/bA"
    "6dFl1Wu6bQNtw2FkgfxDmf0+lexmvBumyjxSlSxKQJg+4rHP2pOnkar0I5fobWty1IVu2+sDb9MmrILjayORdmeBHRsWRQAkcU51Rot3a0RkGi"
    "WzC3cJBNZ6NHpZybl4YCzFChLz6oSFKJqb0np9y4WC6FBM8xVx0fQra32lLIeUcQBIqyGNyKZZYrsUzSemL29UkBv7ygB8zUhY2dtY9RMWjDiH"
    "tq073EjE9wPUe/erR1bqFvo+j/AGVkIN3ciVR/5TcYH/qVyfQQPWqR0w6pzXGVzJ3gzVk4xhSXchBzncn2Po/8BdqfhZpKdhEBeZ585q+LMQRV"
    "K+CTZZ+GmkoMRsJABn+Imrm9JaIAGRVOT77Jw+6htcuAWa1GCN5Cp7AmvM/7Z7n/AO62hI5BcuiFT2lNek7gLcsVowklWZGBxXmf9tXyaLoiAR"
    "/+IVA4+92qcKpjZ4wu/wDOV86Kx/mpo11/nK+dFYH70fOqy/0PXn7FxjUX8ZLKhzECU161ZV+8eTtwDIH615I/Y0B+2P7R5vAc2k8TAr1fZrJu"
    "3FEGRMirci4X0M0PUkZBHtFeJf204PxAu4B/y2vx2Cva6jDR2+hrxV+2eCevrnP/AJTUZ/2CqoruSZ5mVJUaKfTFOvClROeaTdRtn0qICPBpxZ"
    "N+I8lJGCabKqX6aZLt8iBMGYpxXIPtZoHSGnttBBDaScLBOIFb38MOkb/Wmg6G1M2Ije8oRv8AZNRnwX+GjerWFvrWrKP2IEeDbp+87BjPtNej"
    "dMZbtmG2WmkstNpCUtpAASPQVrvaqRmWPc7YwsdA07TbQW1lbJaSB5lDlfzNR+qWngb1n+EFWPQCauSUBxuSBzEDNVfrR1NloOo3JiGrda/eYN"
    "Vp2XONLg8HfEq5N31FfXBx4ry1R8zNUxailWKtHWi0r1J9SeCsmqsv70VTJ2wSLh0B1XqGg36XLZ0+GuEutEylafl6+9bf/wCIG7phq4YXDTiN"
    "6QTBA96826X/AO0J9JE1q7V6lvTrdtshSQ2BANXYZe5m1EbaLTqOqpcgFU7c7sc1Wepzp11pqn7xbbS0glLyjkkdv91VjW+omrYkApcd7IBwPm"
    "aperavd37u+4eUuBAE4A9qlPPxRCGD1G2oeEb5Za+5uMesVoPQykjTyFKMeIMCs1QZWDJq/wDRKothnlVVYn8RdlXwm19OLcU2SsKVC0jb7TP8"
    "q0HSQ844jyrCnFxAHETBNZr0ldpetShSz51pAz93nk1qGgbAUgub1ZIUT3n/AJrXMy4VzRG/Hchfwh1YJSqA4yST38xrwzqX/tKvnXuj40Mj/w"
    "CybXI3ZDSsnH+Z6eteGtUEXKvnWbKjfiQxIoRiuihAqmjQ3wX34O3v2HqiyfCArY+hX4Ga+legOeLpFk4ogrct0K59p/nXzF+HCtuuW0Y/eJr6"
    "VdNOqRoOlSJizBUQMgQOPwP4VZVxoolxKyS1B3ZbkpCvFQqYB2g4Ekn0gjNZn1a+hTaikQCokxxyM/WtCvblhVm+kodfSWtvkBI4Jmfess6quE"
    "rLwAhI4SOwEVKKpEG+TMeumw7qNopQn92R+dXnoVoJaZAB4AHpVN6lAXfWRPJCsHtmtB6NbJQ37Aduac+yHj+8XTVGvCsU43DsoGB+FZT11BQs"
    "5Igk1r2qtlemJ2pBITxOBWQdbGErCs8yeRXQ0K5Rux9zGuoUBTuJnNRVvO7bGTU5rSEneRwFYqFbGxyY/KvXQXwobjyTelyCMRVt0bgbY+dVCw"
    "MlMYzJq0ac4EpmY9PaqckWzXgjZOP3O1MAgYp/03eJTftKWoiFpmDBquv3CEBUSSRgk4FN9OvvCugQczxVMoOi2Xselde0TTNUZLrbKWluICgp"
    "kSOJ4H61kfVNreaH9rUhzxWXbV5BIPYtqGR9a07RdYU50lZXgXtUWdhKDERj9IrMfiFesOpugXSgeA4M/wAR2mqOkLIsmyXKujd0bd58YvtZkb"
    "moupdjdU9pWs3l5q1q7fPLvCFIbBfUVkJBwATkAe1U94/vjyc81OdN+bUrXMS6n9RX0VwjKDbXofY1CMoNtehoanlJ1i5d/d+CyVuL3D7sNpSP"
    "1P51nGsPeLdPOSDvWT+Jq93iiljWbht1KliW5Uk+XJlIx6AfhWb36/MRWbp0Ut0vZJFWhio3L2SX9L/yMNWdS3pTxVPmEfjVPSZXzyc1ZOo1qG"
    "nBIiFLE+tV23TvXHEV53xBl36iMPZHynx3qPN6jHGv5Uv1JBidoxS5SRycmnTOnn/Ck34eZ2+L4Sm93nBiQY9PekVJIMms8F8J5aK4CJEn0pYo"
    "EcQKXsWbV1u4Nw+Gi21ubEElxe4AJGPQk5jAPeAU7hkNubA4l3yiSkGJImMgcHH0xPNOxMTBH8IzRVQrJBEe9CtIAoUZ7VCXsVMZXduC0pUEnt"
    "UYm0fLkISfwq/9NdL6l1BeotNPs3Lh5WdqBhI9SeAB6mBV3tenuiem2wrVrk6/qCQD9nsnNtsg+ineVc/wCMHNc/JoJanIo41b+X74/E6Gh6Nq"
    "ddJRxRv9/vuZb0v0lqurXaWbSyfuXj/A2gqMfSr/AHvQVp03pxueor9hm5jyadbqDj61f7iPKge+fkTU051pfqaFlYIt9IsMBTGnt+FuA7lWVE"
    "x3Jqk6vqBubqVkkAwPQCtGXpT0UV5j5fp3/P8Af4nY6p0KHSMKlndzl2X+X+/xJro1hbFnf3iWgQEJbIzjcZ//ANKhLobnY7VY7WLfpFu4CwHH"
    "rggt9ikAQfx3D8agm2VXFyhpEFS1BIkxk163oeNR025+p9L8I6dYumxl78jrQGQ4/uUZgY9jUmHlC9WN4AHl5wO1OdNsEacVJceStzzEhtUpG3"
    "ke9RVkVvQ4sJUSSa5HXcqltjHsea8a6pbYY4+rsktSXv0dYJAIWmO+YP8AWqusuJVBPbsaty3G2NPC8pWVKSlRTISYGTVQcws/PNdjoUf9srPU"
    "+FMf+wha/dhmcrANXDXHfsXQJ2+YXBShBPKUk7oPviqjapSp0blBKe5pz1pfE6Vp9oEONoAK0BfcYAP1g1PrTrCWeKMnlaKUv3zwTXRrPjtJd2"
    "EgAFRq03iGvCG1JHpVb+HgU5pTS0qOCUqI7Z9Ksl+pak7pPyNedwQpcnzDRY7gmyb6EQWtM1B5Y/duLQgcZ2gz+Sqzbrx1LmtOAKB2gJMfjH51"
    "o+l3CbDo4uOrADq3HAY44T9Pu1kOs3Krq8deUZUtRNdPoWFvNPJ6HvfDGBqUsj7Eao+eqr1KoOakpKZ8oAq2NtLWvygk/Kmdt0fq+rai4tu2UJ"
    "Ucxir/ABFnSwKF92ZfG+pS0kca9X/b/wBKvZtSQSDFXr4eMOHUwlCVHc2obRVp6b+Et84lKntvumtQ6L+H2n6VfNLebIUMT3rxWXVY4wruz5PJ"
    "oq+lW1+lcIaWUkjJ5FaB0jply88lTq1IHvU663odgnyPNoKeyqhdV6203T1AOFkgcFBzXnsz3ytIxtcnz72bTmPTNGcCFNAhRKuNsUspHIM4oP"
    "DMYFYAsYOJMYFN3AZqScbIScQO9NnUelIEMFJ9aJsM+1O9gJo3gyD2oGMVpAAxSYBp8psGmyk5Inj0oAVtX1tQdxAHAFaL8Neq39GvmUvuLNqt"
    "wEp8VSUtkkSvbIBMCM/iIBGbJwae2zykrEmEgyfepwk4uyMo2j1jo2tp1C0F8W1BKkBSUJRmOfXIj5d8VY9Ov0EJa8cpSVknAJTCScev/FYl8N"
    "eqbjUbIsXjTG2zbQ1bpZCg68YMApAhSQlJ4jsc8i72OuOsuB1TO5pxYMpxsJiI9Tj8q3qKnG4mB5HjlTNYaBQ4UE/u1AKSpHB74+lHVa+Xyp3E"
    "xED1+dVvQtZZXY+A86haVGELQZBWeUwcgA/kRUhZalCFIecUlI8wPcD+v6CqmmmalkjJDbWrJK23GHmULCkwUqTKVDuD615z+J/SytF1Fb9qlR"
    "snVEoEyWzP3T/L1FenLkB7iFlQEGYAng/33qi/EnTmnLQpuWw8gpgiYEj+E/yqSip/CVzk8fxHlm8tPHBKR5wPxqGdYUk5Gaumvac5Y3i052Tg"
    "1HXNm3csKdaB8VIlxEcj1H86ySg06ZohO1ZViI5oyVcU6uGNvam6myOKgW2ADJFaj8Hl2dv1VpP254MMh5KlLPAAM/yrL2h+8A96vvSl02nV7N"
    "L9ul5htvZtKtvM5ntk1dhVzRVmdRdHtRvVdN+yNXbF80GXipSHN8FaQTz7jP8AZq0aJqTOpu73ltIbahxBZSDAHGOfeflXkC215arFjTy+pDTR"
    "WW9+NpJyJ9DAFWPRrq8D4Fjq6kpEFKVq2qCu6Ynn3kTFdX7IpriRzJa9438UT1nZXVpaKQbRaXWCkncCQRxn3Ek4pLrez0+76curnULG0u2WGF"
    "ONIebCgklOCAe8VgvTPXGraEsMruFXTUncllwbmyMkGe3zpl8YPiV1BbdIXD7D+63vXgxvWmVBJSVY7E9qz5NJLH8TfBdh6niypRXd+hm95042"
    "9rxs7eys9y1YBQTE5/HIFTlh0h4CnW39L0Va20BbZeQQHTIKUpAIJKuKxC56x1dN4Hm7+6bWkylSHSnb6RHFcrrrXVPpuFarfKdSZSsvkkH51V"
    "58F2Rq8mTdnqD4S6Jo9l1/c6b1BpFqxdOJSq1U2+UfZVyFJgg/rPFb+4+oPIfC1urSvG1QClTgziI9RXzv0H4gavp981covHN7TgcTv8w3Dvmv"
    "RXR/7TNjdtpt+pNCaG4wbiwXsUgRztMyZzzGag5xk+C2MXHueibZ5td467sWwlKPK2rBExgRxkn6VlX7V3W9vofQA6fY2fbNWSVOCcoZSrB/+I"
    "iZ9AfWrJ058Q+jteslP6V1C02lCVOPtXXlcaSlJJX/ALoHYTXjv45dbvdb9cXmoA7WXF7GGxgIbThA/AClJUrJ2nwZ19nXfXqjnbOTWi9M9Frc"
    "6euNWBt4YcSgslQ8QzwQO4qP6f0u2Q0lwrQSmRBwkwMqn1nAHyrbfgz8M73qFr/EL0rtNMKvvkELfHfbP8PvRDH6srnNy4RQdC6avtTuEWtpZu"
    "vPKgBtlEk/M9hWzdC/Aa7vXEK6gvF6a2RIaYMu/LOBW0dLdM6ToVqWdNsk2+0zgQtQ9STnirFapSxKlEJVHc5mCTTlkrhEo4r7nze+PNkxpnX2"
    "sadaLLlta3jrLKiZJQlRSJ9TAGaqnRQnWGZP8Q/Wpn4tXKrnqW8eUZUt1Sj8yTUJ0WrbrDP/AKh+tUt/EXpVCkfTn4XNeF0HpaCmClkSDgg1P3"
    "FwllKXFfdUYmqZ8IbpJ+FWiLW5Kvs5jOSQpU1KardPri3bIKE5JPb5/rTcN0mVrhElfOpatmllZKVKO4KzIPI/OvLv7azqwxozCwU7bdxUfNxQ"
    "n8q9Cu3bighDJ8REEmFgAZyT6j+Vebf20HNz2iABQH2AzuEGfFcn86sUaQ3yeSrj/NPzrrcfvRXXH+YfnQ23+aKoRcux67/Y3QoXLqh/7tf44r"
    "1RZH/rHPKE7kzHPYSK8wfsYGX7hKVDd4SsRnkV6nsVNgBISPNuXunvMVdlfC+hRBdxyv7p+Rrxn+2e2f8AxwtRH3mGj/8ALXs1RTsJmQR614+/"
    "bPSD1cFwf/Zmufkaqh6jZ5iKMkzSVwE+GRndNPFBsIcKid38IFR9wsQQaiCXI0WfNVt+HrCnL9JTMkwMepAqonKq0b4QM+JrVqjYFbnUiPrNW4"
    "1chZeInuv4ZWBs+ktMYDRR+4BIjgn/AL1cG2F7UhaNxJxjgUx0VTLNjbNAnDaJ7xipthIKdyVHarJMd6eSTuxRVKhJxKAjZESIA7gVnnxsuHLD"
    "4e6xcLQILQaBBxKlAVoz+Eq2pnHmmsu/aKUj/wCzPWNqTPiMk+n3qjAcux4W1/e5cOKjkk1ALELito1zrzoh74MJ6QV0k2Oo2nSoaqlDYJ/elW"
    "4qA3k7CUbSY79gKxhX7x7yjvVb7gyV0ZlJl1awhKe5P40+1DX3fsotrclAyFLnJ/pUE5ckpCU4SBFJbgRnmi67FbjfLAeWpapJNJEUpAPagUmK"
    "ixhEDzVculnShhMHhQ+dU5OFVZ+nXNrYx3qUHyQydjTekr1YV4YJM8Ce5BA/Wth6PcfHhJlR2oAKdv3eIn6VhnTbs3CTMx24/Ctz6B81sl9SiU"
    "riMzERjNbt3wGOMf4hKfF1sH4U9QGSCGGyocx+9Tg14S1Yf9Uv517u+K8//ZfrpC+bVAKQZJAcTXhPVx/1S/nVGTsjo4lbZH0IGa4DNDFU2W0W"
    "foAn/HbaBnxU/rX0c6Ou7hfRmgvIGVMAA8k+YCB9Jr5z/DhIV1FZpPd9H619EummmGel9LDchCbYJTKszKo+smKugvhKMv3iW6lKUWKw0S2g7V"
    "iMSYOP0/E1lnUy1eC4pXPCPlya0bUri5Z0tkOtbUbkp3LEwmMSPrWbdUGWyoJCvJHtnNNdiDKHqbi39RtAoA/ekD51pfQ9wLW4ZcDTbscpcTKT"
    "is1fA+3WqkwNqikpP8q0XpMKKkeUkDn3pZPQeLuXXV7lblqD9xRk44rKusWS8FQMmRPYVrLrfi6elvaAEiZ7xWa9YNqUHDPyArdopU0bsfcxnV"
    "myHnWoGMmfaoB1GxzgZ9KtGvJWLpSVQO5NV9TSg4SUkHtXr8TuCL9qFbb93tKTJiTNStpdLT5SrB7iogSMhVKhe2PQ02OE2uxL3VzuSkE47QKb"
    "M3MPNqBM947UycdJSAlU+1EbWVHbwqc1HaNzcnZ6A+Gl2dR6SNqla1OsuQAeNp9PXIP41VfiTo98ww46WVlMESAYHarh+z9YF9h3xUfw7gT8xW"
    "v6poNhqVoq3umELSpJSZHqK4z6rHRantas1abqC0mojKrSabPCT7akPncCDNT/AEqAdWswd0eMjj51evjZ0Ejp7UE3Fi2r7I4TwPumqR00nZq1"
    "oCP/ADk/rX0TR6vHq9M8uN8NH2XQa3Hq9K8uN8NE/wBSvKZ0h5qFD7RfuqnsUjH6/pVDu1AuQeJq59cuJS4zbJJO0LcV81qJiqQ4qXoq/S/Dgv"
    "3NODjDfuRmveGUoC1qEAmB9KiLJvcuBUr1ICVNQmMQffNNbNpACSlcyJOIivGa+Xm62T9j4V17P9p6tmkvR1+XH+B0huEme3ajbJghUilEeVJx"
    "MjvRecmraMSRyGyMkGDSnhK2gxg8GjbyraCBgRSrdwGnEKdT4qUjCZxUZWNxpWNH2lNEJUeRNSfTmnJvbkteLbtbW1ulTytqYQkqifUwEgd1ED"
    "EzUbfv/aLlTsBCSZCRwPapDpm+VZ6gH/BZfCEkhLqdyJ7EjgwYMGQYyCJFPDDzZqD9Tb0rTQ1Grhjn6stN3rzmn2FxpWlvutWD6hvxsW+EiAVw"
    "T7nbJA94moEXKnF5JIPNR1/c+K9uyB2o9k4N4ivXabFjw/DBUj7fosGHTJY8SpIk7h0M2S1kqCjhMDmozTWHri5ClkpTPrk1KubChoOgFuSRHM"
    "070e08S5BQDkwAK8t1ubyaxx9qPlPjTUS1XWPJXaNL/P8AkntZbbstFtbVVuon7KkpdnAKlbzP0P6e9VlpQ8UA8TmpvrF6NXeZStJQ3+7SArcI"
    "AgflUAk5mvV9Pw+Xp4r5H2DpGn8jRwh8kWp1b7HT14484CEoShoxyCIEfSahdESpxgHJyZptrd/cf4M20t8qQSIT/oicfpSvRz7ZZ2LKt+4xHf"
    "FeR6za1Di/Q+TeNMrfUY4n6E/qDL3/AIfBC1hHiFRSOFcAfhBqqug7s5rS0Xtsxo1upxDbhO5RBHHmUASfpVA1d9L1wslsIWFQQOABj5n8a9D0"
    "TJLyVBo+i+GckvskIOPCXcZI+961FdV3q3b1ttTqnA00lCZ4TiYH41Z+n7RFxd7nCnwmvOsK4ImqPr9z9q1Z987RvcJhIgDPb2qnr+dLGsaOP4"
    "61ijpY4V3bNI+F9z/92uMoIlDm8+oB71ar+6S0StpapCjEngRWb/D25U286ykkFxrEHuKs9wtfiQpRUewnmuVhVwPG9N+LEif6y1EW3SljYonc"
    "42lZIwIUNx+fNUPR2rC71JDOoXBYaUcrHapbry6CtQ+zNgeHbjYhQM7hAE8e1Ul99SHD5q9DosHlaX2b5/M+n6DB5GiUVw3/AJN90DpLpOztE3"
    "njeKdshS1AipJjVtD0xvcl61O0eorzqepb/T9OX4Ny4EkRs3GM+1V5WtXd0sqceWQfevGdV0WR5kp5HI+YeKMU4amMJ5HLi/pf/h6U1f4qaVZ7"
    "kISkn1QaqV38XblV6g2kBIWBCjzWKruVmUlUkZJJ5orLig6FySAoEVl+xYoL3PMTikuDTuqusdVu3V73VJBJgDGKqar+5fdBccWqTkk80rdlLx"
    "SpQlRSFR8xNNmkw6IxHaKxavEo9jPKHxGbLSiSOfWiKiDntSuw+/4UBbEeYTXmCgbkfWmzrZk/On5aHoSaRU3yOaATGSWwOOaOG5NOEtFJgc0s"
    "zarcSVBJ2juBRQ3Ii7hvG1I+ZpotuDiply2VvUDAgxNJGzAGDJooLItDUGYzR9hB4zUkhhCBnMc0ipIBJ70ALaJqdzpd81d26il1onZ6ZEGfUR"
    "2rVul+oTqFohbqm3LgwX9qynbBgE7uQTkmeT2wKx8okyTUhpNy8w4oB9bSFp2LKeSk8irsOZwZRmwrIvmeitNvG13HiP8AlVgubURtIVIAjsY/"
    "Cp601BNywDt2XG0hafuhQkCc+s/lWedNaraX+mNO2yPAS3jw+QyQQI4AIIg/0ipJeti0LqFgOqWk7SDAJnG7vg+nMV0HGMlaOfFyhJpmi6VfpX"
    "Z+EHP37CfuqVBUPn3/AL9Kg+srhxaU3LafEYWoDcDlBH8J+tVWw195LreoeUusEpCokGRwR3H996mtXuhqFgnVLCFodRsvLQnEgZj/AHDsago7"
    "JJlzm5wpmadRWTT5W1tlQnkQeZz71Rrxh6yfkSkTKVCtI1u28Z03TTxeYUdiXSfMPZQ/nVZ1WzLrZCxA/i9QfWq88bdlmGW1UU6/YQ+lTzSYIy"
    "tI7e49qi3GZqecZcYf2mMGPY0heWgTLrYBb+fFYmmbYshG2T4o+dWawUWrwq/2gH0iMzUQ0kJeSSMTU0zHmWQQoxIVI7etSx9yOTsT1lcJCVNO"
    "kElRIVEx3k/hVp6WdurtpxO1D/gL8yG07Xj6FJ7j51nySAZWSDg9s1LadeqYdbeaXtWgD7pjdng+3NdPBn2s52bDvRrzDSn+UmzvQpBSkuf56e"
    "QdxxIx3qP+PdstPQraXHVqU1qe1P8ApdT4UhwehPcfXvUL03cvJZVbodWplxYPgvJhKvkeAe04NT3xzvGrr4f6Y2x4aW0PJ2pTyYbKN6vUnZz6"
    "D2q/PPdjZl02BY8qPMN2gh0/OmxkVJXyf3h9KYrTmK4R6OLEpIxNKtXDrZwo0QpIotMn3JW11q6ZSUhxeRGFUii5Uu4S4oyd00wpRlUKHzp2Jx"
    "RdGVv3epLfdWva4fGXBgEnJ+XNa90j8StW0nTxbi9vpSUBkJdhDaAIAj2jFY7prgVpyAIgo2kjkFJn85qUtLk+GQFpCDG4TJJ9vSt2GSSOdli2"
    "z0RoPxu6gtmFtfaRepUiALhvKfee8Zqe6X+MmpvazZou0WCmnndrhyCmREn6E1550Y3Vz4qkNlQbQN/YQCJHzzVn0V37G6blp5DFy0jeytSSUY"
    "P3T8xPP86348WOfLiZJ5MsYtRfJivXDxf1R5ZMyomaZdKr8PVGT6LEfjTvq9rwtSebH8CymfWDFN+k079at07Av94nykxOeK40l/Eo7UX/AAz2"
    "18LPih0va/D7TrK4v3GHbS2/eBTUguFSsfmakn/il0upS/C15hYWnYEqbUBPefpXkZm9cRYJE7UJ5KTEmTn+/Wo9V85uP7xwjmtr2KnRj3Tbas"
    "9xaJ1To2ouKetdVsBtAISm4SlRABxtPy/T1rDv2xtYbuX9IbZdYWlzT9yvDg5DzmZ7TmsesNXuWBDbszzIkpHrNRPWl+88hlt11S9iNontkmoZ"
    "Ix2WizFKW5RZTbgys11vh0Umsyo0dg/vB86xI3I9ifsW+H/itwCYUWFR/wDqTXqAByUttJCCpAB/X6ZmvEv7OPU2r6DrBTpbTLyn7ZSVIc9AoH"
    "H+7t7zFeqOj/iHaXGjBzU20sOhe0jPnkSYEdpE/MetaZYZyipJWZVlintZoJSSgtZn1Pp7V5J/bPQR1C0sJ8ptWszzg16THV+kKX4n2lKlf+Wg"
    "mCtPqPXIrzH+1/rFnqj+mXNqhaPEs0lc8AhShAquOKau0PfFukzzFcOQSKYOqknNK3K/Meeabq4mapNEYhRhVbF+z9Zm66n09oJB3von2EiT7V"
    "j6ea3b9mRsudaaYkK2neFfOBMflV2D7xVmj8J7es2HPCCErTKDBHh9wMfPk1KNuvJZStzwwcztMAH3/OoxSlB5XlUEhQG1PmORzFG3j7SEOkpJ"
    "HkSf9R7n1gUpRsiOVukOSHAcGYGARzWZ/Hn998ONaZASChlC/bCx+dXy9febeU0SPDX94ds/9vyrOvjG6pfQ+tDcDutFySc4IqUFyKT4PBmqlX"
    "2tecbjTRJM081kf9W4PemKcGszG2HNCJoIo7YzSE+ws2kRXLTApRvigdiKCI1IG6pvRVkJSPeoU4NTGlRsTAzP400Rlyi/9NuiYSUhYIIMTW7d"
    "CFSWAELUUghXmH3c/wDJNYJ0yiXEbickJrcuh3A5bpQVhDicDMhWMzWyH3DL2mib+J/iH4cdQtEQlNuntifER3rxBrLZReOIPINe3fiStS/h51"
    "ASUp/6fdAPPnR/zXifqIxqbp96hkXwo3YH8TImBQx3ijFMGCK4VRRsosvw+xr9qR/71P619D+jrW7vOitNu3diUBglClKAPqPlkH8a+d/QR267"
    "akc+Kn9RXvjoR4noLS3FPEoVbkrCj5cEZ9uYrRjXwGHN/wAhPag5dK0tsJcU6JG9JjJMAj3FZ71C0pDbrUylC1IBnvkf0q5XbdzAQwpIkbAhK+"
    "M5J9BVM1tRDxGSCSVdoM80SRBO0UByBe28xuSpQnse01o/SpSCmSMDj1rO9QWx/ibCkJ2kLIUBV/6YIOxU5pZPQMBpVq4FacQU8pxNUPqu12Fw"
    "FIz6Zq96XtNmWyO0iBVZ6pbUpBBM5OYq7SypmyBgfVjKvtBI9e1VghUlIxn8K0Xq/TyFlYSdpxMVRnWCh0hQkV67TZLgbaT5GShGTGTNA6o7QJ"
    "xTlwAphKR7Ul4cCCkDE81oTDgSJJHYYrrRJ8ZJ9TR0oMQO3elbJsqukCcTQ3SBdz1B8CVNp0xsGN2zmtTdWG2yo9hWUfBllxnS2oBgAQa0LqO5"
    "NtpNw4DG1E/mK8VrMfmaml6mWWPfmUV6srPWrmm6xauWl0lKkZBmsSe6VOm68282pDluCVpnnA/s06ver1u6u+ytagCogZ5zUppD7l1avXC1FS"
    "G0kgKGPxNe40Omz9OxVfwv0+p9P6dpNR0vC1fwv0+pmXWb4d1R0BQIbAbkAjI5595quIt3VAvBCigGCqMAngfkfwqS6hfUq7cdc+8txSlfOad2"
    "nVusW3SVx0ui8CdHuHQ86yG0EqVIM7o3fwp79q9PlyvHjUIelXz6e/b9Pqj02p1HlYtkKuNXzVL37P8Ax9UU/qRtQQ2qcg7SRximloEhCYnd3x"
    "UtrwC9OYOI3nPrUdbo2ivIRTllcmfn3T5XnyTyP1b/ALi4juaLuBoyh5cUmQeAa0nQao4r7HNF3bu5xQhBHt9KVQySAYMGokXyNHEmFGYBFdpt"
    "0lF0W1hSgcDaqPn+U/3wtdIUltUSMVEWriUXoLiSqZCQDkGqVleLPBp1ya+l5Xh1mOSdcrklblzes7eKPaObV+amrhyT2oWlyqBn5V6J6pxmfV"
    "3rtuTlliuXlKs2CDAKlcewFT3Sdwtt1DigCGz4x9SE5I/Kq9p6FP2C1pIJZWPJ6hUgn8QPxqWt1+DYPvrSUAJSmR2UTx9RuxXLzY/N1vPq0eG1"
    "mmln8Rq+0mn+FKxG8cCnCQIE4FIoIJima7pBewvy0pbPSvzGvZxnGqR9lhnjXB3UMlLDcfdTOfQ5/rS/Tii20on+EjI571a9K0TpHUdJaf1Lq8"
    "WF2oELYVpzjvhwTEKSYMiD9ag7y0sLO4ubfT9TTeMJgh/wi2FR6A5jPevB67fPVzck1y+6f7Z8Q8SabU5eqTzSi0r49Lr69/wHGuX7gS2ypcIQ"
    "gbQPcAn9TUIt8TzTbV7hfiFKllRT5c+2P5VHouiFScivX6XLHFijH5I+t6HPHBp8eP2S/sTarks2jziSMII9jVPUrxHpGferEWbvUtPuUWjC3Q"
    "y34zgR/CgEAqPtJFRdjYqDgBTJJ5rg9cyedmjGPZI8F40zT1OphjiuEv6t/wDhP9FJcb1FsAZUCn8RWo9PaE9fg6jcBNtYWyty3nOHFDIbR/qU"
    "ePaZPaax05pFlojFtqvUAWEKSHbaySra7cDsT/obJ7nJE7R3DrUutNV1C/aceeQhlsbG7dtO1ltHG1KeBg/P1qGl02fNjrHwvf8AT9/mT6L0bU"
    "ZMSrhe7/siu68squ3ZWFwSN2P5VW7kyv1qZ1FX7xzzb/MfNMz71BXJ88cgV6jL8ONI+h6j4IJEZryim2Q3IBUqY9aj7dJUBGPY041dybpCIkJH"
    "60RhJK5kQK8XrpLJqW/Y+O9fzedr5tenH5B0iSBPNL22He1J4JEdu3rThkFKYORzWfIvhOLONljQlC2kKgztE/hXNBKngCJE8zmuslKctmwEzC"
    "ee8UohA8XYhUj2Nc7U8lezkz5y1BEkSO2aRU2lIJxE8VOeAA2UkjI5nPNMbxkbz3AGAO1eSaOVZEqTmSKAoTuEinLqCMmP1oikJCQqST6elRok"
    "IeGAqVcelWzo5/p8Wut2+vPOMB3S3U2Sm2EuH7SkpW0kkpOxKijaVJhWQJCSo1V4JJnvTq2tyPvCTGBTQmxm6CVRAzxSaWhuUVyNozUsliFFcb"
    "lnk+lNbxELIUBnmO9NqhKVkO+kkkxjtSJRkCKkXWjGAeaTLW2BHmNQJp0MQjzRRggiQkYp+GPDElJJPeiJZkGRHvQNyH/TV+5a6nbvvLcLTIKY"
    "CuEmZA/En/vV9Vci4sg4pratTfl3pjE/l9KzVKYiRAqw6FqCmGy0uSgmQkczjJPyrRhybeGZ8uO+UT7b6mFbDGPLAIIzH0+tOmNScsHl+DyoAZ"
    "OE+pH6VHOkKiCBHGO1EWDsIzB9e9X72irZaJN27tnH1ONoWBBKgDhXvHfvj296jbhbDiUlKzuHaBE+n9+lL2m5ICgP9u49/UUL/lbLYbTtkcDm"
    "nutcgo0yK1KyQ4VMhCdxymQME1Wb+1WxuZUFHPlJETV4S0txJzJIgDg1GajpAekq8qx5ZPAjtVWSF8otxzrhlGW3tXE/M1NWjbmwu7VEKzTd+3"
    "KHdu0qIOaldHa86jtO4QZEYqiC5LZu0c9bhthtRicfPIBp/pDzDLZQ+wFIWYnukTk/360o/aK2BzaUzn6z6UklCwYAIXHJ4/OtkG4ytGVpSVFp"
    "0DWv8LWp5hKFtuNrYBdZSsKSoEKICgc+hGR2pz8Q75Nx8MdEYLaQtp1YUvblf3ikE+wPH+6qzape2jxFb9yQlCicAT2p11XcuO9Ppsire20sKQ"
    "CZ2Ygx7GJrRKScG2VRTU1XuZRfJO8getMdp3HvUzeskLIimSWhviuS+51kLnTEO6Y082YfKiNn+qBP41DuNlJq3ak0bbTdP27gVNqcniDuIx+F"
    "RF4yLkeOkALH+YAPzqckEJEIRQoGae3Nk4z99JH0pttAMGoF1lj0Bc2S2yJCSFx+R/UH6VJsF07QAD5gBjJ9JqC6dcCbtLSiQlcpJ+eKs2nJSL"
    "1rxAY8QFUevcVqw88GPMqZK6Kt0JUguLAWuCnsZOSfwq13OoeDp7Vq2gYcKZJkqJgK+nEVC21qkrW4tamyHQjYOBzwPaB+Io/UCnWbsuKeUsmF"
    "lX8UHJn611YXCJhaUpGd9aLQvUXloSUgq4JmmPTMNazbKcSSnxEmByRNOuo0Avk/wrTUdoYU3eJdMhLfmJ+Vcef3zq4/+MtTq1BlpW1CUr3Kj1"
    "Enmm94wtt9CTvG8Ap3e9c28pzTmwUCEk7CnKie4P0oUL3p/wCoWopVlKu6e2fbHFaOGjLTuxxp7S1PCClEEjaeMdpqO6zLj96ryArgTsTAOOY9"
    "6svT2nP3TxW0wpaEYWpCNwAkZPt71F9XGSyEgJ2gpiPMI7E94qzJH+CPG/4hRl27ok+GqPlXMoKXQCIM9xFTK3C214i1qI/gHr/xUbuU7cBajJ"
    "J5rn0b02zavgpeCwuX3QoBblgpCBOVEvNkx7gAn6VvHSV+y7bG6ebU8yysou0pUAWxv3JURyQZgn1SJwK899DqXYq0y4DJQ4mxcfbK0SlZ8Qpk"
    "zynBE+oitF6aUbPUNPKbxCr2W3XEgDa2ggL3AnBhP3kn175rvaeF4kjlZWt5rzD10q9eb1e2ceU2VNoUykJQ6gY3Ae0pPbnNYl+1K2tL1gHVJU"
    "sMuJlKpCkpcUkK9pABj3rWXOpWrnWJ05H2i48PcgIOVBQSFAzjKc+ylAVkv7S1otBQtFx9ot2VLYCgeHMKWI9p/SqcuN7GSxNb0ebXv8w5pOKV"
    "fTCzRYAAgye9cho69BUjNbd+zcCvrfR2vH8DfcIBXMRnj68VioxmK1v4BqH/AIv0sqWlIS6FSTHGfxxV2mVzSM+q4hZ7J/xW2Qbl1+5Nu4y1KE"
    "qXCskgY74Ax70naasCWDcLVCyFCTIBB4ntjPyFVDTHrC+1Rpy6viAu4WGwuAXgFeVIPzwa681Syc1S5DLrYbU0o7QmSSQBz6Ak/hW6WFLg5Szy"
    "9TQtduFOLTsCiVDtyrtn86zL4n3Kj0pqDMqWhVmpKRzMHJ+lT91qu/SLVSXSo+YrUFZcCR/PH41nnVWpeNY3DKnQUutvBIHooGP0FZo46ZpyZU"
    "keUtZB+1rn1pkEgVIawP8Aq1n1NMeDWGS5NHoABmKWaT6UlImnunI8R9KJAnFREwAIFEdxTm4b8M94pm6c0MBMffqa0gDaJPeoVOVc1PaS2C2J"
    "9acVyVz7F26Z8BLiPEWUDkEdx3rWugbplVyhppwSr94kSBKu6ff/AL1immW7iAoFaQFAkzxA9+1WPS2fEKPBdDe37ylTJ7iI/vIro4IblRhySp"
    "2bz18q2uPh/wBRJaU0lxFkSWw593atBUPwzXiXqXOpOR7V6A1Bpy26a1pf2hyDZGFKSR4srRj2jvPvXn7qCf8AEF/T9KhqcXlpI26LL5jbI0/e"
    "NcBQqEGhSmslHT9Cf6LUG9Yt1kxDiTP1r3j8L1tudE6OgIRtFtvdJEkJ3cx/prwb0k2peq26EAFSnUgZ7zWw9LalqVtpARZ3j6ErQpskrICck9"
    "jmYMCtenxuao52pltdnp+8v0odcW2E+KmUlCSMt+snk1T9bf8AEKrhkJIM/wAafxrGtR1e4Q4l168uQ4DJTunee5B7Amc0waurlT6khaVmSDMw"
    "PlmrZ4NvqZ45G0W/Unm/8SaKHQsByDBHPE1o/TTgKGzIg8msXsid7SgSVFQxWtdJPIFshRSCrtnFZsqLcL5Na0FYLaVKMwMD6006jYB3GBn3wP"
    "nSHTr4SkEnzq9+BUtqzCXWCoAKn3qOGW2Rti6Zl/UlwtrRruw8Jpbd0pCitSJUgpJ+6e08Gsi1JgtvqVt8s/jW19TWhUC3AwefWsr6isih4qCe"
    "Owr02hmuxsxU0VxaVKUODJxApJSFb1JJEU9KJUASZ9aRU0QpUgGulZPuN3LdTYBON3HvT7p9htWpNh9QQncOaarUtcASTwAewpxbgBcKPnJHm9"
    "KbVqizHBNnrL4Zafbo0JpxpYWkpiRUl10kI6au1dvDiaxv4M9cqsV/4dcugtxCZPuK1zqi7b1Lp24aaWBvRkDvXlMuDJj1alLtZVjwThqIyfa0"
    "eRNVcP8AirpnlZ/Wr70lqaU9MXIWshROzMwe9UHX2FW2svNLBG1Z/WpA6kj/AAFjT0IO/cVqXjuePyr6vkwrU4IJe6PuOTAtVpoRXuirdYOrDc"
    "pODKvUz71GadfC5tPETlQEKBMxNS3VtmfsgcQor3oMkcYJql6C4pi9CFKV4ajCwP1ryvUOozhrZQj2dr/B8g611vNDq+qUHw04V+FfmmXK+YUv"
    "TWBON6iB8kio5hle2CMATVsfsyNOYWBI3qIPbKeRVeQSkSSJHNGNJI8/pcCghuWyIJ47RRC2orMdvxpy4icD8BSjaJVKk5j6VYzXVoRZaBI3kw"
    "aWKUpjnPp2oyQJJMATSzaEKJKvKIPac0kCiRt6iUFXtFVe5lq7QsggJUCfxq4XLe9JE5qra0ghRhNYtZwlJehRJuE1JDp1W2I/GgNytbqlqMqV"
    "lRAgfhSNi8HrcFXKRtInvSrbaU+b17V2YvzYqcfU+iJvUxjmg+GWHpjVGbK6Su7ZU/arBQ80lW0qSfQ+oMEe4FS3VHUVrfsIstMszY2CFby0XN"
    "63VxG9aoEkCQBAAkxyZoZ1G3acS2le8zB2nFSxSCwy4P40bsf+oj+VVY8uKeWou5Ijp9Zp8mpUIu8iXf2/EFwK3TFLMkAb1qISKJBKZO0ADJmo"
    "nULxSgW2wQn9a16jqUdFjuXL9EdDX9ex9Kwbp8yfZfr8h9da3tPhtK8opfTr/wARLm5X8BOaqwCluARHrUhaJUlJIJB2wRXl31DNnyeZM+Y6zq"
    "eq1uV5ssuf7E5fPt3S3HG1DKyY9BUdCpgHvUW4660vcVkZxFO7e9aeBQs7VDg9lf0ru6TrMM1Y8nwv+h7npfifHqYrFn+GXv6P9CY0jU7vTL5q"
    "7s3VMvtGUqT+BHuCJBHBBirKzr+jME6jbafGoLyGlpBt2Fd1pBnd7JOB71Sx7mkH7pLIIHmc9PStuaeNfHl9DsavUYMUPN1FUiz3eruv3Cn7m5"
    "W664ZUtxRUo+5Jp0h5CmUqSRVDF6srzJmrLp9yBZMz3EkH5n+UVb0/WvPqPkirofWpdQ13tGKbS/p/kkLpcNnNQzi/MRJFP7h1Kmu80wb/AM3i"
    "Zx8q7GsyJHrNflVXfBE36SbpRUkxGKMykyPKKdvNqLxJySM496O21tJgfe7V42Ubm5e58WyyeXLLI/V2EbbBJURHoK5a+QcRS7Ta3nQ0gEqJiP"
    "Si3wabIZZO9U+ZZHP/ABUcyqFlc4PbZJ6WXF26Ak5An6VINsrWqd4kZgU00pQRboA4iFetSlopCnPLIn8652WN9yWLEpNWUkTtIyKa3QCjABp6"
    "tJSqU5FNHBkgCPrxXkDziGiWkqwR3pW6tyWwQAEDEjvTlpISqNoPanzoaeQlClZbGTGIpqNoTlyQltb7TJEmnqbTBVANObVkFYWe3r2p+G0qbG"
    "DI7/zppCbIoNhKYA+ZptcspJgiZFSrjX+088RSLzW5JhOe9DQLuQK2FAlR4oiWFTu281MLt0xBBk9jSS2YJGBFV7Se73I5TZPbihbZJJgDFSCL"
    "dSxnCaVDSU+UJweTSoLIpbEQo89qM00pJkSDUh9nK4ntRwwQIA7U0hbg+mEgKTPmOaeryBE49aaW7ISpMyTzUzb2gUNy0mfSrYvgiwdIS4FyFF"
    "MCAJ/v1qQRZBwkBIn9BRrJkhUJ79/TNTNuwgKKYMEipWQr1I9uwCUbEntmDRHrOW1IQkKdWYQFZA/oasLbDfhySJB75xSjdkC4HMRggHv71JMV"
    "GcXugrC1FttayFEKVzvzGKPpWlqZWW/BSpav/k/GtHXppfeT4cJSf7/v50ZOhJCyG0+ZSvNPJ/4pUk7JW2U5nRHrlCylASgYQFGCeSDUbd6S6h"
    "0ocDiwiQDBHr2PyNa43pKUtlKUlR4Uon+tIajopuEglIW6lvY2P4Ujj+ZNTU4i2SMjTYOhZCkqSUwJB7d6LqjK16c6VIAggY/nWhf+G1DcVJPM"
    "cVX+o9PNvaON7NpkYNWfysjHuZDqTPmJio4NS4O5Jqw6s1CyIHNN9O09bt2ytxCktKMhUYIHNYatm1PgNrSB9pZYiQi2Qkj0MSah0pUw8DEj8i"
    "PSpZ9w3GovPqAlaiqB8+1O7TSndSuEMMtqcccUAAkSSo1bt3diN06EtW1h/UrOX7Vp3/pWbZxYTlSGQEtq9lJbARIiUgEgnco069t/Cc8qtyD9"
    "1XqK3G56fToulI0xttq4XtDt1LYUCv0z6ZH41mWvaUhq+Va25UppwBbW4AEf6k8ngyBOSADAmjJjcUi6ErK1ZrKHkmYzV1ZIWkOkiFAHy9iefw"
    "M/iKpSmyhe0jvVn0C4S4wkKIJT94H+/r8xRhdMWWNo0OwdZvbNN264ULUotqS1lRI27ir0kSR8jUbrcruPOtQCPIhJkltPZJqO02+XbOkKUdqv"
    "KraY3Dsf77Gl9ReT9rUQsuhGQoyCodvyjmuv5inHk521xZVupbcqlQHBke8/2agGdxOyTE4FWrUQXXFAeUTyew9/Sq+tlpu6SG1lW7JMYFczPH"
    "4rN2CXFMt1h0pqTfS6ddumX7OweB+yvvNLSi5UCQUoVEKI+dQ9uttLmwqHPBBj/vT+76p1q90Cy6dutUu3dJsVFdvaLcJbaUZkgduT+JqHDwSt"
    "X8RGQpJoi6FJWWXSNXudK3GwvHWAtJQoJPKSMg0x11hDj61uSVjzqHoDmD7/AKUbRVt70q2ld0CAkKSClIMgrP8Au4gfWjX4lHht/cEiZyr3NX"
    "5JLZQ8cHdlWFs9fXnhpESY9hS9pbWlm6lxaDdOJP8AlkKCfqf6U6SktPQTCScGeDUikhShKlyT68VkSNDl6Drpy/vHdVNy8kqK0FtICISAeEpH"
    "YDsBWg6Vd6enUCdR1C3aS22lEuhUK2pCdwgEk4wMT3NUglVsiEXiiqACQkwPaud1S9dtn2jdPK8RQWolRG4+qu9dDDqHiVPkz5MCm7NWY17TbW"
    "/UbbX7FtWxD1u+2HFFtQWkhK/L96AJAxUH8Xn7J59FzYX9pqaXCVOi38QoKyBJhQH/ADWctX12hXkuXRHoec/3+FTKtb1l3TDbPard+AVbg14k"
    "JVzmPXJ/E056vzItUKGnUadlKe0R+6dV9iZdWuCrwggnAyYNQjzS23ClaSkgwQRxV6fuHSAyXHAkjhS6rmvNFUP9/uq/lXPkl6GyEn2ZEEfu59"
    "60H4R3IZ16z3LS2FLKNyuBKSJ/OqBHkIqy9G3Atbu3eIHkdSTPEAgn8qlgltyJlWoW7G0bNqGqrcUk7HcrWkJKpjzT+PmqWYcurXTHbpy5Utwt"
    "pG1B4G9JIUfXFUW7vHWwUuI2Fp4k7DwVAfzBpe66nceCWmyUJOHBOCDj9K68s8V3OHPDJ1RqWq9SNOaelbe0bUFQAghKlJH48zFUrUdVQppbm6"
    "UZSgbpgbSIH1NVZjVVDSHGwuDuxniY/pUc/fEW4EkAHHv/AHisEsqXYu2N9yiavm5X86jyKkdUH/VuY/ipkU+lc1vk6UeUJ1I6OmXvcJJ/KmIR"
    "86ldHQoKWsYASZP5UIUlSOfHlhQMEY96jXklM/rVldsi7apgQQmQfWoW4aIJSoccim4kYtMYMiVgVatFaBtj6hWPwP8ASq3btlVwEpE5irr09b"
    "BbMjdyoY4/uKsxRuRDLwi2dJ6Wm7auEtrDi1Nnw2ij7yRmfng1LdPWAvdVYt1S0XbhCRsGUgq7DuYil+gW0N3D7T8pm2UmFHakDdund39I9SKl"
    "tKeTbXrN40ygrTsfGwYVtM7T6GU/SK7OKFRObJ3JoddXWSrPSOordCHUt/4eVqQrO0h5tOZ7k5x615k6jTGorHy/SvWfXYRqHSmqaky44Evae4"
    "sbuFKLra1gfJSikeuyvKHU6VDVHJGcfpWXWO4o39PhsbREKGaECjHmjITNc5nScuCxdCN7tfsklW0eOiVHsN1aJpqwnTmhJG0wUj/48/OYrO+k"
    "SWtQbdiShU59s1pPSKWrpLLb7gCCFFSliYwSB9SBXQ0nsYtQuLHdtpx1C1cuVXjTLilkIaJlUASSf61zNopgbFIVvUCFDiCD/wAU5uLX7E5qCV"
    "pCXGwlACMgkkRn0waV0lyH2LhSlkrfUPQDic+81pmjMk6FXUISlJQQQFpIPBODV+6Nd3MIJUCY4iqe9bEsoKUbfOAR6YNWHpF3wlBuCczNYs6J"
    "4+Ga1oawCkcyKtO8P2wCMx696o2jO5TJwcxV00x1KglMEpUO/rWTszdFlb15obySM/Ks56ws0uFTjY24yDWt64zJUEkxBGaoGv2SVNqCpEe011"
    "9LmppmjFOmZQ+3tV6RxTZ1BylJ5zU5q1t4Tyh+ECo4slK5IkxXfjkTVmmQyQyY3TKoiiPgM8kZzmn5bKRJTntUfqiVJgnMYirYyse5xjYha37t"
    "tfPOtqghO5MHnzJraug+r13li2y85uVEHceaw9LaDaPL2gLCBn18wqa6G1MWt8lkmApXNGTFHLDk7PSq1Okbl3Tf+CxfFLTA1q325sfu3z6d6q"
    "mnsl27Q3HJrY7/AEYa9oe1QlSRKCKqvT3Sdw1q8vJnYcEV3+n9Txw0rjJ8xPonS+r4sehcZP4okfrOgof0lGxGxSWc++KyJOluMPLdUnyhe36/"
    "KvUzultP/u1bQFT9KwjqPThZ61cN8hLhivJYWs2Vyl37nwqG7UavJmf8zb/Nj3StTbX0z9ivEw4yseE5GUpIMgj5xmq0sbFQRT9LSlo2BMlWSq"
    "cAU3UypSySQYxNdSJ2I4+OBFkiQADn8aUXztSSQe9D4JBnI+VKKT4atpAj2qVk9vHISBAgew96AKwR3HFA4QkAk0G8GD37k/pSQtqFXW/+nkKT"
    "uOcDiqxrLPIxnmrOQPBAR2OZ9KidStt2QFGqs+PfBozZ8fFlJF05ZvFTcFJ5B4NJXmpv3EJ3bU9wKkNU09aTO3CuKjU2Kirg152eTUQi8SbooW"
    "pzxxvEpvb7DdpxW6feauen6k05bNFLawUISkpPBIGT9TJ+tV5vT/LJFSGmI8J5JUklJ5FS0uTNppNw4bJaXW59G3LA6bVEpcvu3C9sBKedqeJp"
    "S204urVI3QJxTywswpwL2gzkVP2rCGEBw7WyeZrbDBPNLfldsxyebU5N+Rtt+rK4nRFFO9LS1T6Cad2mj7itIIDoQTtPp71L3eplILFojYD95R"
    "+8f6UOjMLuH1SQV7FK2+uCa6WPTwXCR08ekTqJS9R08pdICSZH51DPtONK9DWnPaY24SchXc9/nVV1uzFslSUpSVz35HvWDU6L+aJRk008bK2i"
    "/fYbKQrf6BWYpFta1LK1qMHnOTSq7VZVO2c5pZi1yCpJg8AVhfnTSi26Q8s8mSChJtpdgWm5O+RPvVgUoIShuYUlKR9QM1G2rMuoZAmVAD61I3"
    "QLril8EncRXpukPyk2z1vhGPk75P6B1uSyNxMzij27aj6ehpo2lSzCpgU+SpLewKEya6ms1Nw4Z6nrGu26aTT9K/PgkWLRC2SFIAVxu9Kjrq2d"
    "t17TOfumOamLO7bDUIEq7yaaajdJQlTqzJBwk1x077nhNkXC2xk44nT7VQABccTBJ7VEtvOPPJnMcYot1cLeclUqzQ2aQXBBhXPyrFmyuTpdjJ"
    "klu4XYm7BxAYgkhU8elSlq5B3E57GeKhLaUCexOTNOw8QIzxVT5LMbojLkpVhO0H2xFNCnzRE+lLrVIzScSZ4j0rx55ewqZ74I7UswDChuie1E"
    "bbAyaWQhJKY7nJ9KaYMd2yPOlKUg47U8SghJxk8RTVuEnyEGOTTkqMBJ4inZGhFxuck5POaQcTJgpSDMCKdbh94zJFAGgY2g5Hc0xDDwocMnPN"
    "JqYO8gTn25qSLaY780VwBXOCBiKQ2yMKT2FGDUmniWkzJA+VGDaScjHalRLchqlnMRR2WVFeRiePWniWCSOIinVuzxtAnuTT4FfsJ2jSG1btsr"
    "jgjipFpjen3Oa63t/NuKfKM59akEpATOBE0CC2jXh/dTyfxqVt2XVg+HAPf2FRqFQCDxThFwpCSkKIHeDzTRFpjtlwbjukGIp8XtwCEiQTgkVB"
    "JeUSMxnEU8buBhIBV/uJ5P9KaYEzaNlbwQ0tJ9TuE09Kg24kJMgf6Tj5zUE264EpKSQM5BqRtXRtKiRukQKGNE9bOAgZgd5p35N0ge/GKgWnCl"
    "zChIzUi2+fAEkbkjJqtovjIkHtirVQBSgJySO5rOOs0tISvcd4IJBTjP/erdd6inatDx2JAkT3PP9ao3VLqX0Hwo2KGKvx9iqcrfBnt1pCr3xD"
    "bOIUsSoIUqCrEwPfBx3wOTSQ1G/s+llaQXALZ18vpb2CUrKdpVPPAiOKfouFWl2VlCVpgpWg8KSeR7ex7GDzTLUWE3Sm9hUokHPqO317H5e9V8"
    "ehanwQVnbKddgDk1u/wq6PTpekjXLxqL59O2zaUiSlJ5V8z2qrfCbpFOo6mm7vGybO2UlS//AMxXZP8AWtqvH1rt1upUApACUZgA8Y/l8qvhHa"
    "hx72Zv1TbeHvSQQuZV7meKyzqezK0l9glD7CvFR8xzH0/QVtuuMLuhcPOFLcAlKT/H6x+Emsu1RkLeO0gx3q3J8URrhmaajpqXrNN6jyuOrI2x"
    "AMAT+Z4qLtXHLZ4kSnsRW4r+HNwvpe5a+0BFzZvJfbt1rkrZuG0KaIjA3YE9yYwRFZTq2mqbuFsutlt1tRSoKEEEdjWOUWuS98IcWN2zcICH3N"
    "hSkhKkpmczB/ke3FSrtypxhu5DgdeaAQUJQQSkD7xn8Pwqr2zTrDglMpPI9atWgrQrCyfDI2qJypHz9qvxZ5JUUSxJu2QWpvOuIIWlAR2Qg4+Z"
    "9T86h2mybkAnOf0q26xpZYcVHmTyCOCKgLq3UhwLSCk+wqqbk5XIuSSVIaypcKTzHFL2rClqASnM49B/Wnen2zbzqWiEpMwI7mpvTrQkBLDYUs"
    "9/Qd6nFOQtojZWot2w2PvkStXeKG7tnUNpeU0UNrnYTwoe3rUk2Eac4xdXFsm6bLyQllRIS9GSkxmOJjOR6inXWI1bxWhrD9ubtTe9y2aTBtJJ"
    "hpQAASoCCUCds7TCgpKZtKqLa4Ke6z4h2ASTzRrNa2XCysAqxkj7wp0kbFhQGPWiXjaXk70+UgzI7Gq9tAlwPbt8oZT4e4lJ+8qmitzmCv8A+H"
    "1pu1crUlTTioIEEE04s1LacBIgKiTE1JuwHVoygEKU2VJCeR/Can/8ZH/gn/Ak6XpSkC5+0G8NsPtiMRs8Tkt94imFq8yhZLpKQSQFDKFex9DT"
    "ZQKlKCQpD6JH/qA7H3qe1JAMXUBxud2ajLtAW2oEYODUrgknb5VdvQ0zumylRJHJg1TJC7FaW0pBKVDINOrFakGAacXbEmQMxmkG0wQR2qoUmW"
    "Kw1RewNvLMRE+o9DThboC9ySYGSJqBn8aWauFJASo4HGKbyMzSir4Jpu7KUlskkEYJNJKehJyew54pklwYwMeneuMkEA4GeaW6yG0jL/zXCiT3"
    "psBFPLxvc4duP50ihpRVBGahRfHsDZsKecCEJK1KMACplxtm3CLVhzeRl1Y4KvQewppbk26SlvClCFK9B6CpXpyy+0XXjLVtZZhSlETJ7ADv8q"
    "shG3SIT92TzVq0i1CniEtJSN5I4niPU+3zqodSOocuillkN9to5Hz96t3VXiNWSfESGe7bAVu2zypR/wBVUoXKhdKcEEp4MTVmVU9qIYYP7zD2"
    "Fqq2ZDq8Oqy2mMj/AHGr10XpV3dWQeaWwG1LIHiXTbfpOFKH9j51VLfUHCopUQSeCUzn0+VHvNTfW6VqDRUqCYaSAPkKliag7LZ43JUarYWex3"
    "wri4082qlnxfC1JoHaDMAbs/zqat27ZxtRau7dtC1phC7tsrAJM53ThIye5VWFI1J4Kna3/wD2xT3/ABl4QseCIAACWgK2x1aS7FP2O/U9P6Yh"
    "m36SQzqK7a4fktoaNy0tt1shYITCo9TnlRSeK8n9XWaVXrimpUEkiTyoA8/OpJzqS6I2lDR+bdRl5qzziyooak/7KozZY5EX4cDxu7K4pHm4o7"
    "aSKVdlThJ5JkxSlu0VKFZDTXBOdKtlCnHtsgNqn2kRP51pPSLTSLZk3KN6FMnIERn85qlabbG10cLUFBdwrakcSgc/nH4Gr/00nw2EpHhpBT59"
    "4mClMiPnP41v00aZkzrdEZXb37rw0FxKVr3FCjMRISCfkT9amND+zqZY3pUXkqUoyfKR/YpBi1W5dAIZQXAD3Eep/Onds2UJQpwIJTCjgYHpj9"
    "K0yRnq0TlwmG0HapP72UDaYiDFSOhp/ehQERGIqPdc8Nht1asRCB7kmCfeD9BUvoLe1G4jn15rBlfBJRpl10lwhAGBgd6tmnXKtpShZCTEj1qh"
    "WD+0gEweDVisboiEBUA5mshoTLPdkKt96SSSPWqjrDG7dFWNh4FopkERzUXqiN27sCeauxTpliZmvUVlKt4GPlxVdU1sSuBkcSK0LVrTelQ4+d"
    "UvUGPDdKVA57fyrt6bPao24slqiJMZGSkZqM1RuUyrPt6VOFtJBgBPpnNReoJBSrcMj2710ITIZZ1Eg0j9w+kkyURH/wASf6U3snCzdJWnsad7"
    "TteAEeSP/mFJF1s2qWfsyA6HNxek7iI+7ExHf1rVjn3O14dy/wC2r5s9LfBjU7DVtPZac2lTQAUlWZq56x0+wl9dzaNpQlWQAOK82fCzXndI1l"
    "olZDalAGvVuj3rN/pyHNySVJrz/Uo5NNl8yL4ZDqkcumm5wfDKJe2ZZcbJEAEHPczWCfEK2KNZccV/5izIjHNel+oHrdkqQ6kJA4VXnb4qeGdR"
    "c8MztdIEjPE1q6dNydnn9FHa2VBsBLZyR6COaQSkeJEA+tLpUCkCe1JOCJ2mIOcV2rOnGXocfMQkJCcdqKpKd2e/f0o6CITtncTBpN1JM+o5p9"
    "y1O+42eSo/dAEfnXNoCxJB+XrTlIlswkR696SSlaJUkwPlUrokopOwzQbbWNwUv1E8UnehCiotpgHgTxSjaVAgwQD3ijuJ8wEHPtQxySlGiGNm"
    "h1f7xsmJgcU2RpYKyQkKmrTZ2qFKBeG1JHNHurRpK4bBSPT1qp4oN20Zvsse5WlaTtQkKTJ9Pai/4eps/cABPFWJQaZb3OkJCsJHemLrqVkYKU"
    "8TyaTwxfoKWmiJaa4bUwpQSkfwkTNHfunblcrVCZiOIpENKKzsEg+vNLtMKyCT2manGKiSx4K7IbQZIByOTT/Sn/CuUrM4EYMRipC20DUlaM5r"
    "SdOuXNObc8Ny5DZLaFYwVfUfiPWoZ1RK4yEjsKlGafY048dcok9Q1ROVMYWeT3qvXpL6lKWJMVI2tjcXmGmzsScrOEj3Jo90mwsW1ISpN3dHG7"
    "IbR7j/AFfpQ+e5dPBPJHdLhFaeYG4AD6VyGIVEZFPFD95CefWl27Vaxug8Zqp44p2YliTYxt2yi4SomCJP4A1zivMJVFOVpLQcBB4iT8/+KZrI"
    "K5Bz3q7FLauDu9Pn5WLj1Y6tRmDFDcEh0ZBSBmgtfMZUMds0RxRKyZkTio6jLfAuralyxqPuwzjxaQoJMD3qPurpbogiQPU0a6ckwTP8qZOnEk"
    "mP1rFPK/Q4sp8UCConB5p0wmDKYPrTdrKgRTpA2BMKknsKzd+SurH1upIRKpJPb1rnnvTHagsmLi7uWra2aLj7ighCE8kngU2uFKQstLxBINSu"
    "idtIMkE4iaFDZVA7c0aE+tLoSIAGP515I82EbagxwPWlkswOCc/QUVR/hA2j0pRpSynHYUAGaG0wPWlAcGIIBpMblKpdlob+xPYn9aYgG0k5Pp"
    "xThlAAPFFAjPOKWb295yaGxCaWpMUCrdKiTOO0UsE+k/SjQCYKcfOgGhmtmAQMke3NC2gfhToNAKKleY0o2AVp2QmDPECmCQlbNHdC0wOQD3p+"
    "00iefpFAhJKvNkeopwgD7xgDnil3DsCEgGYKfYDiilatvb50J8yokAHE0CwUmDPtUqACQRE8xMihT8u9ByZjtmjpT6UgDIwQSkg0shJkn5Ymio"
    "dMwsyfXsKcsy4IhIM8+gpisUbeMAkx2inzT6SkAgEjPpFRyIEgjjvS+e5kxiDTQh+08gAHdwTgU4Nwpbe5BED8Z9KjmWiSnZlXFSKLRbjSUspK"
    "lAyVTAFPgaIbVrhxTiQ4pZSJPuO38qibl4vI2uAQOIMHFSurMJtU7SSogTP9/OoR9Q3KKp9Ip7q7BRBXtkVrVgGe80jp2mvLuUtpTvUklxKJMK"
    "2iSB7kCPwqX8VP8aZzkg8D5UDriQB4S4UO8/pR3ZJM0bo66tX9JtWLFsNt7ACnvu7/ADqVutZDZS2hlLjcEBrgkjEfjH4Vk+ia9caY+tLRBQvk"
    "dx8vQ0/v+onnkoQgxtkBRPmEn9ferItMluaLB1C+6VKJbAeI3AFUie6eeRjFZ9fvbXgdoBkyadr1HwwpLpWQTuMHlXr86itTdS6NySCYz71KU+"
    "KBPkedVdXXd7Y6Ppymw0u1tl26rtJPiPNlRIbUZgoSIxFVJQd1TUA244gXKlBJLziUBR4kqUQB8yc0GopKtrgMlJxQPz9oQ6mASnMVmcuS7faH"
    "NppW8HxEEiYJjipFnRHEALaKh7inej3CXAhLyZCRwMD8BVr01DZ8pAmOKkqKnOmVFy3XsCCk7uCIwqojUdK3oLiG0pV3G7n6VpGo6e2ptLg2CZ"
    "kVWdTt07VSZI71O0+5KOUoHhrtXd22Sk5Se9WXpB46prtnZhRU6++llCQACSox8pzUdqjAk7QZHNQS3nrN7xLaQ5MJI5BqMZ7HwXxlZq32huy+"
    "KbupdOLacb0q7FvYuoSHEqU1AU+lJkEKUCoDtuEHE07+Lmh6ZY6885pFpcWVq8d7TDqgraDxBHb0ByODkVlvSet3el6mw9aulDiF+VRyAfWO9a"
    "LfXn+JFNzdOrWeCpRySe5nucT9a04ayJ+5c5KijXNupD21KSUqMAR3pq4lTMkgweQe9b/8Cekentc1pS9ctVXTa0LQ00j7xWAFEzzxwByN0kRC"
    "ss+KFq2jqO7eZtPsrT6vEYZ/0pPYeuQRPtUZxoK+Gyh3KfMHW8kdv5Utbv8AiNiVKJ7Gcx6UW4SsSgfe4+VIp3NKCiIJOYqmxIkLN51pQ2biCI"
    "Uk8H2p+64PEDiSQAMe/pTBhZAk+WeZ4FOluFZCQAojgipxfA+BF5xJWspByZps4rckgn5UdxKwd0+bMikoUDkTVU2VtjdeUx3pqpEKOMU+Wgkk"
    "gfSk1N4zzVLZCUhFPAFBR0jaoEifnQL7kCKhZUwG3Ck8yKkGEhxsKSQRMHtUcEkmnWnyH0ggEHkHj/tU4joNeNbVgjIiitt4kcnmpY2yVCUwqD"
    "BE804tdFL7nlOxJ9c1Zs9ice3JG6dp7t26ROxlOVuEYHt860bp3RPslk3e3NuoMjNoweVq4Kz8v+3ep7obotnYzd3yd1mg7mmkgguH1I9/WpHq"
    "vZbW32pwwtSYS0pMBMYwO1bMWOMe5BpzMp61dUVOLcjetXb0Hf8AGapLQKlqPOasPUrzr761KKiCcVF6U0Fr80QFSZ+VZ58y4L4xrgMy0uFEDE"
    "ZNcG1LIAHv86kmWEElYwng/hQKZSh3acdzRtLdpHBlUmBOc0C0RjjHIqV8MJlI4pN1ne0UiAR6CntHtoiXUqAg5ps/7VIupCUkD60yUkqWSZio"
    "v2BDcNSvFWPpHQntT1BDKfI2AVuuK+622kSpZ9gPx4p50T0hqHUl4tmzDKVtteKrxXUoATISkEnupSkJHuoTAk1b9Wf0bSun06DoP/UOvbV6hq"
    "KklJeIylptJAKWwcmcqUATEAVZCH8zIN+hDvujU9XaQ0hSLduGmGzHkbHExiTyT3JJq5aQwwnYt0kELlW7GBGPbvVe6c091sG6W0UhflQVDtV7"
    "0TTXbh0JbZKkkgFxxIKR/wDD6/OteN7FukUZIuTpDez0wKUh15LiW1fc8MSXDPCfQZ5+fNPLphq0UV3gTLU+G1/Cj2J71rXSKOibDRVDV7+3av"
    "HEq8Z5aF+I2Ix4ZAInvPPaKwvqm9FxqbiWFlTCFnYT3HrFUvM5vsEcaiLh9+8vPGdlKCfIk+nyq7aA2sthIG4mBj5VWbnW9V6hubd3VblVw6wy"
    "lhs+GlMITwPKB6nNWPSnFNN4BAAyfeqZ9uSuXDJR5QbVxj0qS025BUAvPtUKt4LQe38661uilXIE+lUUR3qy7MXe1RHPFLXCw4gq7+npVbtbzC"
    "ZPP51JIujCkng0uxamNNRSN0QQrvVa1e3Cgoxkce1We7O7IBM/nULfpBSrtWvDlaZOOTayoXQKFEYVPpUTegqSqVTORFTOppUhyArByPSopW1K"
    "pUAYPB4NdrHktWE57kQbiDtdPA2xjvkUyKJc5n+dWHqK+Y1HUHrq30+009K0ABi33bBECRJJk/OoZKRuMg7vyrViycHY6HPbhr5gOXirJTW0gK"
    "Hm4/CtR6P+JFwzb2za1nbgAg8es1j2ogu3h2qBCcYNSOhsLS6lagcGax5MvnTlF9jnazqc558se6lS/L1PQOq9Up1ZhuFBSiORWS9byu9fkknx"
    "zycERVg0ElLQ8QcER7VC9bkKuHgEpSCpKuOJTWjSqMOELA0kVW2SlW7dIjt/KgcaPHeJ57VzK1hRAIKeDSjqCYEEK9TXRUi6MuRAKJOSZGBRFr"
    "BMlJzzQlcSDyO/rRFzgTn9KmmaIzDgnZtA8vI966SuEwZ/CuaSs9tqflTradgcIAkRIFOy6MxNKVOp2pBATmPWl27dZCVKPl4AjNFUpLSpKthH"
    "HrQJvFkbUHY3GScmndlm7cxy0hDKf3riWp+qj9KaXd2VqKWhsT3URKj/AEpq6pSlFRPqJ5milGyN6sikO/QTcG5ZBJ3UYNJ3gvQhAGaBxzYYHp"
    "gmkVKC1gqVA9+KdjQsXm0JIZyZyrtFJv3K3F7lqKjHNNHHOduBzSfiQCTP1oYt/PJbNH1XXrnRX9Bsr28GnuK8R62S6Q2TjKhx2HPoKZXTem6e"
    "v9++m9eH8DSv3Y9irv8ASom41Jbdki2ZPhtwCsDG9R9fWOPpUS7dyrKjSjGMeaO3hx4cUU5K2Tl7qj90nwioIaH3WmxCU/SoYvqcd559TRGXd3"
    "ehQkG4VsSOTANRyT4VGfqWbzIxSHdqkFQCs1sXwiuOimtIuUdQs6Z9pLyZcvkrITbwQsthMyv0FZEwkzhJFOXFrab3uJKWxn3V8qyZo+bHbdHN"
    "UNypBep/siLq4NmpardTqvCKwAopBMEgcc1XgUlUEn2pfUbtdw6pZASBhIHYVFOXKvugwPXvUpZlijyaZZY4opEn9rQ2dsSqiKcO3majW1TOKU"
    "3EI5rJ50sjtnOyZpZZXIO8ZNEyqCTQjIgzPpQpSSqIj2oaFQoyDIEU5bHeJ+dIo5OII4o6lAJCTIFJEkhQvbT94z602dXuVyaKTmizBk4FFWFW"
    "TSEGRx70s0lMETHzooJPb86UBIJScCvKnmwyUpCcEz86UCMAj5RSfoe1HDhCYBH4U0AoEgZIGOKUR5Qff2pHfiDmlEkmZoYg4XB28/SlBkCBB+"
    "dIwSZAo6TE7vkKQMVzxBjOJpRaMjPm70VsbkyPlHeuQQSYJ4piCyJySfel2QkLAJwMmkCIx3pZkeITAAAyZNK7GPbOFLCCJiTFK3CwUpSTxyab"
    "WylJO4K4xg8ihcUFLJCsA49TUkQ9RRRgbpye1EK5IAGPeiBXm3HFCPXPtPaiySFkwUkqz2oUkTJnGZpNSt0A7qEyRBJyZxQIcFEqAEQe4o6XSP"
    "KgcDk0S1CDuDoUDHlzRUqhRSDBHfjNMQ7BBUU9+PlS6goAKJ5xTJhe1U4MiKebvPKyVQPLTQmSFiZhCTEZUoDip62RDYKBAyDJ5qrJcUlYSkwJ"
    "BAqZav8Aw2AkBK4TBPp7miSJxfuR+upSh0mQpRHZPz/OqpegpcJWPMr6VYNWuFAQtQUST9Krl6VqUSrn50iLYweX5iATP6UwcXtBhWfSaVvXAF"
    "bEqJT6zUdcOgcGTQ5Eo8IJdXJSQpGFD8KTtrtanACuMT86aXDmc0myqFAg8VDcWJcEoq5Uow4dx9YpBbg2kSDSRJKZTz3Ec03Ic3KhJz7UOZFK"
    "wzytyVcGk20TEgmnLFm88YSPpUja6VcAypJHuO1Rsn2G9m4pIGYg1YdOvFj+Ik03tNIbGHFEes1M2OnspRhyakmQkhUXJUiSsgEcVEapkSTjtA"
    "qdU0wgAqEwYoi2rJwjcIPEVLcQSpmeag2orPPPMVXtRZX4xIEFI7eprYHNIsHmySUyKY3XTdktsEBI3KyY7Co3waISozTp5t21uXLtptJUy2VB"
    "Sk7g32mOJkgD3IqR0vUXt8J3Bfc4OPrV3/8ACFo5agIMKJk+nt/P8agdZ6buNPcb8BtTiSqSR/DHY/r/ANqthJos32X/AOGutN6dei7Fwsi5Sl"
    "pxppEuO/vEqShI5ytKZgE4juaqXXlw9rGtXt+tKG3FrI2pVuSkA9lD73z7zim+gM3hvG1qLbaLdXjJIVtUlQHZQg8kH6U91VXiFxxbQbIJO1KY"
    "CcxwBAGYrTvUkS8ylRR3bItqlefauSwEDx3IgAlI7mrCbNIQu5dA2JMxPPvHpUnr9p0mjp22v29XTdak4iFWLbK4SdxG5SsCABMAT5h2O6q2q5"
    "GnfYo9g29d+MpDSy2yN7qgCQ2kqABJ7CSBPqRUgtBatg+ywIQOVY57x/XFLJ1u5d01OnOp26U0pQS2kAT5irzERJycnOQMACCXaba8s1rtV2oc"
    "Z8hYCkypBA88q5ODJEniRyaimq4HaIlV4jeoSVbsGDRC6lXb6TSV3CVpCE7U85IJOTmgYBUYiqJSZBjnyqTMUktIKtqRSpSkAAGkyYXIn6VW2V"
    "CC28xGaL4JKopy0jeuKuL/AEBr9p0fZdWXOnKTpF8stsP70mVAkZAMidqonmKA7FJSySeKc2tu4l1KgIM4xU5b6ZMYMTUrZ6MVkDZn5VdCNi3U"
    "H0TSvtXm2mYBOMVoPSvSqXT52wSIIkTNOOjNCSENrIJG0p49v+1ar0/pCUpRtbSOMR9KulNR4ROLciN0rRltWaQgSUjJI/GB6f0qh/EXTXXQpx"
    "3crmCRwn0rfGrDayQQMCIHf+tZ78QLHfbLbCBOYgUseT4uS9Jeh5Y6gtilSyQI/SojT2ikbh/qNXzqrTCp14wAkZJ9KrNhahTaS2CYUe3vVsoc"
    "lqB+zbWpGCVRRHLdaXAQSe4qwPWJFu0SlXqoxgcU1Uwo7xEhJkiO1NwonwRgaIaJJBJ4pNSNrcRNPyhAJKU5NIBpahtHm/WoUBEXKSTjmltK0a"
    "7vCHGrdS0gxO3yz7mnf2eXfDSAVd/QVrfw16ft1WyU37aUqSha9qgYwCQCUiRJjHrEn0SV9ytkroHSF8j4bI01q+tLZs3CLt1QCi64txK21hJA"
    "EICEp8h5kkqT9ykLP4f6Xbak28zcOag2EIIbfaABXAmQFGRM+XtgGa0G1YaFq3ZIUcJSMqEgAYJ9z/Oivs+A+t1EIS2QhATmTnJ7djUmw4RXLf"
    "pm1ZdQt4EKTwlJwB2/ucT7UGsapa6Va+EwEqURA2fwDv8AWae6hqLaArYoqcIMrOZNUvVAp5akkHnPamrnyyuUq7Ebqer3F2rancPQE0zYbUVy"
    "cyc088JJnHmAgJAxS1qwUuArEnA2+tDKZT9EPtEYhQUAoCOasSNiWpMyRx+VR+mtK27iBHqOPpTt14pAQMRwahPngqlwhfxCUkJ49qLKUHcZke"
    "ppslxUQkgK5n60K1kJhXB/GobTO2SdteAKiI9M1IsXhEDdFVfxyhAACZAijNXu0glQK1HJIwKi4DjkouSLjekSv8KZ3apUZJAFRdtdkIiQM8nm"
    "lPtHiZ/hjk1FWmWeYiK1gpUUlICSCeOKrl4owT2qwaiStZ2qSB3zUBeiTtRJ94rrafJwQ8yyJdklYEzH8xSPAKpIAHNOFgpUQZOIBA96RuVlSc"
    "gQcEAVqjlqLZ09Dn8rBJ/UbWjBWFOKSD6/WrPpA8JBSUIWpQEGMj5VCWRQFwAoGfu1NNOBqSCB3M1ViqjjQ5k2WayeZLYcbUkjhUDuORVc6vWV"
    "3TsGQUNyfXAptp2qeE+WjlJWVJM/dNI9QOrcWpwnKkitWO4yNsMu3giPFQkiESoHmlw4XGioCCfvYqPDqUrmJ/lR2rgIUVRg8itUciL1lsWcQq"
    "TuO0HMChtmgtXISPU9qAvt7VKUeePaknbrYNrZUO4M1YshbHIPZbadJU4CIyB3pNd2pCVbcD+H1NN7d1BRuXBI4pO4caSScqngCpqZojlOQSpY"
    "3SZ5PelG9oBClTTRTy1EAnbHAo7fYERNT3lscnsOFuFDcIgE+mSKbpdJwox780d0ADHbvTZ5cEgd6kpFinyLSlSSTkcCmrqlTxIFILcIMAxSzR"
    "kgOEJxPzp2TU9wkuAkkzNMnl4B3QRT5xKiCEgn3ppc2bikhRSQDVWSdIjNjV243t/emMEmmhXJ3elGeQWydwAFNnTmRjtWb7Q5I1w1DlBX6Dtp"
    "2M74jipC32qVIVJJqDQVJUCRnk1ItXnhoT4CYXEFR7fKksu4JSeRImX3wwhO9QKuyAc/Wo69vXrhW9xe7sB2HtTQuKWre4o/WklLx7CozzJdiM"
    "8yjxELcLO/501gEzEAUtzk5FcgHcJis21zdsyNuTthUkHgYpSP+1ClInAxRkpEgATVsYUTUTkDMkRS6GyoyTxXIRuV92nASlKduJ9asUS6MLEV"
    "gDCZ+dIrJ78U4cVKYkYpq8tABUVAJB5pOJKUQqd26B3pQJO3gmmpumUjcVjInPMUW41BDWECT86h5mOCtsgpQirbLQkiAAM0qgqEAAD9aSSJGO"
    "/rSyMCDXlbo8wwSkRIAB5rgIPc95ijBQIwBQrXLeRieKEyIICQgTkmhbHmIniiJIjIMUoE4B4+lAxRtRQRkkCuBlWRgnmiBUjjFcFE+UelMQ4S"
    "rZKgTn3o7JyQImaboIOCIHPFKpKY5GTUXYkLKT5hEZrjmcY9PSiqUAnB4PHehBVtCfXsRTQw6CQCY+tHQZP8zik0SBtwonMA0JSdoMgme3NOhU"
    "LAq3RgzzFKJwIgfKkG1d3BiOIpy20pwpCUkkxAAn5UAkEkxPJpZMEAjamDx3p6xpN0tASGFqeXGxMZNEcsXmnvC2qU6PvJTmKYhvuSD7g+tcpR"
    "KuAadfYXy2t4tnankxxXfY3yFFKfIIKzGBQAmz53R4aII4E1IJtH0JKyOeMc0jbWy2CFOpKTOEkEEiOfzrYrF/SVfD2+W64qyvnrQsWrDgCSpG"
    "+SlASCopKtw3GAVFU/dkK6Gop+pja3PDk5EYgUDdyfD2IKkJIgmfypy9ZOLcUhCd6hgwaG30q4eO0gAH7yhwn/AJqXJGiGvrgkndmOB6ZqGu3i"
    "QQlRCSJOasWt6O+yAUtgzgBJkmM/pmoa50x9CwlYKCeT6f8AP9+sHYaVkE+ok+vYVHXSV71KgxVsds9PZbCSVbj95ZMlIqN1RNswsISJSswhE5"
    "VUGyaRXk2brx8tSNhobyyC4mAacB5llsAkAk4FAvX12pKE8j1qBMmrLQbRKApRyOZo1zZ2LCDhtX1qrXXUty4namQDzFRq9SuXlZURSsKLQpy0"
    "SoBsEGe1O2Lte0BOR71XdMQtRClKJq0Wlp/05ViIqaIyY3fu3iYERRWXXZBB/ClzZuKUEJBk1M6R03e3KfKg896AI1kuHlRM8iac27B3bxn0FX"
    "TT+inFRvBHrirDY9FtJAltR9zQ2FGaotX3FwAQCe1PmNNfcUBBMdzxWpW/TLbY/wAtIHuKUXpDLaTKQB7UrJKJnzGlOhM7TgYg/nTK/sEra2uJ"
    "8qhGO9aBdMNo8oTioLVAy2YIG89u9CkSqimuaYEpKkoQPLtEdv7k5qqawXLJSnlkBbatu7kH2g8j2q+3+oWlkhZecAJ8v41m3V941eNqUlSUJm"
    "G0zx7n+/8Ame6hW2VfVdafuC4kOrAUR3EwPf8AsVDO3S1uwHVYnPNDeJUjMxPNMkqyTUHJssXA8duVvNoZBOxIGIAkif0k55/k5sHiyMJSeeUg"
    "k4/Id6jWyJknj86XQ6pQKREkRRuBvgeeRZJVkqyTTiUBpARjPmEfhTNhwNIkCXPUj85o29RyeaVkRZR/Gk+8TQJVuMH6VyMqxSEO7VMuJj8KtV"
    "heXjtk3ZLuX12qDuQ0VnYk+oTwPnVd01ncQo/jVu0S18RSCOYED096lFFcnRL6NpyXRkc444q36LooVsJT5Z/GmmjWqDsbRHlysx2q7aO0kIQU"
    "iAeCauvaiqPxMmendNCfDlA2n29KvukWyW0JG3MY9Kr2jpSlKTtiIzVotdiUCcQOxqps2RVIsFlc2aNPLToCTBC0xJVPoazXrO2C98qCQRgz2q"
    "5OlKUEpIBOOapnWClvJLLHJMCBzThwy2DPOnxGWDcqtrbCB94jvVJYU7bHalMgGeY71o/X+nNWlytBc3uDLhBAAPoPX+/aqEu2UXCY2it755Rb"
    "FpgKv7pzCluE/wDrrmXnSouwlxREStM0du1Ur1IFLhkyEgVHkbkhH7Q6SGwAPSExQ7nFLAKBB7AU/ZtkjKomJo7bRUSQk7fWKbshvF+l7K2F54"
    "jqZdBlKNswf9RPGK1fptdsltLbKSVgEEkAb/U+sf09qoOhsKbQE+Gkb1c8k1dbcGytVFCtji0jeoj7o5A9s05JVRXvtllev7ewaX5UuLjhI4Pv"
    "6VW3NYulgpccIQV7imeT7/nRbaw1PU0LRY2Nzdpa+8LdkuFM9ztBiaRvtN1PTgk6hpl7ahydvjsKRvjkCRntxUUkuCMpBg54oClCArInH/agbs"
    "Q+suBMJHMfxU4sbYuISpwgT2/v6VMsWrYbSkCEp7D1qLnXYT5RVHrNe8hSQhI4TEGhtrRKnpWYQOZqcvbUrc3AY7/yolrao8UEjCTxyCaPM4K2"
    "1Y4TapLAS2NqfSImmF4hKTGw7ozzipwknCcHsMAVGX+QpPOZ4wKpT5ISZEnyKIOCRIzR2yVCFEA9vWaKoZj73oT+dEJAIyRGRBq6rKZJBb5Pg+"
    "XcCo5PommSnNhmODPFOrptZPhmN2DKVAzj1FMXZC/PJPvTrgpHTd0pawCSEdu1KuXx2pQI2/6R6dpqMKykAABIFJqeOTOAOR2qPA6JJ+6SlMJV"
    "5iZieKjrpZIVET3ooWkwTiTxMmk7hQIhOCfyqcZ0Ohkt0IKlSOJ+dM7p5Tq0pTCSDyKVeUFFQBEA01Wf4gr6TUlke2i1SezaPbXaFyMmMk0+Ss"
    "BkiJJGZ4qNt1doj3oz7pUgpUqExGDV8MtIoVpjVCx4hJVOeR3NOLu4DlvClkKCdue9Rq3IWRAiiKcKiBJIq1ZnRoSbYJG4wJpLeEqlJzRllYTK"
    "TB4FM1qgmIn1p+bRcmKuulWCY+tAXDs2kimpcGYIoviHsMe9WLOWKQ7S8UnyyAPQ1xf3HcTu9qaBfBkRRkqJJzA9atjnZNSY5Q5KpT6/hTlt3v"
    "OexqNQsg4JFKhcHPpitEM5djlyPlvfLimryt2FHP8AeK5TySngnHPvSSleYAwQc81eshpTYoygrXMGfepa2sklI3Tu96aWn3kiDIzUzbqSFjgg"
    "9qbyUXwD29g3sJWmR2NMtUZbQle0Axx3ipVT6C34ZkAcgGoy+JWgpgwTzVW5suklXBUdRbHiER71GOog+Y/IVYdSZAUD7ZJqFuUK3FQisjW1sp"
    "g9r5G6UiPMT9KOie0YoAnIBJoUggYPtUd7fYbm5dgxWVCBQpEyNsmgAgj2o+TP51OML7iUQdpWBxPpRQkzmlED1GaUbROTmtCiWqFiYTOAKUSg"
    "flQlxtpW0nzHgDmmGoakGVFLe2Bz6/Ko5MsMSuTJSlDGrZJt7UnP5HiknrlCUlCMmoM6zMpQmSrie39/37Rl6875lF1RKuYNYMvU8cV8HJnya+"
    "EV8JO3urNWqdxKVK7Caq9/qt1dOk7tqZkIBwKQeWVqlSiT7miIaCiZMDk1ys+tyZuLpHOy6ueTh9h0xcLWCEgwMz6ml0uuqIBMRx3pohxCUwmA"
    "BRU3cq8pwOazrLL3KHkZq7akpERMiloEZBzTNsE8T/KnaCFYECBOTzSaMzOBIBFAF+aTAigWraVAGTPY0QSSaEhoWSqVR2pdBkEHE96bJBA4il"
    "mlAKBwYyQakIMUqSRH0FcnCpmBzRd5Jkk+woyZgk0AKJkkpmO0mipT5ik/KlEbNhkgHtiaK6VJUCiBjPtQgFmyAYnzfLvSrSTuSVmJNMC8sqBK"
    "jzyaXLu8gbgM0xD5QRshHmAMY/nSZIn0HpSaRAwTThpG47DiczSEAgZ5mfWrX0aNPtXkvX5SVLIUQYlKR3+tVlbZQABkDvRPFWhQI7c+9A6PSX"
    "SzGjahZOOMstNkpG1RUACTOPc4z8qr+q6FZ6fePuF1hzG5S05J9vofesu0XqzUNOt1ItnpfVAQokkNAAzA9T/KpCy6kdJUm+cKm5K1SJK1e/tP"
    "98UUS3IsNxrGn2/7txjdBkIKfzz+tPba/wBJcQyyWm0uKV+7ZQZSDPeMfl3rMtW1PxbkvAq3q5JFMWrt1DhKXCFKxuHJoojbNOcOjWt2pan0vP"
    "rMlSoATPp6DFKM6rppURaBJLmQQIn1Jn+dZkHlglSyZJySeTRvtziEwHSDERPtRQWzRnr6zZYCEltIGEpECfcz/M5zUHrPUbTSRb2gSmI3LSAQ"
    "B3Aqmv3iyFSsqHrPNMHbnaTuhQjOaaQOT7FhueoXEW+xraiY2xnPc/WoHUdadUsA+fYOSZk/zqJubkbiQSBwBUZcPKJMKgUpSGkOb7UXXCSSM1"
    "E3V24p3xNx3nv3o61Eimzg5MfWqrsmlQUvOqkFZoW0Ff3jntREAkxUnaMSgT9aEMjnGcTj8KPbMSsfrUr9l829QOKG0YhclHln0ooaJTQbaFpU"
    "pG+P4auljpxuEhKElIPaOKYaBp+zwlODgDHcVfdLbt20BSMnvPap9kQcbY10jplG9KnEYirxo+lW7YEpAA7UxtX0IQlQUkk9h2p+zdGPao2TSo"
    "sdu1btpEJTSwUgK+6I9qrv+IttJ8y5xxUNqfWNrbK2+OEq4p2SRdn3m0iVKCfnUPq95bWiULuXUIU6drSZyo+wrM9U+KOksNPuvlb5aADTYx4q"
    "/wCQHef++V6z1/q2tao7fKuFJdCSkuJJCWEcbU/OcnvntMpsLNj6n6tsLFZt21eM8RO1JBA+Z/H8PrWZ9Rdc+ECGkhT8kKXPlT22pH9/TtQ9Y6"
    "iXcNi3tU+C0BE8qV7moBTqlnKjSsVk1quuXmoveI86QJkIBx/yajLu8ccA3LO0HCaJ4SghJUoJB/3U1uQreQpUke9IEBcvF3nAHApASaHIMGhV"
    "gCmSOH3uTSra9o8pg9z60h6UsgxQIco3LGZxRzgRRWiAmBiK5xUGBSInAwYNObeRkJps2dx+VP7VG5YEQB6UICX0VBUrzZnn5Vc9CaVtCwSlsm"
    "I4JqraOglQCR5PfvV40lsJbSgqBJEk7eOKtgUzLNpIKNqiCTPA71c9OjyJJAAGfaqhpTobWhauw7DNWWyeB7duJqUhY+GXTTX0ttCD2wOZzUtb"
    "3m4hKSd35VTLW4C0xP0qWtLoABKDkgT7VA1plqDpUPv49aiNeWi2tHFJEurG1JIGOc/nS9k7+6nJmOe4phrILhlQEA+UehoRNGT9VaQq7fdVtW"
    "ZJIkzJ9apN5opRCZJPpt5NbXqVq3tKQkFRyoxVY1eyKWl+GlKVRG6OB7fgK2Qy+jDdRmp01PO4TGBGPrR0aeEDeqZ4JqwXFnsc8MIJVPAxilE2"
    "qERO5SuCSP0q6iEpv0K8LNSgZSEp9xS7dqlBAjcamlWilrCtsJHAAo7VvKSEtggmCo8ilRFybELBkbkOODCTgk8mnrzpejdIAOABilU2atid5S"
    "EE8/SYFWX4cdOtax1C2h1sOW9snxnwrhYBACPqSJHpuolOMVbCmzRvhzpKdH6dtmEea4uQLh87YO5QEJ9fKIGe8nvWe9c6wrX+oFPtAm2a/dW4"
    "BMFAOVfXn5QMxWmdcai5oegO3DS1JvLhXgsEcpJBJXzOADkTkprJbdC0gFRJMZJrFjbbc2SfC4BsGvOE5IHc9qi+rusrbQVptbZhF5dkStJWQh"
    "v/ANUZJ9pH51OsjZO0gj1rI/iWxdNdSPXLyP3dwEqbWOCAkD8cV6rwnoNNrtf5ep5STaXu+P8Atnb8O6XBqNU45+aVpe74/wDR858SeoJB+y6e"
    "UT93wTx6TumrL0b1nb63dps37By2uzlIZlbah35yn6yKqmh9TdPJ0tFhq2hhRSgJL7SEKKvcg7TP/wAX4VeOgbfpgouXenXluOLgOJdw6hPbEY"
    "BxxImBPFem8QaXS4dLkUtE4tfdlGq+ra7fRr5Hb6tpsCwTf2emuzVV9XXK+jREdedc3fTmriwt9OtH0loOFbpWDJJxgj0qsn4n3qudC04//G7/"
    "APtUb4xsFXU6TH/4dP6mo/p3U9DsdLFtqHTwvHwtR8bekEg8DIPFdDpPSdDLpOHN9lWSbXPZP622UafpUZaaGRYlJtL2/wAkvpXXtxqGoW9m5o"
    "1k0l5wIK0Lc3JkxIlRFWl5ITk+b3FQGg33T+oaghu00AWjqAXA4VJMR6QBmp/UXk2tm7dOQptpPiFJMBUdp9Tx8zXj/EGCL10MODB5TpLbadtv"
    "jscDq2kf2mGCGPa3XHHLb47ED1H1qrRrtOnN6XZ3RQ2Cpbu5KklWYG0icEZOfwoNG1xnWrZb/wBmatXW1BK2kKJBBGFDcSexn0j3qh3TdzqF64"
    "86S486orUfUnJqQ6ScVZ6s2lSwht7905JAEHiSeAFBJ+le013hbRLprxYorzoxTv1bX600ej1HhyD0zxQj8aXf1bX60WvVNQFhbuXamEvhsCG1"
    "kgKnGSIPftUCeuQfL/4d08//ANZ7/wDbqU6pSf8ADX2lpKVSElJEEEKGDVY0HT0XGpBlaUEqB2ha0oBPzUQOJ71w/C2i0WTp2fPqcKyOLde/CT"
    "pHK6JoMebR5M08e7a36W+EnRKNdaWq3EoutAabbnKra4WFj5byoH8Kk3H2XkNu2zhcYdRvQtQgkTEEdiCCPp6RUD1TpbFqWAg24eVO5tl0ObRi"
    "CSkkCc4mcZAxKugqbbYatnVKSkvEqKU5AO0TP0NS670rQ5ulw12mwvFNtLb2u3VV/VP2J9Q6TDJolqcePY7XHZ8uqr+v0JC+vNO0xlC77dcvqA"
    "Ui0bVtMdlLV/CIyABJ9hBMarq24OGtE0lLQ4SWVqj6lUmoy5S5d37tw6ACtRUQBgew9hTjYylKQlAIH8RGf+K0avD0jw3gxwzYfNyS73/Xv2Xs"
    "aNRpdH0fHCOaG6T/AG3z/QmLDVtM1RQYXbI0u6P3FpdJYUfQ7pKJ9ZI9YGQR/Uk6ctQuNObuslBbeUtG0g5+6QZ7fjUJ4SRJgD3oblS7hXnUVG"
    "DJP0rly/0XV9T060a4k/ijTrt8/X3rgy/Z+m6jW4Vpudz5Vcdvn6/TgkLrU7a+tiWdKt7FSVCVNOOK3Ag4O5R9O1JW2pW9iFKf05m9KoCQ44tI"
    "T/8ApIpHSkWP7xu/uLhhBgpUyylwyOxBUn15ntxQ6q1pvhpFjc3b6ifMX2EtAD2hap/L611Mvhx/65Fxw/7fj6fd+t9zoZOgTfUVKOL+F+Fdvb"
    "6i95qVvdsIdZ01iyCN24NurUF8c7iY+nrQv6zpiVFKul7EgGP/AGm4/wD26jnQlqyRJGVK/QU1sT9ov/DWV7dizlZyQknv8qyTn0zR9ay6XLgU"
    "oycFH/8Am0r/ADszzx6TT9TnpsmO9zgl2pWlf9yYGsaSrH/hax//AMm4/wD26bapeWj7TZttKYsCg5LbriwoH13qPEdvWmlwhCLN5aVEKSBEGP"
    "4hTSwQ7eXbdvuWrcfNJJ2gcq9gBJPsKt8T/wCm6N/Y8GnrJJJpr05/6/qWdbwaXTf7aGP45JNNV7/9EyzdWFhaocudLZv1vytJceWkJSDGNihk"
    "kK59B60S6ftb+0Xc2Ont2KrePFbbcWtKkEwFeYkiFEA5zuGMGkNVP2q4W+QlCAIShJJCEAQEicwAAPXFF01tTVwP3gQhYKFq27vKoQcd8E13Ze"
    "GNJ/p3kqK85Ru/W+/5Xx9Da/D8Vh8pR+Ku/wA/0vgIw6pWAASTgetSzq9O0j93fWy77UB95jxNrLJ/0qKcqV6gERxMyBH2lu5a6uWHlqbeYK1B"
    "TagfOkEpIIwRIGR24pD7OQFuFM7cn2zH86874a6Zps2LJq9ZzCHp9Fbv6exy+k9OWXFPUZV8Mb/orZJHqXG1XT+jlr/T4Kx/826frQqXp2pMOP"
    "WLS7K5bSVqtSorQtIyShRyCBkhU4Bz2pKws9KftVOXmpKtXArbtFsXCRAzIP5UWxsNLXvD2teDmE7LVapHryIrtTxaPqGjlPHpJRf8rS7+3y+v"
    "9DZ5GPUYt0cTV9uO4Nu+UxCvapFm64BPyHpUFcJDF042y94qEKIQ4ExvT2VHaRmKMhxaThU+teHtp7WcZJxdMt9gkXVwlIcSNxjcpUD6mrV1t0"
    "Te9M6WxfXV7pl1bvwWnLa7SuZyYGCY7kCMjNZmNQeb8jS/N3MYFA9fXNwR4zqlJHA7U3GTkqfBen7B78tnyjknn1qIuE+ciKcPFW7dOT+VIuoU"
    "sAk0ShuFttjLZKie9GCI7QacpbggkGjeF5swDRHCSWMQQ1KSTzQhsdiB8+1FuLtlkGZImAB3qMutXSBtQRvPPcCoZNRixd2Rnlx4+7JG6fatmw"
    "pahJ4E5Jpg/qqm9xSkFcYSeEj+tR6mrh9f2hw7ExgnEf0ppchLSgkqKjyfSuTqOoZHzHhGDNrJ/wAvCFlXNwrerepSlxJJ7e1Ny4kjKpptdXhW"
    "mDAA7DvTNy4gc81yZ5JS7swyk5d2Orh/aohOPU01fulcBWT+VNnX8EelIbicwaq5IpWOfFUBzSTjxAgKInmk1JdEApI3cU4Tpl4qCWVpSe5FWR"
    "hJ9kTUGxBdwSI4T+tAl8z6DvTq80xy1SPFwsjgiKjFKAVANKScXTE41wbiyJTHPc0qDHOPlUay8oAEqx6058cRtGCOSTVnczi2/avHHua5Dkme"
    "KbvPJK5BkDGKELEQRjFAx6jzjkmOTwKOqAkCKa27xSqEggeh70qCFKJJ/OnQg4WP7ND4hMAZmkVYxOfnR2wYpgOEOEYP0odxwqRFJQSCBBMUUr"
    "WBtmY4FJAHWUlchWOQJ5p1btnlRJJ/Kme8EDIOZpdlZ3pGfpTESAII2jvSzJKApRkRGBTZvyAKJmOa7xVKMAkCYpBQ6LgLfmxPvSLiwI4k0m8r"
    "bCgrHcTTNbqok8/KgGOysoPlUQaEvuGNyiofjTJTsgknAEcc0kt4kDMUxWh64+XT5iAkegoviApCgoiOKZ+IPDiT7miB0CJJNAckgp0pTKlqk9"
    "poFPqkE8d6Ym4EEiJH50mq6UQPNMcCgdMeuXBKSJIj3phdXAgqJgCkXXu+feKZvFZPePeotjSoNcvznjGKYrdknMVziXFEk0RDJUc+tQbJrgO2"
    "vORQrSVTA5HFOWLcRO7MzTtppvEiaQDC2tFrVJH0qyaVpi1oG5Bk96JYtNlYgVbdJaAQkQKkkD4I3/BUhIj0ojOmll4FCfMDIJGBVluCltMTio"
    "925YQfvpmc02ERxZueDtIORyT3p+LtxKgrxNo9uKq6tYb8UhQCUdjH5mq9q/VpSlxi1dSADClxJPb8KjdEqRqCuqLSzR5jvWSAlIOVH+Q9/akr"
    "74gWLLRAUvfEpCRIJ9Pb+/UA4fc6++4sqdUpWMe596j3NRccG7eEkGQR29IpWBqGufEC583iOBsSdoTkx+k+1UfUeprm63qWZCzxMk+k/wB/8V"
    "lx8rVJP0oqVEmYpNgOXrh15RK1GD2miFR2wOBRUgQQaOE4z2pAEIAHuaAARNKn3zSbhIBjk0UAmsxRMrVzk96BRNJKWRjin2BIFY2qKZkA81xJ"
    "I9qJNAVdqLJUG70dHNJpEj1pRIPc0IBwg4/QVyzJxRUHHz70s2jeaCIa3Hsak9PbKiBB20jaW6ljeUnZMT6mpmwtFYURG7ipJEWyV0hspUlIgn"
    "9Kt2lDw2gTlR9agNLt1oA2jPvU/ZoKSM7oEk1dFUUSZP2G5QB4BMyTzU/ZqOwLVEehNVuydWmD+AjAqUtX4RJjPYHip7bRF2nZY7R4A7sTHapO"
    "zfK30pIkR+FVZu83LCUAZ59BUtZubGwkHE88kmq3GjTjnZb2r1DTRO+JOJ5plcXQI8RwqknHeof7TtgqlQFIu3e9QIgE8CczSotciQee3/OOKi"
    "tSlaYA8ozNKB8CZ5PNR96+HsJiBUorki5cEXcttoJ2pAk5gZPrTUoWqBsAjEmnjnlBAUI+VILhROcdq2R7Dg7VBVIhQJIMCOeKdNtgo3bpJUBB"
    "9Pb8aRQCVSdpPf3p40UNt5MkYj0pSdEnSFr1LKLW2t20AuI8RalDP3o8v0CR+NbN8H+nmdO6YTeumbnUIdVHAQJ2AfQkz/u9qybpSxRq/UFtb3"
    "Vy0yzu3vOOuhACBkiSeTwPn862bqLqTTdC6beesruzW8hsNWrTDiFbVRCfKDhI5+Qj0rJmbdRQ1Ezn4pawdW6oXYNHbaWBLKY/iVPnV+Ij5JB7"
    "mq43ABG3Hr60gyjcrcQT6kn+dO0hMCBzVsY0qJONguQUSmqN1z1Xo+m3relXWnJ1MAbrhO4J8KYgAlJ80ZxxjM8XuUhJiKq/U/R2ka26XnUKtb"
    "kjLrIHmP8AuHB/Kuz0LLocOqU9cm416ej9+Kf5GzQPDjy7sy4KhfJ+G93pj1zb3r9o+EEoaG8KKowNpSoc+hj3FVzoC7umeq9NVbKUFquUIMf6"
    "VGFfkTVqPwqUpw7NZaCO25kz+tW7o/orSunXvtSVqvLwYS8tMBAjO1Ofx/Sve5fEPSdJo8uPDmnlck6UrdWq7tLj8zvrqOHDjkozcrXZ3/n0KT"
    "8anyOrEwf/AMMj9VUw6cd6WXpiTqlz4V1uIUFF3icRsQREe881detOlbfqDVU36r5bBDQb2eFuGCczI9arq+gLZH/8zXzB/wCn/wD+qy6HrvTH"
    "0zFpM2WcJRXLjaf5r0JYOp4fs0MUsjjXtaf5oc6VcdLsXjf+HXra7hwhtKf32dxA/iQB+dNviRq5t7RnS20KS46PFdWZG5M+VI9RIkz3A96PY9"
    "IMWF9b3Yv1OeC4lwJ8CAqDMTuNF6h6d/xLUXb641A7lwEoFvAQkCAMK/7896x6fWdJxdUhqXlnOMV3lbe709OyXP1Mj1WkhrY6h5G6Xd23f4+y"
    "KXpOovWN4i7Sy08UzCHSraZEfwkH86bPXLhfU4QBuJMDgVoOn2ben2CbNsJXB3KUpIyT+PtUbrektX6kqlLTiDBUESFD8RXax+NNH9rbniqL43"
    "d20rriv88WXR8RYvOdxpdt3vXbiv3YheXf2vpdN4Xd6zCF+oWkiZ9SQQZ/3eoNV6wbdvLnwkLCcSSo4FTTWmqYsrmyTdAtP7CQWohSTIP3vQkR"
    "7+wpOx04Wb5cS+F42n93H5yaw6fxB0/p+LVLTTdzblD4X3aXH4P+hTh6tg00M3kz5k3JcPu1+pEPF23fLbnKTBzU9ctJYQy4wsqZcTvZcKfvie"
    "49QQQR2II7UhqNq1ckLB2LHKtsz+YpNlb9tZqsy8lxgr8QILeUriJBkkSIkDmEzwI5/Xeu6Tq3T8b3OOWPNU6b7P8AVP07FfUeq4tfpY3Nqcea"
    "5q/329hl47tpdpeSAVNqCgFDcDB7g8iphtrRbpP2lGsW1m2fMth1twuNf7UwCFjsDI94qIuDu+/APpFMzAP3Un6kfyrRk6x0Xrenx/6k3DJH1S"
    "fPv2T4fzXBoy9R0HU8cftb2yX1/GqT4ZPDWtOSTZjR2Li1SIS6Spt9R/17gSAT/pIIA9Tmou8cZFy4q2DiWTuLaXCCoJkQCRgn3gfIU1Kwk4Iz"
    "I4pJx1UyNuPUEzXPzdV6Pj6jp56THthjfMqdv8P8vlmWev0MNXilgjUY93Xf8P8AL5FwpXhKcC9sEDge/r8qAOLWD5ioD2H8hTfx1KbUghJBIO"
    "EkH9T60mLpaCYCM+oJ/Q1ozeK4vrcc0MsvI445r7vt9S6XXH9vUlkfle3Ndvb6jy6X/wBM0VHAUr//AFpHTHJ1AEYHhuf/AEGmlzdqebSlYQAk"
    "kjaCJmPc+lJMXard7xUAKO1QgjGQR/OuF1Lqmn1HW/tmN/w90X29Eo3x+DObrdZiy9T+0Rfw3F39Ev0JB9xX2J8Scgf/AFCjaS4m2sbi42q8V0"
    "+C2oHCU8r95ykekFVRy7xxxtaFJbhQAO0EHmfX2pRzUH1NMs7GQhhGxA2H1JJJnJJJP5cAV6HV9b6XquuY9ZOT8uEfZ/eTdf3v8DoZtfps2vhn"
    "cuIr2fe3+tj+0f2vJW4y2+gGS24TtV7GCD+Boz9wS6paG0NIJkNtztSPQSSY+ZqFeeU6oKUEggRgUpburbwkIhXqMfyrqx8caJ63nF8Pbf6137"
    "V2v5myPX8azfd47bvl9K9/mWJalvMs37apUkeA7OeB5fYSnA/9BotlctM3YF22p23V5XUpMEpPcHiRyJxIFNNOuX0JdbSWvDdTtWCj0IIIk4OO"
    "fQkdzSqvDIyZNZtN17p+DVZsauWHLz27N8NV7P5EcPVsOLNkhd458v5N8Pj2ZKq0zTgy48z1Fbm3iUNC3X9oUY4KSnaMxnfEcScVHJbS2C4rCR"
    "TZNxsna0kx/vP6RRXH3Xo3mE9kjArXDrug6bp5Y9HOU2+yd0vzS4Onj6potJg24pOb9E7pfnXH0B3Fa1LMeYzjgUaCe1AkSB2pw2kkQYMZrxUb"
    "k7fdnmFcnb9QqRJBKTSuwkUoEDtz6Us0gwJE1pjA0QxjVTcCYyaBLYI5GDzT1bYVk4qB1rW27Q+CxtU4Dmnly48Ed02WZHDDHdMfXBaaTuWoAd"
    "h3NQ+saslI8JmfTd9aiV3a1kvOLUt5zj2FJhvw1B24EAmYmuJqepynFqHBy8+vbVR4F2rd+7WNxUlHyiab37bFs7EYH5mlLvWyidrSYPHaf+Kg"
    "bu9ceUXHF7ln34+Vc3Lkht+HlmKc4OPHcd3eqOOqDQISkcAcD51H3N5ghJk9z60zdcMkzk0pb2jrqPEKVkHCQBJUfQVmuWRlVOYkXjmSTQsIeu"
    "HAhAk/pUlpPT9/qNwpDbKkISYUpQgJ+fpV16b6ft7QeOohbSc7lCAuO/sBmt+j6Xm1MlSpP1Oho+mZtTKKiuH6/wB/yKxpPStzcJ+0XQKWphCB"
    "95Z/kPepyx6RCXw7dNoT5sIBwkT6RmrifBDQV5dgHlMSBVW1vqYJcXb2JC1gEeKTge4r0k+l6Hp8VPPK/ku7PS5ekaHp0VPUTv2S7sWudE01N+"
    "u4dclLXm2A8Y5Pp2x/YZatrlnbtbLa1bW8kQhXAH1/vvUFd6u8q3+ytOKKCdyie6u5/v0qJcWNsLVImY964+q6rCNx08VG+5xNT1SCuOngop9/"
    "V/mJatdO3j6lDE8q9f6VFlBSqCM1ILWD8qauKSVYya4MpOTtnF3Ns01FwqCAYpVNxgDJ/nUQLiRtTEU5Zc7qIqakVNIlUKgTSrS5J5IqNbeE4/"
    "WlQ9gAYH600yO0kg8EnHalmnQTO6PWoxpUiT9KUDkYmRTCiSS4jIJCh8qdslC29wTk+gqGSsfKKf2q/wB3kx6CgByrBJzFIrWZGY7UotYUjKpA"
    "7ikkwQTNMjdCzaZImCf1p0ygJVmJ4pK3gAE09ZbBTvjNIEggMGTk0YLnBxXOCBgTPpSUuKMBM/lS7g2HfWlQ8xgAYpk89gAnt2pVxDigUgAHvI"
    "pL7K4sg8x2qXYO4ipwFIMwe4FIl4zjFPjYkjKaIbRKZwKLHSGS3FkdyKCVEelOHW2Uk5iKbLcbT6ZpWSSOBUCCDkCOKEhMgg/OabO3CfkKaPXa"
    "U8KPvUdwUTTSUERg+9c400OYqAGoKSYnFH/xIHk0nIaQ/uUJmU01IO47abr1BBxOKKb5vkVGyVEgyTOVUul1KD5jUOrUW8wYpq9qJyAqflQBcL"
    "K8bSQdwqftNZZS0vcsIgTzzWZMXqgrmTTs3bhRlYz71JMjLkuGp9RrIO1zmq3e6y46T5jJqHeuVkkTzSXiTyeaVgkObzUXi2WEEpTJKjMk1Drc"
    "UTn86cricGmy0mSBzSGvYT3FRmaCTHNFJyRXE4igdBuRzSjXOeKTSZE0dvKs8UAOm0gmaUAikUniAYpQnigADgUkoSO4I9aXME4FJukkewpCGZ"
    "BUYAnvTdUpUQRmnK1QSpKoMU2cJUoknJNDJIJPvQpBJrkpJOKWbTHGTQkM5CI+dLtokyeKMygd/pTq3YKiAAc0xNhWWdyuM9qe2tsXCENpJkwo"
    "jvStsx5gO3c+tWPp6xD9w22lIyakkQstfw+6MY1FtC9RKlMASUIEZ9Aa0q6+F9lqbtsvTTb6awnyuKK1KB+mYj25n2yTpmxNnZNtgRirMq6cYt"
    "glCyPX3qfYS5KV1t0Enpnw0I1axv0qwkWxJUkequw5xk1WEM+H5U49fWtC1ZxT1uvxY+tUq6bSHiQSIOcVZFNohJKwtuviCZkTTwK5UlWe8Dio"
    "9KyFSP1pdo7k8iauiDhZKMOBASIE9sVKtPbWzuWFKjtUA2spIVMxnIpwHxkqVMA05Qsik48EmLtRwpYzgD1BmieOlCzKsjg8VEO3CiR5og4ntR"
    "UPFLgzKh2OZqSxFsYyrkmvtICZJIUQYB5pF14RKVHPNRxeUpW4mO0RRvEJkA49KksRNY2+44cUIkBR+tJgnbMEx6mihW5GScGjhMqBV92rFGjR"
    "DEwUZUQkE4pygQBuJyPSitIG6QMd6cgeh2yMiKHGzQsKAA2oBBEnImitlahuJVtFHRBG2BE8elKoSDIxJ4pLGWrBYtbJTtCj6elOVDMyCCKbiN"
    "sDgZ5o5UcZiPQxNS8omtOKg5O2gCQVhJB9aRDm1Se+c0tbkrdBAH/FHlD8kcsWm4yRjtFJ3SVtjYIKjzHIFSrICLeQDjEVF6k5sJBwT3qKx2Re"
    "Iibox90biPao5wFSiBPHpTy8eBkDnuTTB5xI8qRnvNWRxAsPAi6dqIBx7imL5IWZV9KcKf2kZ/PmmLi/OTk1csdGfLj9AioOe/6UwvUEqkSrup"
    "R/SnL64zJ3UwuFyqBCR6moziZ54uBu+qOSYOfnTVxY3eYEilH1SCOZpmsnk/SapcCKx0gr7nlx37U1ccKRxk+tKqBElQJNM7hXeTVcoiaoTdMm"
    "T65NN1rAwKB1yMd/0pBxUDB559aokiFMFS4wqaTUoxRSZk+lF3gJiqw2sEnE8Cm7yhGaOtzBxFNnCfpUGgZxMmTigJnvFEnIrifcRRQULssrcU"
    "kISVKUYSBkk04vbJ+xuXba6bLT7Ky24hXKVAwR+NSHReur0DX7LVEsouEWzgUthZhLyOFtq/2qSSkjuCR3qS+JHVDfVvVN5ryNLtdMFztP2e3H"
    "kSQkJntkxJ9STU4koohLpjTm7G2Xb3rj92sr8dss7UNgHy7VEyqRk4Ee9NEjzUUScxSzSZ4GatSstSHFuVJEdqVWtREDv3orbcJxk9zR0pgYE+"
    "ta4RaL4wCoSfcmnCGCYmB3oGkSqJp42kggAkitmOJphCwrTMGf5U6bt0xuJxzFS1wlVrpjFm5b2ii5D6XkQpwA42kg+3B4pipSUJlaoSBW/FCu"
    "Wb8eL3BYYTB4j1qY6fa6ecuHWdf1VWnN+CVNPIQVysEEJMZEjcJ9Yqnazr7bCC0yQSe81WLvUbm7wVGKx6zqEMScIdyrU67HiTjDlkv1VrC1XC"
    "rO1UlDcQvaZ57T+VQzFul1ha1ZMQM8+tNHVJRKlHim72pOrQGkmGk8J9feuDk1Mss3LJycXJqJZZbpjpZbbAKVBSvyApnfXSnT97FNFXCiNvb3"
    "pF9wkYmsrkZwlw4YMmAPfNNUha1EIBMelArepyDxU3parO3bSpxKFdyFfxek+g/v5SxxUnTZOEU3TEtK0N+6dR4gICsx3irrY6Lb2dsFPrQlQ/"
    "i/0J7JT7+/NRjXUTTSSENpB9UpA3n0+X/P1j9S1t191LhcIgGEjO2u3p8mj0sW/vS/f7/dnY0+XSaeLbW5+nyLup2ytLJLDCUN26EwQfugd5HJ"
    "P9mqxqnUBuXC22st2iTG0Y3Rxx24qAuNVuHmk2/iKLQMxOJpsTNGu61kzrbDhfL+30Ja/rmXULbHhey4/D6Elf6xd3KS34iwgwIJ7DgVFLWQDJ"
    "iea5a9s00ddzuUa4s8s8juTs4ssk5u5MUU76YpFa5yaTKyTNH8FxSZg8Tx+dVpN9hKLY3ecUT5cCgbadcy2gqA9KltD0K51W8bbT5Wln757gcw"
    "O5rV9L6e0+zbbUbVkuNp2p8g8o/v9TXf6P4d1HU7lH4Yr1Z6Ho/h7UdTtw4ivVlAQ7HOPlTlDqiBwPSe1RQcgilEu+5rgHnWiXQ8OAr6+tLtug"
    "qBUQAKhkvZ9KXbdPrRZGiZTcTgcd6UQ5iZ7VFtu/OlkvGMVJMVEm04ZlRPyp0h5aiPMRUOh0zzTtpwwMdqaYUSyXVERPzpZtRHvUe08YmKcsOk"
    "wPf1qSaI0TOmsm4WAB+dW/Senbi7bBGKrmgqS3EiZPNXrS9abtWxJAgdqdiSaAZ6OWMrz603uem0sCY71Ot9WWpTBMfWm17rls+g7VAEilZJoq"
    "eoWjbRJAFQtw6GyQABU/q1xbq3EqFU7Vr5lEwRUWxpCr16oggGQKYXF0vJmPrUHeauEqlJio57WFqHM0rHVE1dXsTKs1HO3ufvVDv361qnimqn"
    "1KPNRsdE2q9gyTNNH7wSc1HeKr1oi1kzmgdDpy7UeDNJqul+pptPvmiLVHakA5VcrJ5oBcOH+I003QeaMk9+1ADsOrOZNHbO5QyZpunil2BKhF"
    "MPQkbVB7j605cOIBxSTHE0Dy4+dBEIoie9Fk9qKVj1rkkRM5pisPyKKpIIJzijDNASCn2pUOxo4mDJmku9LOTJJpMigkmcnilEcA0mBSiB6UAx"
    "whRA5o6TJpAKj51yVZIGaQqHAIj3orxhERQtEY7nvRHlAyKYDR6BgZpJQSe0UqoZNclBjIoGJoGPQUu2nvGKFKQRxNLstkxPftSBsFhslQHf3q"
    "RYQARExSLLYIAAk1IWze2CfrUkiHccWzWc8mr98PNOD98kmMVTbNvctISJk1rnw9sC1bhxSIJHNWJepF88F6tWg2kegomoLlSU+9cp/wAJk5im"
    "Rf8AEdJ59CaaRJ+wlqhLVsoggiKpl04C4szzVl6keKbcQSPWqY89CzuAPrVseERr1Fkqg4yDSzCtqc8nmmiVAEY57zS6FjcRPHFXwROKQ8D24H"
    "iKKt5RwDOKQDhnyxk/hRwAAOY4xWiMS6MUKFYKSBAH6UUEZIPb1os9xFKthUEAflViiWwg3wHRKSIBNOElRiBBBpNrlRIPtNOceVQAGKew1Q04"
    "UAj504aHdUwTikJCY2qmeZFLMEggkSZwKksdmiGnrgdpKM4Anj2oQZjBAHqKSwFZETSiFCQQoqHzqSxF8dOHCdqgqDntS4JwUiJxApJd4640ht"
    "a5QjgQPzPeJMTxNGZMjckmflMVYsL7lywNcixcIgCI4xRd8zj6zRFBW4jYYFFUogiBk+varFhLVgFQCVbhnvmn9hKAo7u/FRaHxO04T60uzcEG"
    "NhEGUopvADwMn1Pk24IBKzx2/Gq7qb/mKSStU5INLP6lsSWwvcowCU4HyqFuH/PjJnvUY4X3ZH7P6sLcubZzPtTJxRVntRnTmScdqbPL2jHPap"
    "eWRliE7hSkmO5FNFLEcmTSj5P3/XvTS4dSlGBJnmjYZZYLdsQfcggBWYM+1MrhzzREnmlHlyJAyO1MnFFIJ5M5NQnDgzZoKwq1GSfXFEUMnk/S"
    "iKVvMkxPtQJdKSZUCn9azuBmcfQI8mDuIqMuTB9/SOKkrh4EcZqJuTEzVORUitx5GziuwPzputXpR3MnuBSSgQSKzTRBoIST3oivSSaMowQM0R"
    "Qkg1TQq4E1nHvRVEFMd/WhXzFFIkUnEra5CyAeKARPOaNtKjRkpAg8fKlQ0jkA9qVSCD5iYoEpBijwSqpIsjEECT79qcMpMD9aKhGInmnLDcjg"
    "1oxwsujG2OGUlSZwPl3pVLUmE5H6ULLcJiDTphsbTKoV6V0McLNUINiKGhAIOadW6Dg8dhPeuDYEyQPWTxUVrGrtWqfDQvcrua2XDDHdM0/Djj"
    "ukTF1fMWjRDhzEhPpVT1fWnbpfhMEhM4ANQ2p6o5cuE7jHzppbXyWnN3JFcbVdTlke2PCMOo18snwx4Q/Vbr3b3iT86QffS0SlPBpvd6kt5RM8"
    "0yWtSzOa5MpW+DnSYa6eU57j07U1G6c0orIilWm+Ce1IhYRLRMelHLQFO228SRHpSdyUnIwBRQ7I9xCSvcBFAqI5oHnRuIScCm/iDeBNA0LbiO"
    "9FW5mkHXk9jSPikmaLHQ+C+5MUp4nlmmTJWtRiTT2ytbi7dDbDalGeQMCnGLl2Q1BsRdXIJikfCeecCEoJJ7AVfen+i3Fp8a/+8pI2I/0z3P0/"
    "D9Jhrpi38Vtm0aCWkmXHTkq+fz/uO/e03hzWZoKbjV+nr+/7Hf03hzW5YKex89l6/l/f2Kf0v0+p9ZW4x4pPk8w8rYI+8f5etWZ7pNFzcNhDaU"
    "sIACgBt8QxmY7Vc2LVplhLCQdiQByc470ofKISI+Ve60XhDBjxqOZ37nvdD4Iwwxrz5X71/b99yL0fS7fS2djKfOcKUe4HAqQCVDn8KMoyqSK5"
    "J5k8cV63Bp8engseNUl6HsdNpcOmxrFiVRXYw8Kk0dKj70k0gnvThto96/PB+ckHQTS7apAoqGjApZDZ5imAdtwinDalTmk0NGl20ECkKhVs5p"
    "00rg803CTzSqDBHemA+acUIFPrQ5kjNR9qguKHNS1uyQAYxUrFRLWNxtAE8U9VfgESZHcTFV25vkMJInNRF5rIE5ilY6Lbquq2xu3V2yFsMkyh"
    "BXuKR6T3qOd18tjyrnFU251dRmFTUc/fOLJgkTRYUW2/6iWuf3pHtVfvdUW4o5/OohbyicqNJ+JSsBw48paiSo0kV+9Ilc96IVikAuVzXBZ9qQ"
    "C5AFKpFAByv0oCucCk1mkwozQA5CsUm4RRUqkc0RZoCgQeKVbpAGjpVQhtDpJpxb5zOaZNrxzS7a4IoES4VCJ7AU2edyYNIePAzSa1knGBTsVC"
    "3icUdCj+NNQrtGacNT3OaAaHQPlmk3DB5oCYjNJrWJiaCKs4qk0ETxRfnQjGaZIEgd6UaQpaglKSpR4AEk0lPvTqwv7qwU6u0uHWFutLZWptRS"
    "VIWIUkx2IJBHcE0gEorh96iKWTxXIMUB2HSUmMUVYMe9AhR4mhiVSRQRsIw0FvobU4lsKUAVqmEj1MAmPkDS983aIuXE2TrztuD5FuthC1D3SF"
    "KA/E0VMbSO9clB74oJWFab83EmnbTZOAJPegZamnSE9hgdzQKw7CAnjmnbIjk0i0iSKeMomO+amkJk105aqfu0ACcia2zQW/Bsm0FMYrOugLIh"
    "YeUnBIrUGVoRblRwAKsa4IwXNjXXbpLaA2lQ3H3olqsKSN+KrOtXvj6kfMIBinllfLAAncJ4q5Y+CSVuyfdT08q1vk607eod+zzZqt4KfEzhQP"
    "bj86zW+cSHVQRAxz3qV16+3qiZjEzVauHStWashjLNtj9p4CINLh4JUSQOYIqJbJ3gGfxp2wQT945/CtMIE1jfoSLSysk8DseKX5H94pk24kK2"
    "xPeZp0laSJn61oUDXDEOm0iZ5A/KlxtzyJ9aaoUBG0T9aXSREmfaamoG7DioUTPfj0pTfwOBSSTJ5wO1GHufxq6OM3Qw8CyRnvPIpy2kFQJMe4"
    "pqylSlH2yaesJIIV/CPX1q2OM0wxIBxG0ye/FABIEetdduEq2zIA/CkmlkKAn5VfHGaIYeB0yolJSoGJp9YpZUo+IvYkDBPH86j2VDBJg0spUD"
    "duxxUnC0W+RaLIu50BFvdN21rcOOKb/dv3C5KVQJASBA5UJO7+GNvIrjzgJSlIISDz+tN3XCBAUdoxiil793GYilDFtCGnUQ63dyh5QAOKTcfU"
    "kmVAk+lN1u5PBHrSKnO8yfWrNhOWNDh1/sCfnSDq8SJNJKckzFEWsDJVmk4FU4ArWDxz86ZvujdBMqPJo7y4SYnOaZqgGYMnNR2FTxAPL3j72P"
    "ambqiv5DtSyzI2zikHAQIz75qDgZ54lQ2dUBxzUe6onylQj1p6+ADzk9qYvYmMjuajKHBzcsOeRutUny8UTdmCTHpR1DOOf0oVNYng1llBmWeM"
    "avL5AmmDxySRNPbpEHHYZpk8I/5rNlxtEHCkNj70mqllpzj9KJt9qzOBVsEdvvRVj15pz4Zoqm/Uc1F4yLgM1onmaDaQO+Kd+FPYzXeDODUfLZ"
    "HyxoAfSjhAI9aWLSUmTRFPMtTJ+lJwS7htSBSgmlEN9yYpq5qLSBKcGmjmrK7fpUN8Ii3xRNpSlJ8xEUum5ZbH3x9aqar+4WcHFJm4eJkmhatR"
    "7IPPS7IuK9SYQJKpPzpuddaTJgY/OqspayMqpFSgME0n1DJ6C+1S9CY1LX3nQpLZIB9Kgrhx51RUskz60RboCvWk3LiazZc88ruTKZ5ZT7sBYI"
    "OTQBKeZoqngTMim7j+cVQyCQ7G2ilQFNfGMUVbxNJIKHW8TThhQkTzUUlapk/SndstSuJjuakPaSLroA2pz61FX9wpSikGAMYp06l3adoOcTSd"
    "ro+oX7wbtWCs/wAR4Sn5mrIYp5HtirZPHhnN1FWyLW4YjikgSTA5q4/+CrhvY14nj3KoLhSIbaGeTyfb5HHpNaT0ZZhQU4lbrQJyrHiHPp/D9a"
    "6mHoOtyy27P3++/wCp18HQtblmoqD/AH+nr7du5QLLTLi7WlLYlSzCRPNPtN6cvb+9Fs0jCf8AMXylPzrWNL0CzsGT4TY8Vf3ld/lntUhaWlva"
    "N7Wm0IHolMCvU6PwROW155V7/oes0XgbLLa88qXqv8fr/kqTHRLCbRppkAeaXHSqSr6R61ZNI0a1sUBLaAIHA4+f9/1qRgyPSu4wJivYaTw/ot"
    "NNThDlHstH4Z0GlmskYW17grgjaQCKeaauxaYvPtbK3HVW+2124Sl3emVKgjARvjnO2RE0ziaEV2JQUkd/y0wSKA/OhJxRFVIslSOPp+dFMfWj"
    "c8RRVJplb5Mjas/9tOE20YgVLi2HMRR024jIr85UfmoiUsdopZtn2qS+zj0NGDH+2nQUMAzHFGDUc0/Fuo/wGlEWLy8pbP4UUFEbtANLMMqcWA"
    "kVJtaHfOxtZUfpU/ovTF0CFOsKSflRQqI/S7DyAlNL3+21YPY1aH9PFnbkrTtgc1n/AFXfgKUkHimNEHrF9KlZqvvXClK5NBf3JUs5mmO7NRAc"
    "lZ9aKtZikt/pFFKvegVMUKzNAVGkt1dNFjoOVTQTRJrppAKpOaXQvFNAc0YLIoBiy1dqTB96IVTXD86AQoVUUkUBNEJoAOFebBpRJpvPejoOcm"
    "KAFwYNHDhnBpupYxEke9cFfKadiHQVGZoyXM5MU13+tGSs80AO0qHrSqHJ4JimIXJicUuhY4HFAD3eIkUmpcmkd1cFTRYlwKzijAyKG0YduVlt"
    "hG9SUKWRMQlKSpR/AGirSptW1QKT6EZppkgScc1wNBGJJ+QrpinYkHBnmaEHuKTBk0ZJz+lAhdvNLpgCKQbiRP4VI2unXT7Snmrd1TaCAtSUEh"
    "GFKz6YSo/JJ9DSICKBNKtt5k0ZbSmlFJBBBgz2oRj396YxRPtxThAEUg0NxwadJHJBECnFAKtDgDipXRbbx7tCYxOai2JKorQug9FU4UvqRKSK"
    "tirZFl36W09DFqgADjiKcdTXqbO0O1cKPanrLItrcqSfuprPur9TVcXRTuMDEVOKt2SiqE2H9y1uLOSZFLOXoShRC9vqKhm7jYkCMRmm97dpDc"
    "AxNaIosURxfXviLJBERTTxt3J79qjVPycE/jR0OKJ+8RV8UXRRKNLGMiZpdtcicQOYqNbUeZNLNqECScVqgjRDGS7RHKFYPY08ZnCZ8tRdsokS"
    "DgGnjDu2Iif0FalA6GHFaskkFKQJMUuHElBUonPAqODsxuJ4zSviAZn86sjCjo48bQ9C8wBSqJOQaYpdggn86dW6gpaAO5q1RNUMZKWjKlR5SS"
    "fWnrzexJSREUSzWhM+vrQ3zkt+cjYMAdz/AH/KpJcmiMKdDF9QE8FPEmm++e3yojzhUZJyeB7UlvIHpVq4LlGiRbWQgK3d/wAKEuTBJhI9uaYt"
    "qV68VK2Gj31ylLqk+G2T95VNtLlk38K5GrixA25nsKO2y+tQSkEqUQAPWantO6ffLyf3O8rEtgwY9yKt3TnR62pXdJbUomcYn+54HtVGTUwgjN"
    "l1MMaM+udDumbVy4VBbb+8oH3wPUn6VDPtqbUNyVCRiRXohrRrFDKZZbXsIKQsSEqHB45qj9d9KruX3rplxK3nCIAnAmBP09PTjNVYddGcqZnw"
    "6+M5bZGSrWT703WopMmpXWdIu9Ng3ICST90ZIxP9/I1BPrJyfoDW+NS5RuSUuUKrfAB9+KaOrKieTRFKAkz9KIpc4ntTohKKQCnIk8iiqX+7BJ"
    "ntRFn3pu4oiINVuNmecaQW4V5oCpFNFglWO3Y0s4STzmk9p2ketRcTm5IWxEYVI7UupaIzGaApMyR86Rd5gcVW4cGaWOhtdiTz/wAUxdT7U9fx"
    "HBMU3KSeRNZsmO+CtwGik5iDxQpbJjmKcpbBz+tOWgwjKyD7Vn8lLmRVKCXLGXgKA+6fwpNxIH3ogetOr6+aQNrYk/zqAvHrh5W1IIrHmzY4cL"
    "lmWeaEe3I8duGW0kyCaj3tT52jPam7tu6kS4og03SWUTuMkVz8mpl2XBknnk+xzl0+4ogTFIbHXF5UaK9dtoVim7t/MkGszm33ZVubHimUAeZW"
    "aL+7ANMPtalcmaSeuT60rEPlPoScRTdy5E81FvXKiYBpuXie9RHtJn7WI5pJ66B4NRfiKnmuKlHvQFDl1/PNI+MTgc0VDS3FBKQSTVq6b6Ufuo"
    "cdTCfU1fg0+TPLbBWzRg0080lGCtlYHikYBP0pRu1uHD5UKmtTY6b05ltAKCsgSTT630u0QFeGwgHsYmK9Jh8Kaqf3uD02Dwhrcn3lRlLOk3jj"
    "iWgghSvWpqy6UuX1oT4KvMPKVAgH3P8Af/OlWtrbMJPhNIA5OJJ+ZNLlKCkjvNdnS+DF3yyO3pPAsq3Zp/gjN2Okn7tPlBQkT4cpiePMf6f96s"
    "Gh9G27DwNyVKbSc8Df8vQVaU4MCP60cHvMYrsabwjo4SUp8nZ0vgrR45KWRuXy7EYnpzTEEpU0p0TIU4f0ipBi1t2GktsMttpHG1IFKFRrj869"
    "BpOmabS84oJM9Jo+kaPR84YJP39QuxATsCBt7+9GiYkxXJEUKdpFblFI6EYL0RxEDE1x9aNXEVIntOHE0YNlQ9qKJ4qTs7+2t9Pdtl6bbXDjn3"
    "XXFLBQYUJEEZBUCP4cZCsRGcnFcKyM5SiuFZGqTBjvQCjOEUURU0TRx44olH5FF7nv7UClyAkUMVw9q6aBKiFb0e4cICWVH6U+teldSfwi3Wfb"
    "bXqBrofTLJP7xloR7UDllotpwEgivzrR+aaPPFn8PNVegqt1J+YqwaZ8Kn3I8UlP0rYDq2nW5hKUH6UcdQWxHkQn8KKQ6KHpnwmt0EFyVD5VZ9"
    "P+GumNBO+3R9RU03raT90xTtnV0Yl0CPWnwAyY6I0hgD902I/2im2r6Tp9oydqU49qlrnXLZtEuOgj2qi9Y9W6YlhwIuk744mgDN/idqbLCltN"
    "QAPSsJ6hvi46oz3q4fEHWPHfWQ5Mk96zK8eLjhJNQbEJrWVGTQUSaEH1qIB6AmizQTQAYk0E0E100xAk+lBNATQE+lABya4Gk5o6T2oAOKGaAU"
    "CjSGDNEUaAqohVTEw4VQg0lNCFRQArNGmBM0iFSaGaAFd0ZmjhQjFIA0okgJmkAoFZpVCsc03nM0o2fahAOkq7UYKkUinIowVFMRJ6JqL+l3ov"
    "LcNlwNrQA42lYhSSk4UCJg4PIMEEEA0jc3Dty+p95ZW4syonvTRKj9KUBxQMVSqDg1xNJg0M/jQFhwc0KTntSU9qMkyYp2A7ZJBGczWnfDb4n6"
    "t0Rod7puh6dpHi3Vw2+7ev2viPjYpKkoBJ2hMpn7sgkkEGCMuQYAApw05iKCHZkncOpccJAAByYpMQczikEKnvSqTJzTHQ4SqIHpSyTMGmoOcU"
    "q0SVAZ5qaFRO9P2iru8QlKZE5rdumtNatrJsBJSdves0+Hdgncl5Y59a1hFy3b2ZcWoDamas9CSiRnWOpJsbPwwoBR7VlN3dl65Uo8zUp1trRv"
    "bxRCvIJFVdp3JUcn1q6KpFiiSDlxjg0wvnwpQA4oXHhBJqMfc3OGDIq6PJZBDlCye89qdsqg/PvUa0rIM07ZX5s1qxxNUIepIoVOMfOl21czmm"
    "rJwCSKcIUCI3D0rbigaYQ5HbC1EgSQBwKfNKCBu5+lRbcg959achwAZNa1Cjo4I0iRD2JmYo4ViTTFCzEmYo/jEnmPYdqmkdGER+l0+vy9qf2j"
    "srECI5NQrT0Dmn9o/5xkJjn5VOjTFIs1s8hDc7hPc02u3lrG48DimSX0jKhgdvWiFx+5JKRgcngU0i3gVt3GQtRuCpSNv3UgSfaTx86PaMu3bq"
    "UNIKieAPnRtO0i5uMhJQOxUPve9XrQbC101CR5VKI8yicioTyKPYqyZowXHcjtN6ZdS8jxkeItXp91Hz9avFtpSAwltI2togxHJ9aaJ1Ozs7cv"
    "OKAkkJSMk03PUrY3OLhtk+VIGVE4rHJ5MhjlLJlLXaNW9sAvaCoZ3GKMrWmkueA2sb8kzkgVneqdTeKvayTIHBmBUKrXF229wPrBWCCEnn+5NJ"
    "aNy5kRWiclcjVH+oElfhtEFSRxP0/Goy51hraSVAnlSie9ZWrV3XVZWUD0CuB/WkLnWlrb8BpxW1A5q6OiSLI6FLsW3qO6tb64CXCFbf4RVB1i"
    "0Wbxzw42A4JxS/21QHlWQrmSaTNwlaZVnOa1whsVI1Y8bgiDcBBIIikVHJkwaf3qUqVvComo50kemavXJfVhCZ70VSdxoe9AZmBUXErlBMSUgn"
    "59poW21ExFKjMU5YbJPeo0yh6dWM1slI3CDnNNnm/MDU28yEoJJ+ftVe1jUre2SRuST7VXOUYK5My6iGPHHdJ0IOjbkiKZXF2y0MkGou81R24G"
    "1sETRmdNc+zm4vXQ0IBShZhSge49RiuTm6gm9uJHByaxXtxgu6g44vaymnNjZ3VwvcswI78Uy/xKxs/KhKVqHBppc9TObFJaxNcvNmTd5JX9DB"
    "lyW/idk1fi2tDLiwSPeq9qOtMoUQ2BUHqOqOO5Wskn3qFffUtXNYJZefhMvrwTt7rJdBzUY5fKVOajluRyaTU7jFVNt9woeOXClTmkw6Timm/H"
    "vR21etIlQ+aWY5oHFSM0khZFEdXTsjQVxQBpJShRVEqNGbbUtUASTQiaQZBp9ZWT9ysJQkmTFP9F0C4ulBRQdvNaToGjWtigbmUlaRgn1rr9O6"
    "Rm1k6SpHV6b0nNrsijBce5F9M9KNMtoeuxK+dtWkoS2nYlEAdhxXFW7+XpQFR7fhX0jpvScWjjUVz7n1LpXQ8OhjwufcNAUgAkBU8UKEx2AFCg"
    "SrkRHpRwO5rvRgejjEO2DHtR4A+fvXAiISa4Ann8a1JJLg0JAAUaJzQxkGhHyqSRKgIrooZoFGDipdg4R0ZzFClIBkVyc0OQeKY0g0cV0UOeaC"
    "gsOANdXTXUAgK7EV1cRTIncUHrXDJrooEAJ70CyBxQqEUQjvQyD4PTnUOpuHfCjWZdT6rdIUpKXCPXNMuqfiTYNlaWXApXuay/qD4gl9SiVA/W"
    "vztZ+bC03muLSolb59803R1mm1P+dx71k2p9T+KolC1A/OoG51t9ZPmNR3CN0uPic60khtxJx3qD1H4rXhmLgpP+01i7188s5Wfxpup9ajlRpb"
    "gs06++JeqOkhF24R6FRqu6l1ZfXk+I5+dVNKz60bdSsQ5u7114kqWTTIqk1y1UnNIBUUak0mlBxQFgExQT71yjBokmaADyK4miTQA96BCnaTRV"
    "GBRdxoFEmmAIImlUEUgKOkxSGLbqTWqgKqIo+tAAkzQE4ou6goAMFetDNEowNAww4rgc0Ej1oUmDmgVCiRNHANC3xR9tABU0qiiAQaMMUAKpIo"
    "2SaSBmjhUUxUKjAod3pRC5gCeOKHtM0BQoDQFUGTRQoDk0CvNmgGDuzR0qjFIyQJmjoP0oEOEqzg04aUdwE0zQeKcoVBipIKHyVUqlVNG1SKMF"
    "81JDHe+pTQrZVzdoABIBzUKyolQFXXpK32bXIyfWpRQ6L30+z9maSlMjHalOqtbUza+AFZiOaTYvEW1qpa4HlxVF6g1M3D6jPer4vgmkNr25K3"
    "SZkzQIcATUchze7yaczAFTTsmkDcukJieaahWaJdOSqJoiFZAg1dAvhGx40czTtlRx60waXBk/hTptUmJrbjVGmEaH7ao+vvThpcxHY0xSozzN"
    "KpdAM1rgzXBIkkuYwZo6HcCmCXRGeO1ClzzT39a1RkbINIkw9POJPelUzMEzUdbuSoyalNPt3LhwJbQpSjgACrLRsxzDpP4U/sWnHFeQDBifSp"
    "TTembt/CW1lSTC1ASEn0/v8A7zTWno05AQUDckckcVVLOlwiT1CXC7jGw0ta0hT6VJT7pgkVMFFu0gKUEhCakHOstKtdBOlf4e2tYJU5cKALhJ"
    "TG0Y4mDkmIH+kE5/qGtvXDhKykJH3UA8VCLnkfKohGWTI+eC4jVra1CQSVLIwmc0gOoUC4S67vDaT/AJSFQpeexzHzjtVF/wARKSSogqP3U/1p"
    "qb1alypUye3arliRYsSLodaefcU88uEg4SOB7Ug5qa1r8QmNoO0HgCqwi6BT97yjvPNA7dEpgemB6Vaoo0R4JxepwFKUoxP4/Smq7xazvWrngE"
    "8VC+Id25RJri8pSgVqIjirEkXRJV28UobQYB5pLxpVExHpUfvJPNKIVIMnA4qaRYqH6XiCNpIg04ZIW4EyBJGScVGhY4xilUuEGQantsmoJk/1"
    "hZaZYOW1vYXwvHRbpVdKQZQh0zKUnuAIz6zVYcTMdzS63dx7miESABShBpVYQxNKrsQ2RNdt7nFLHHNNbq9YtwfFcA7wackoq2E4xgt0nSFm0G"
    "ZIgU5VeWtogKccTMcVUdQ6hW6vwLJsk/6u9IbHlbX7x0pScwTXK1PUYR4x8/P0ODrOrwhccKt+5K69rjt1LVoCKqN605vJulweSJp1e67a2S1B"
    "gBRHFU/VNYduXVLUsncfWvPanVeZzJ2/6HltRqJ5nc3bJZ3VWLfyoAJFRd7rT76yPEVAEATxUK++VTnNdZKbNwjxyoN7hu25Me1c95G+DLbHS3"
    "1klSiTSC7kmrN8RU9EJvbdzoZ/WVWTjCS6zqiGw6y7wpIUgwsdwYHMVUSHFJ2xgmagIK66VU3Wo8CnaLRSsmlkWiAc0BaRGhC1dqMLZw9ql0tN"
    "o4FcpaAKBbiMTZriTNCLfac07cuE03W4VGgasKUxSSwd3FObdh15YShJJNWjQekLm8WFujYjuTir8GmyZ5bYKzRh0+TNLbBWys6bplxduhLbZM"
    "n0q96B0ZsKXLpMDkjvVo0rRbTTkpKG5UB94ipBSicbp+te06V4ZXE8/wCR7jpHhPdU9Tx8hgxaM2/3WkpgACP5/jTlMmZ4ihKScnvz86EcRFe0"
    "02khgjtgj3ui0OLSw240FTHHr3o4RGDQpSQBijgwOc1tjH3OjGPucjyxApQDPNFSQeOTRjAUc8c1fHgtj2B258tKgA0mF+tHSr0q2NFsaFDB5F"
    "HbSgghSikewmaSmea5KpNSbLbQLiR6UQpzS0giiEU0KcUFCaOBRZrpimJUgyqKa6ZrjQht2d7UNF+VdJNMjYNdQV0xQKw0ChigSZHFCSBxSLF2"
    "sKo0mecUdR7UQiSYoKZ8mKX+vXV0ola+ajl3Li/vKNNQaEGvznZ+aRffPJoqjzRAa4mkBxPvXUWa6mIODQ7qTmupAGJoKCa6c0wFE80pNJI5o5"
    "NIYVZohNcs0QmgKDbq6aLNdNAUG3GgJ9aLNCTQMEGjA0QGhoAEmgmuoJoEdXV01wNFgd3oaKDNDRYBpoyYpOhFADxtXYUqDIimSVkcUsleMUwF"
    "Sa5Jmkt00YGaQCs0YHOaSnPpRgaYCkiuSozRK6aAFCfWuKp70mSa6aAFQe80ZOZpEH8KVbOaEKhVBgxSyDTYczSyKkgHSV4oyVSaRB9KlNCsXL"
    "y5ShIwTUkOh7oOnruHgSk7RV+02yLLYIGBT3pzQ0NMJBbg/KnGvqa062UARuI4q1IkkQOv6gW0eCFAxVPunypRk5pbVLwuOKVPeopbu9UTmpIs"
    "SH9rKkzThTu1JmkbNTYb2q5obxaA0dp5q2KJJDRxze4SDSzZ9KZIVkkU5bmJrTBcmnGOkn1pdC4M/lTMKo6VkGZzWuLNESQDkRRw7mmIcyBNCp"
    "2MDtVsXRfGh/4uex+tcl6Cc570wD2JJE1yXJVjCfX1q1SLoslmbgyFSABVp0DXV2SAopBO3agHtPJ/7+tUVD4ChjA4inDd44pRyP6Vapp8MvjO"
    "j0b0xr+nrtG7PeldyESvbj5/3/WBVOstSSq4W6F8yUgK4Hris10vWV2c+CuCYByRMU5u9ZXctuLfVMjyiq4YlGdkYRjGdi11fKW6pR+6MJA/Wm"
    "ZvVAzieajnLpSlSTzwKQL4OJPvWxSSL1kZIl8lZUTKjzmii4WDhUn1qM8aCc59QaMl0iB3PNTUyamyXRcn1jHrTplRcSSmfnNRdkneoFRx8+am"
    "GCk+RAEDmKmzXithXMCZ+QpIlRXTi4Ag5ppJmJqUTTEWTPrSiFRxSaMilEgHmrEXxVi6F+g+dHK/Sm6Zn1HtRxiroxNMIL1FEqoHHghO5RATzk"
    "1HajqtpZsqW64CoDCQapGs9R3N2opbWUo7AVi1nUsOlVd37HP6h1jBo1S5l7Fr1jqO3tEqS0sOOfPAql3+p3F48p1xwwfeoxTuCpxck0xfu+Qk"
    "15LW9Uy6p8ukeH1/Vc+sl8T49i0WmsMWNuopQFPHue1Reo65cXAhThj0moBb61cE0UBaxGawy1E5R23wYZZZOO30FLu6KpE880yWsninHgyZND"
    "4SR2qmytDNKVKNOre2UcnFLNISO1O0gJGKdCchIWyRkmg2pHAFKOuADkU0U8AaBDkAxxSDq9is81Z+jNU6JtLe4PVOiavqbpI8AWWootkpEGd2"
    "5pZJmIiPrVOvHUreVtkCcD0FA1EUcuabuPFU5xSaUOOHypJ+QqZ0fp2+vlja0oJ9SKtx4cmV1FWXY8EsjqKsiEJW4qEgk1M6R0/eX7gAbUEzzF"
    "XXSOkrW0SFPfvV8wBj8asTLSGW9jaUpSOyRXqen+Fs2WpZuEet6b4S1OepZvhX9SE0Dpy109O50Jcc/IVPoIACEjaB6Ci7ZMVwkdua9xoumYNJ"
    "FKET6B0/pGn0MUsceff1FCs4GPSgBJx3oAAYilmWwtYTuCZOVK4H4V0owOtGPsJ520KcATT3VdPc0+68FW8pUhLiFLbUjclQBBhXz7SMYJEEsz"
    "jFTjTVonF2rQcrxkZ9q5ORxQAH1rgKtLLdh0nPMelCACDx86IDFcRipIluDjmJpVJAyKbgmflRgonk1KMkhxlQ4AkVyTH9KIhR9aNIJxNWpply"
    "kG3UbnNJT+NGQfL8qEyUZWHIM80FKASKIsR2xU0SaSCg9zQk0UmuHHvTIWBxQj5UNcMnmgVAkUHtQmik5igbO3ZAoSRRAn1NdBGSRUUK2GmTii"
    "FUGBRVqg0AVJiKW4rcjz2K6aCur86H5uDhUUG6e9FrqBUGn3oZzRJrqAoNXUE0FAUGmholDQFCiSKGfekpriaAoMtXeiTQE100ADXTQE0E0BYJ"
    "IFdNBXUADMUO6iTQ0AG9qCumgJoANXTRcUG7NABpzQhRooNDNABkmjURPNHoAFPNHBoqaMKBMUFGB96SB9KODQAqhRH3ZBoZIMxFDZ3H2e5beC"
    "G1ltQUAtIUmR6g4I9jg96fdQakzqV0m5btE2zim0h4I2hC1AAbkpSkBIMcZzNMBjuNdupMqrgaQCgM0MzRAa6gA4NHTSSeaUBpoBYHFKoPpTdJ"
    "pzatKdWEpEzUhUO7Fhb7oSkTJrRejtNNuULWgUy6N0PcUrUmtEat2LS23OJAgVOKJIcf4gzZ2ZUYBjis56o1dV0+rzSn0p31Rq4UpTbasCqVe3"
    "BUTmrLJoTu3pVzSdqdz0mmjrm4nNObHgzUkWJkptESk0xunleJs9KUU4UpJnio9x0rcJ9TVsWTQ7ZMkdqfoiKimXIpybiE45q+MvU0RdDpSwma"
    "IXtvPPpTUuyd0/Ke1EKpNXKRYmPvHG3k/OhDpVyfpTHdQ7zwasUyakPvEETNcXZEfpTMOYjtQ+J6VLeWKY9S5BilkPhIwcVGhyhCzHNTjkLIzJ"
    "JD0K3KOe1KG6UCJVPoKjErHc5oyVyatWRlqZIl5SlcyTzRiueTTAOkJ8opRKzEk1YslE99DveJpRpWflTUEUq0ZOOKujKy2LslLNayrajBPJ9q"
    "nbaEN5MmoGzXtIAHzNSSXyBzzWqPJv06Q4uHO2YpBKpMUktzcZNFD7aBlQHrJq1UjaqXLY/bxH5UqKi1alaNGS6PxpnqHU1nbskoO5falLU4sS"
    "uUkEtbp8KuUkTlxctW6dzjgSkCqpr/AFSlKVNWpPzmqzrGvXF4sysgH0qFW6pRJJk157XdblO4YuEeY6h1+ea4YuESD169crKnHCQfeknHAlPl"
    "pkgkq9qnre/0Nrp9VuvRVu6qVmLxd2fDSg9vCCfve+6PavPSnKbtnm5ScnbIN1xS+TSW0UZakgmkysTUSIaADxRkmkSuil2O9ADkmASTSanB7U"
    "2W/OKT3k4FA6HgeAxQquIBpl5iaVQy6591JNNJvsNQbOdfJ70gpZ4FTFj0/e3RG1pUesVZ9H6LQk7rpRxykZNdHSdK1OqdY4nR0nStTqpbcUGy"
    "i29vcvna22ok1ZdH6Pu7ja4+NiT61e7DRbKzMtNJCuxVk1I+VP3QfnXren+EX97UP8D2PTvBkn8WpdfJEFp3S9ja7CtHiEeuBU20220nahKQOw"
    "AgUPeaH27163SdN02l/wCONHtNF0jSaP8A4oU/cEpJSTIHtRdsD1NGBoO9dCkdOkB35oxFCBOYrgM00goKnymeacMhKlFKlpRgmSDE9hj14pEZ"
    "xifWhkRzUkuCS4FnlFUnlXeTSSQJmuCvLjml762uLS5ct7ppbL7SihxtxJSpCgYIIPBBkQaLVjtCIjPMCuxGKKST8q4GeBH1p2Ow8UIOKIkx70"
    "ZStycVJMdnE44zQAwJoAQRQK5pWRsWQqc0CioZmiIk88UZREY9asXKJ7uAUrz86VQrz/dn50gn+zRio7hFC4HGbJ7RRppugNRcUG++3ifc/wBK"
    "sCNG0y60564tCG1GS0bhyITPMDj2kn1qjtKiCSacouCBG44zNV5cE5vdGTRHJjlN2pUFukoS8sIJIBgEjkUgSRkilHXN3Cdo9KTUZ9fataujQ6"
    "BkxNcMCTNADIrpkRFArBKjRc0PeIoqjFDYmHCuxoijnM4rj2oTESaQrsK5lMgcGizCsUJJOBMVxB5qD78EWeeZrgaAmhBr87n5vsGuNdXGgYFD"
    "QV1Aga6grqABrqCuoGDXE0Wa6fWgDiaCgJrpoIg0E5oAa40ACSaCgrqBgzXTQVxNAqDbqAmizXEzQOgZoZolDNAUHBoRmi0ZPFAgwpSipijUDB"
    "FCOKLXUAGmh3USuoChQLNCFGOaSFDuxQAqFGjg03Bzmn9uuyRarU8lx19RhsJXtSj3VjPyBpioQk0YGkSrNGSaAFQTRwqkN00o35iAKaQDlhBW"
    "oACrp0lo/iOJUtP5VEdOaYXnEqKZzWpdO2CLdtJIAgZqSQyX0m0RaW4WQAAKhuqtblBaQcDFONf1VLLRQ2qs/wBVvi4skqqVjG+oXJWs5NQ9w9"
    "M0a5emc0xec96aJoMVSqKkWFQ2BUVbqlyakAoRzU0TQpcvFKIB5pklWaLduyrbRG1VbEnEeIXij+JgU23AYFFUr0NWJliY5CyTRw4JgUy3kcGj"
    "IWQKmmWJj3fnNcF9qa+Jg0KVwZqUZMkh3vFGKwokjvTQrnFGSoirFIkOgqDRgqmyVZzSiVEzU0ySbQtM0oCIikEEUcKAVBqxSL4yF0GlkGman0"
    "NiVGTRDetjK4FSeWMeGxvLBPlkogiKWbdbSQCobuwnmq3cauSCGxtHc96jV3twtRPiHPNVT6lDH93kql1GEPu8l4GqMs4SQtZMDPNN7jqPwhtC"
    "gpXfHHtVORcKGSqVEQD6Um46Ccqk1nn1bK18PBRLq2b+XgsNx1FcKkhRBNMXNWunMbzUOt0DvQB8etYp6zNPvIxT1eWfeRIru31feWaRW4o/eU"
    "TTQvg96SU/71nc2+5Q5Sfdj9D7aEOBTSXCpO0FU+QyMiP5+tNysAzTNb/vSZeJHJqJGh6XwDzQLuO00wKyaEbjiKB7WOFOzSanT65rm7d5w+VB"
    "NOmdHvHVABpUn2qccc5dkTjilLshl4hPrXDcTirNZdIXqynxEFM+tWOw6OtmkgvuBR9q6On6Pq8/3YHS03RtXqPuQZnLVs+6qEIUfpVx+HvStj"
    "quuMMdQXd3p+nKnxbm3tvGWjBjyEicwOfxq32Wi2FqPIyCfVVSLQS0mEgAegxXoNJ4RyS5yyo9Lo/BmadPNKkV256E09nVrlu2vHLixQ4oMPLa"
    "2LcQDhRRJ2k+k1JWvT2m2gG1reR3VUn4pAwaBSyZJr02k8P6LAlatnqdH4Y0OnSbW5/M5tLTaQhKQB6ARRlGTgAD2pIkA5zQpVnvXchGMFUVR3"
    "8cIY1tiqDlU980M5zxSczRwcYNWJlqYJJGB+VCQcfKggc1xIHtTJWdIoMHvQJ8xo/hqCQoJO0yAYx/eaVkWzh71wyRmiyRXbp9qaY9wcwMzmhI"
    "8v3sUng13anuHYoIAx86E7lE+1E8QnKjRSSf6UWhtoMe00KT5ZPfigQSCCcwKEZE9qECAVzQgntQT5IoMCKYrDc4oODQJVmjiSPlR3GuQBJ70Y"
    "kx60WRM5xQpySPapIaBCsZo4IMwIoEgA+cUpeXAfu3rjwWmfFcUvw2k7UIkzCR2A7CpptPkLpnNj15o8wJpGfMCFAjvFCfc4q5S4LVKhaQRNB3"
    "oG1SIoxHpU07LO6s4elDEZNADBBrio0wtAK8xxAopSIwTNGJySR8qA8TUXQnyFgnNcfuxXCeIoe8A/UVEhQdsJiI+ZoVJge1FQOBRyMDmpJcFy"
    "Vo84yKFNEoUntX50PzUKUCqAmKKTJoAGa4GiTXTQIUmhFJg5o8igYNAa4mKKo0AcT6UFBNATQAMiumaLQE0BQoKA0CD2oTQAE0FdXUDOrqBVBN"
    "MQJrpoJrhQFBhXUA5oaQIMKMmiCjp5oAUTR6IKE4oAGaCfWi0E0AHmumiE1wNAB5o1Jg0YHNMKDGuk+tBtJriYNIA00O6iSK6mFCoNObIy8KZT"
    "TqxVDoppgaL0k6hBRvA+dXa61BpFqEoMYrPOnXUiJNTV8/DflOIppjG2s3ylrMqquXb8z6041B8kmTUPcOnmmNBX3aaKXNA4uSaSCpVFSRJD60"
    "wDS6lwkn0pJlMNik7hZSIqSHQRbm5U0ZCqbhVHQuOasTJLgdbsUG6kd80IUPWpplm4WmhBpMGaMKmpE0w4VQhVEmuBqakTTFkmjhVIhWMc0Cn0"
    "J7z8qe5LuTUku473dyaD7QgZnA71G3D63EwMD0pPxFEAHAHAquWprhFM9Qk+CUVfIQJgkmmpvFle8nNMHHAjJNN1XGfQVmnqZyM8tRJkm5cFw5"
    "V+NJLdlIBVNMC6VZP0FJrfJ5NUubfcqc2+48W8OKKHhEzTBTsTmTRVOyIFRIjxVwSrFJl3nM00K4wKDce1IKHJcoPEim8+9GSZoHQvvxRSok1y"
    "BuMCpvQdFdvHxKTt71ZixSyyUYosx4pZJKMVyRlpYv3KgEIJqXtembx5QGw5q/aTpNvYNiG0lfrUgTA4EV6zReG1NJ5ZUev0PhZ5Ip5pV8ii2/"
    "Rj0+cgfWpiz6RtGv81zcfYVYN3r3oQr3rt4fDukg+VZ3sHhjRY38Vsa2mkafbJAQwFe5p620y1BQ2kEegoCDzRZzXZxaHT4fuwR28PTtLgrZBI"
    "XkUbcCck0iDjNdmtqaS4OjFpdhWec0E0mCe9GPzqSdktwcKmuJJz2ogwPnQFcDmnfuDkHkVxMDvSRVImhCvWluI7xSRjMGlEqggdjTaaUSfepR"
    "kSjMXST61zmCBNFSrygmuUvdlRgAYq21Rbao4EZM1OaXqmkW9g+xdaE3euusKQH3LlxK2XSFhK0BJCYEoJSoLnaYI3YgQcZ4oUr7JqmcVNU/0/"
    "sVTipqm/8AH9hQiVEkdsUGAe1GRmADRVDzVdXBfVILJ70JXB+7iuMA0En1+lRuiPYOTMGI9qBJ4+dE3RA71wMZzNOw3CxUEgxntFJgwfaiAkma"
    "Ok5GMVK7HusMTiaEx4Yzn0rjx60VzAB9RTY26OSc5gUIUYImklEzQjjFJMgpiqIJmRR/LtmaQSYo6SrbMYHepxlwTjIWKyU55pMHMGOeaAkhRH"
    "HzoJMn17U9w2xSI7wKU34pASkQoEd80okQJipwkST9iQ0mxudRvmLGzb33Fw4G2kyEgqJgSTgD3OBSDkpVHp3otvdOshxKHVoQ6kJcSlRAWmQY"
    "V6iQDHqBQBRWslZqcJPdXoShKTdegaVRQcma5OeJMUJ9avLQpJnNGGDmM1xSYk0BGKAVo4kAnFciSrGTXEYzRmyEmQeaj6jXL5BSDMd65ZjIo5"
    "P0pMmR7+9Nlj4R5wJoRRBQ1+dD81UGJosmgrqABmuoJrhQFgzRgqi+tFoAU3UWc5oFYovNAw9ASKCaCgA00U11dQAdrvRlURvvQ0COoDQ0BoBn"
    "Gi0btRaYI6hoDQjigZ0cUYUWhBpAGFKJNJd6P3oAVBxQE+9ErjTA4mi7p5oDzQUAOrV1tO5LiArfA3EwUicxRHtgdUG1bkg4MRNIihmgQcGhmi"
    "DihoGPkOtJ05SSohe/CR/EI7+kED5z7U1JokmgmgA80M0nNcCaAFZpe2UAsH6U0BM04shuuUpPFAFq0d4pIzUq/cnZBNQdkYXA9KdOqO3mgBve"
    "ukqMmot9yTzTm5UTUe8TUkSQRaqNbSp0U3UTTzTgC5U0MkEiEgUyvHPPtnin7vlQSOwqJfNOI0AFSaUBmm4MGlAasJoV3UZJzSQo4OYqSJUOEG"
    "j7qSGBQXCilokelO6JXQoV/jRC7OBx3pl4qyYJp1ZgFxMgEenrUd98IhvvgFTij5R9TQJKTyfamzryyowAkE8CkwowVTmKrlPkrcuRy/cJRKUk"
    "TTVy6JBgwP1pm4tRUc0mSaplJsrbsXW6pZlRNEK80lJ5oKiKhVThOO1EKz60WuoCgSa6grqBg10mgrqAB5p1ZW6nSVEwkcmmwGKnNCaS642hRV"
    "tUrIB9KnjjulRKC3OiT6Y0Jd6fGDUtJVCif5f33q/6fbM2jAQhASfagtmW7a3QwykJQkYFHr3nTtBDSxT7yPe9L0GPSpPvIUUsjIPtXbweRSYx"
    "JoWzJFdmDPQQyHKx8qBKoNGcA/KaRHIrdinaNuLI2hwFwM0E59+1IqJ9aM1lYzVkp2i2WQcoTJEmBRlgADIoEKIEQKI4SaUG3yOMm+Tt2M12/w"
    "AtJk0Qk1c5UizexYuHigBnPNJjImjgQifaiLbfItzYWcwaEKOc0meaNMJ+dV7uSKYoMUM5ikZ5PpR5MfOpKRNSFwv1PyFDJUIkRSKCZijSd3yq"
    "xSLFIVSncMq4FFSYMDnvQfwEyaFHpTsnYqhcCDR9wNITBMUr/SrYybRZGTOMekmgmVQBFcokQBRATH1ob5E2KLiJ7mi7iCYooO7JoFHAPek5ep"
    "Fv1DkgY5owVEGcUn3ihHFNMaYruG3dIk9qTVnmg7fSigmQJxTcglIPPEDFGR7jHNJ7jumu3EnNCkJOmHM9jijb9qdowCc0mD5gKMUgU7JJ+wqF"
    "zBJ9qBMzgZPekgowKVTwr2FSi7JqVnd8Z+dKpyZkRTc4NHT98DtU4SpjUhwRjAFKBOQTSSVH8KWBwPlWuKTNEOQRgwaBYgTMUcjAoh+9U2WNUA"
    "jcrk0YZB7Vw9a7tSBI6IExRgDMgfjXH7tck5ipUSQJNJkmfehGSAaAZ/CokZOz/9k="
)

# ═══════════════════════════════════════════════════════════════════════════════
#  🔑 CLÉS D'ACCÈS — vendre l'accès payant (Discord + site) via des clés
# ═══════════════════════════════════════════════════════════════════════════════
ACCESS_KEYS_FILE = "access_keys.json"
PENDING_PAY_FILE = "pending_payments.json"

def load_pending_payments():
    if not os.path.exists(PENDING_PAY_FILE):
        return {}
    try:
        with open(PENDING_PAY_FILE, encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        return {}

def save_pending_payments(data):
    with open(PENDING_PAY_FILE, "w", encoding="utf-8") as f:
        json.dump(data, f, indent=2)

ACCESS_TIERS = {
    "week":     {"label": "1 semaine",      "days": 7,    "role_env": "ROLE_WEEK_ID"},
    "month":    {"label": "1 mois",         "days": 30,   "role_env": "ROLE_MONTH_ID"},
    "monthpro": {"label": "1 mois ultra",   "days": 30,   "role_env": "ROLE_MONTHPRO_ID"},
    "life":     {"label": "Lifetime",       "days": None, "role_env": "ROLE_LIFE_ID"},
    "lifepro":  {"label": "Lifetime ultra", "days": None, "role_env": "ROLE_LIFEPRO_ID"},
    "corp":     {"label": "Business",       "days": None, "role_env": "ROLE_CORP_ID"},
}
ACCESS_TIER_ALIASES = {
    "7d": "week", "7jours": "week", "semaine": "week",
    "1m": "month", "mois": "month", "30d": "month",
    "monthultra": "monthpro", "pro": "monthpro",
    "lifetime": "life", "vie": "life",
    "lifetimeultra": "lifepro",
    "business": "corp", "societe": "corp",
}


def resolve_access_tier(raw):
    raw = (raw or "").strip().lower()
    return raw if raw in ACCESS_TIERS else ACCESS_TIER_ALIASES.get(raw)


def _access_role_id(tier):
    try:
        return int(os.environ.get(ACCESS_TIERS[tier]["role_env"], "0") or 0)
    except (KeyError, ValueError):
        return 0


def load_access_keys():
    if not os.path.exists(ACCESS_KEYS_FILE):
        return {}
    try:
        with open(ACCESS_KEYS_FILE, encoding="utf-8") as f:
            return json.load(f)
    except Exception as ex:
        print(f"[WARN] access_keys illisible : {ex}", flush=True)
        return {}


_keys_lock = asyncio.Lock()

def save_access_keys(data):
    with open(ACCESS_KEYS_FILE, "w", encoding="utf-8") as f:
        json.dump(data, f, indent=2)


def generate_access_key(tier):
    chars = string.ascii_uppercase + string.digits
    part = lambda: "".join(secrets.choice(chars) for _ in range(4))
    return f"ST-{tier.upper()}-{part()}-{part()}-{part()}"


def _access_expiry(tier):
    from datetime import timedelta
    days = ACCESS_TIERS[tier]["days"]
    if days is None:
        return None
    return (datetime.utcnow() + timedelta(days=days)).isoformat() + "Z"


def _access_is_expired(expires_at):
    if not expires_at:
        return False
    try:
        return datetime.utcnow() > datetime.fromisoformat(expires_at.rstrip("Z"))
    except Exception:
        return False


@bot.command(name="genkey")
async def cmd_genkey(ctx, tier: str = None, count: int = 1):
    """Génère des clés d'accès (owner). Usage: +genkey <week|month|monthpro|life|lifepro|corp> [nombre]"""
    if not is_owner(ctx): return await _deny(ctx)
    t = resolve_access_tier(tier)
    if not t:
        await ctx.send(embed=make_embed("⚠️  Tier invalide",
            f"> Tiers valides : `{'`, `'.join(ACCESS_TIERS)}`", C["warn"])); return
    count = max(1, min(count, 20))
    async with _keys_lock:
        keys = load_access_keys()
        new_keys = []
        for _ in range(count):
            k = generate_access_key(t)
            keys[k] = {"tier": t, "used": False, "used_by": None, "used_via": None,
                       "redeemed_at": None, "expires_at": None}
            new_keys.append(k)
        save_access_keys(keys)
    lines = "\n".join(f"> `{k}`" for k in new_keys)
    label = ACCESS_TIERS[t]["label"]
    try:
        await ctx.author.send(embed=discord.Embed(
            title=f"🔑  {count} clé(s) — {label}", description=lines, color=C["lucky"]))
        await ctx.send(embed=make_embed("✅  Clé(s) générée(s)",
            f"> {count} clé(s) `{label}` envoyée(s) en MP.", C["check"]))
    except discord.Forbidden:
        await ctx.send(embed=discord.Embed(
            title=f"🔑  {count} clé(s) — {label}",
            description=lines + "\n\n⚠️ MP fermés, affichées ici.", color=C["lucky"]))


@bot.command(name="accesskeys")
async def cmd_accesskeys(ctx, tier: str = None):
    """Statut des clés (owner). Usage: +accesskeys [tier]"""
    if not is_owner(ctx): return await _deny(ctx)
    keys = load_access_keys()
    t = resolve_access_tier(tier) if tier else None
    e = discord.Embed(title="🔑  Clés d'accès", color=C["info"])
    for tr in ACCESS_TIERS:
        if t and tr != t: continue
        f = sum(1 for v in keys.values() if v["tier"] == tr and not v["used"])
        u = sum(1 for v in keys.values() if v["tier"] == tr and v["used"])
        e.add_field(name=ACCESS_TIERS[tr]["label"], value=f"libres: `{f}` · utilisées: `{u}`", inline=True)
    await ctx.send(embed=e)


@bot.command(name="revokekey")
async def cmd_revokekey(ctx, key: str = None):
    """Supprime une clé non utilisée (owner). Usage: +revokekey <clé>"""
    if not is_owner(ctx): return await _deny(ctx)
    if not key:
        await ctx.send(embed=_usage("revokekey <clé>")); return
    keys = load_access_keys()
    key = key.strip().upper()
    if key not in keys:
        await ctx.send(embed=make_embed("⚠️  Introuvable", "", C["warn"])); return
    if keys[key]["used"]:
        await ctx.send(embed=make_embed("⚠️  Déjà utilisée", "", C["warn"])); return
    del keys[key]
    save_access_keys(keys)
    await ctx.send(embed=make_embed("🗑️  Clé supprimée", f"> `{key}` retirée.", C["admin"]))


@bot.command(name="activer", aliases=["activate"])
async def cmd_redeem_access(ctx, key: str = None):
    """Active une clé sur Discord (attribue le rôle). Usage: +activer <clé>"""
    if not key:
        await ctx.send(embed=_usage("activer <clé>")); return
    async with _keys_lock:
        keys = load_access_keys()
        key = key.strip().upper()
        entry = keys.get(key)
        if not entry:
            await ctx.send(embed=make_embed("❌  Clé invalide", "", C["error"])); return
        if entry["used"]:
            await ctx.send(embed=make_embed("❌  Déjà utilisée", "", C["error"])); return

        tier = entry["tier"]
        expires_at = _access_expiry(tier)
        role_id = _access_role_id(tier)
        role_given = False
        if ctx.guild and role_id:
            role = ctx.guild.get_role(role_id)
            if role:
                try:
                    await ctx.author.add_roles(role, reason=f"Clé d'accès {tier}")
                    role_given = True
                except discord.Forbidden:
                    pass

        entry.update({"used": True, "used_by": ctx.author.id, "used_via": "discord",
                     "redeemed_at": datetime.utcnow().isoformat() + "Z", "expires_at": expires_at})
        save_access_keys(keys)

    label = ACCESS_TIERS[tier]["label"]
    desc = f"> Accès **{label}** activé"
    desc += (f"\n> Expire : <t:{int(datetime.fromisoformat(expires_at.rstrip('Z')).timestamp())}:D>"
             if expires_at else "\n> Accès à vie — aucune expiration")
    if not role_given and role_id:
        desc += "\n⚠️ Rôle introuvable ou permission manquante — contacte un admin."
    await ctx.send(embed=discord.Embed(title="🔓  Accès activé", description=desc, color=C["check"]))


@bot.command(name="myaccess")
async def cmd_myaccess(ctx):
    """Affiche ton accès payant activé sur Discord."""
    keys = load_access_keys()
    mine = [v for v in keys.values() if v.get("used_by") == ctx.author.id and v.get("used_via") == "discord"]
    if not mine:
        await ctx.send(embed=make_embed("🔒  Aucun accès actif",
            "> Active une clé avec `+activer <clé>`.", C["info"])); return
    lines = []
    for v in mine:
        label = ACCESS_TIERS[v["tier"]]["label"]
        if v["expires_at"] and _access_is_expired(v["expires_at"]):
            lines.append(f"> ~~{label}~~ (expiré)")
        elif v["expires_at"]:
            lines.append(f"> **{label}** — expire <t:{int(datetime.fromisoformat(v['expires_at'].rstrip('Z')).timestamp())}:R>")
        else:
            lines.append(f"> **{label}** — accès à vie")
    await ctx.send(embed=discord.Embed(title="🔑  Ton accès", description="\n".join(lines), color=C["profile"]))


async def access_expiry_loop():
    """Retire le rôle payant quand une clé Discord a expiré."""
    await bot.wait_until_ready()
    while not bot.is_closed():
        await asyncio.sleep(3600)
        try:
            keys = load_access_keys()
            changed = False
            for v in keys.values():
                if v.get("used_via") != "discord" or not v.get("expires_at"):
                    continue
                if v.get("role_removed") or not _access_is_expired(v["expires_at"]):
                    continue
                role_id = _access_role_id(v["tier"])
                if not role_id:
                    continue
                for guild in bot.guilds:
                    member = guild.get_member(v["used_by"])
                    role = guild.get_role(role_id)
                    if member and role and role in member.roles:
                        try:
                            await member.remove_roles(role, reason="Accès payant expiré")
                        except Exception:
                            pass
                v["role_removed"] = True
                changed = True
            if changed:
                save_access_keys(keys)
        except Exception as ex:
            print(f"[WARN] access_expiry_loop : {ex}", flush=True)


@bot.command(name="confirm")
async def cmd_confirm(ctx, txid_prefix: str = None):
    """Confirme un paiement et génère une clé. Usage: +confirm <txid ou début>"""
    if not is_owner(ctx): return await _deny(ctx)
    if not txid_prefix:
        return await ctx.send(embed=make_embed("❌", "`+confirm <txid>`", C["warn"]))
    pending = load_pending_payments()
    matches = [k for k in pending if k.startswith(txid_prefix.lower()) and pending[k].get("status") == "pending"]
    if not matches:
        return await ctx.send(embed=make_embed("❌", "Aucun paiement pending pour ce TXID.", C["warn"]))
    if len(matches) > 1:
        return await ctx.send(embed=make_embed("⚠️", f"{len(matches)} matchs — donne plus de caractères.", C["warn"]))
    txid = matches[0]
    entry = pending[txid]
    tier = entry["tier"]
    async with _keys_lock:
        keys = load_access_keys()
        key = generate_access_key(tier)
        keys[key] = {"tier": tier, "used": False, "created_at": datetime.utcnow().isoformat() + "Z",
                     "source": "payment", "txid": txid}
        save_access_keys(keys)
    entry["status"] = "confirmed"
    entry["key"] = key
    entry["confirmed_at"] = datetime.utcnow().isoformat() + "Z"
    save_pending_payments(pending)
    label = ACCESS_TIERS[tier]["label"]
    e = discord.Embed(title="✅ Paiement confirmé", color=0x22c55e)
    e.add_field(name="TXID", value=f"`{txid[:16]}...`", inline=False)
    e.add_field(name="Tier", value=label, inline=True)
    e.add_field(name="Clé", value=f"`{key}`", inline=False)
    await ctx.send(embed=e)


@bot.command(name="deny")
async def cmd_deny(ctx, txid_prefix: str = None):
    """Refuse un paiement. Usage: +deny <txid ou début>"""
    if not is_owner(ctx): return await _deny(ctx)
    if not txid_prefix:
        return await ctx.send(embed=make_embed("❌", "`+deny <txid>`", C["warn"]))
    pending = load_pending_payments()
    matches = [k for k in pending if k.startswith(txid_prefix.lower()) and pending[k].get("status") == "pending"]
    if not matches:
        return await ctx.send(embed=make_embed("❌", "Aucun paiement pending pour ce TXID.", C["warn"]))
    if len(matches) > 1:
        return await ctx.send(embed=make_embed("⚠️", f"{len(matches)} matchs — donne plus de caractères.", C["warn"]))
    txid = matches[0]
    pending[txid]["status"] = "denied"
    pending[txid]["denied_at"] = datetime.utcnow().isoformat() + "Z"
    save_pending_payments(pending)
    await ctx.send(embed=make_embed("🚫 Paiement refusé", f"`{txid[:16]}...`", C["warn"]))


@bot.command(name="payments", aliases=["pending"])
async def cmd_payments(ctx):
    """Liste les paiements en attente. Usage: +payments"""
    if not is_owner(ctx): return await _deny(ctx)
    pending = load_pending_payments()
    plist = [(k, v) for k, v in pending.items() if v.get("status") == "pending"]
    if not plist:
        return await ctx.send(embed=make_embed("💰", "Aucun paiement en attente.", C["info"]))
    e = discord.Embed(title=f"💰 {len(plist)} paiement(s) en attente", color=0xf59e0b)
    for txid, v in plist[:10]:
        label = ACCESS_TIERS.get(v.get("tier", ""), {}).get("label", v.get("tier", "?"))
        e.add_field(name=f"`{txid[:16]}...`",
                     value=f"{label} · {v.get('amount','?')} LTC\n{v.get('created_at','?')[:16]}",
                     inline=False)
    if len(plist) > 10:
        e.set_footer(text=f"... et {len(plist)-10} autres")
    await ctx.send(embed=e)


async def _web_badge(request):
    """Lookup Discord user badges via bot token."""
    data, err = await _guard(request)
    if err: return err
    uid = (data.get("user_id") or "").strip()
    if not uid or not uid.isdigit():
        return _json(request, {"error": "user_id invalide"}, 400)
    try:
        user = await bot.fetch_user(int(uid))
        return _json(request, {"ok": True, "username": user.name, "id": str(user.id),
                               "public_flags": user.public_flags.value if user.public_flags else 0,
                               "avatar": str(user.avatar) if user.avatar else None,
                               "bot": user.bot, "created_at": user.created_at.isoformat()})
    except discord.NotFound:
        return _json(request, {"error": "User not found"}, 404)
    except Exception as ex:
        return _json(request, {"error": str(ex)}, 500)


async def _web_pay(request):
    """Soumet un paiement TXID pour confirmation manuelle par l'owner."""
    data, err = await _guard(request)
    if err: return err
    txid = (data.get("txid") or "").strip().lower()
    tier = resolve_access_tier(data.get("tier") or "")
    amount = data.get("amount") or "?"
    if not txid or len(txid) != 64 or not all(c in "0123456789abcdef" for c in txid):
        return _json(request, {"error": "TXID invalide (64 hex)"}, 400)
    if not tier:
        return _json(request, {"error": "Tier invalide"}, 400)
    pending = load_pending_payments()
    if txid in pending:
        st = pending[txid].get("status", "pending")
        if st == "confirmed":
            return _json(request, {"status": "confirmed", "key": pending[txid].get("key", "")})
        if st == "denied":
            return _json(request, {"status": "denied"})
        return _json(request, {"status": "pending"})
    pending[txid] = {
        "tier": tier, "amount": str(amount), "status": "pending",
        "ip": _ip(request), "created_at": datetime.utcnow().isoformat() + "Z"
    }
    save_pending_payments(pending)
    return _json(request, {"status": "pending"})


async def _web_pay_status(request):
    """Vérifie le statut d'un paiement soumis."""
    txid = (request.query.get("txid") or "").strip().lower()
    if not txid:
        return _json(request, {"error": "txid required"}, 400)
    pending = load_pending_payments()
    entry = pending.get(txid)
    if not entry:
        return _json(request, {"status": "not_found"})
    st = entry.get("status", "pending")
    resp = {"status": st}
    if st == "confirmed":
        resp["key"] = entry.get("key", "")
        resp["tier"] = entry.get("tier", "")
        resp["label"] = ACCESS_TIERS.get(entry.get("tier", ""), {}).get("label", "")
    return _json(request, resp)


async def _web_pay_list(request):
    """Liste les paiements en attente (admin)."""
    data, err = await _guard(request)
    if err: return err
    pending = load_pending_payments()
    plist = []
    for txid, v in pending.items():
        if v.get("status") != "pending":
            continue
        plist.append({"txid": txid, "tier": v.get("tier", "?"),
                      "label": ACCESS_TIERS.get(v.get("tier", ""), {}).get("label", v.get("tier", "?")),
                      "amount": v.get("amount", "?"), "created_at": v.get("created_at", "?")})
    return _json(request, {"ok": True, "pending": plist})


async def _web_pay_confirm(request):
    """Confirme un paiement et génère une clé (admin)."""
    data, err = await _guard(request)
    if err: return err
    txid = (data.get("txid") or "").strip().lower()
    pending = load_pending_payments()
    if txid not in pending or pending[txid].get("status") != "pending":
        return _json(request, {"error": "Paiement non trouvé ou déjà traité"}, 404)
    tier = pending[txid]["tier"]
    async with _keys_lock:
        keys = load_access_keys()
        key = generate_access_key(tier)
        keys[key] = {"tier": tier, "used": False, "created_at": datetime.utcnow().isoformat() + "Z",
                     "source": "payment", "txid": txid}
        save_access_keys(keys)
    pending[txid]["status"] = "confirmed"
    pending[txid]["key"] = key
    pending[txid]["confirmed_at"] = datetime.utcnow().isoformat() + "Z"
    save_pending_payments(pending)
    return _json(request, {"ok": True, "key": key, "tier": tier})


async def _web_pay_deny(request):
    """Refuse un paiement (admin)."""
    data, err = await _guard(request)
    if err: return err
    txid = (data.get("txid") or "").strip().lower()
    pending = load_pending_payments()
    if txid not in pending or pending[txid].get("status") != "pending":
        return _json(request, {"error": "Paiement non trouvé ou déjà traité"}, 404)
    pending[txid]["status"] = "denied"
    pending[txid]["denied_at"] = datetime.utcnow().isoformat() + "Z"
    save_pending_payments(pending)
    return _json(request, {"ok": True})


async def _web_redeem(request):
    """Active une clé depuis le site (pas de rôle Discord, juste le plan côté navigateur)."""
    data, err = await _guard(request)
    if err: return err
    raw_key = (data.get("key") or "").strip().upper()
    if not raw_key:
        return _json(request, {"error": "key required"}, 400)
    async with _keys_lock:
        keys = load_access_keys()
        entry = keys.get(raw_key)
        if not entry:
            return _json(request, {"error": "INVALID_KEY"}, 404)
        if entry["used"]:
            return _json(request, {"error": "ALREADY_USED"}, 409)
        tier = entry["tier"]
        expires_at = _access_expiry(tier)
        entry.update({"used": True, "used_by": f"site:{_ip(request)}", "used_via": "site",
                     "redeemed_at": datetime.utcnow().isoformat() + "Z", "expires_at": expires_at})
        save_access_keys(keys)
    return _json(request, {"ok": True, "tier": tier, "label": ACCESS_TIERS[tier]["label"],
                           "expires_at": expires_at})
# ═══════════════════════════════════════════════════════════════════════════════
#  🚀 LANCEMENT
# ═══════════════════════════════════════════════════════════════════════════════

if not BOT_TOKEN:
    raise SystemExit("[ERREUR] Variable d'environnement BOT_TOKEN manquante.")
bot.run(BOT_TOKEN)
