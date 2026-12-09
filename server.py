#!/usr/bin/env python3
"""
Local viewer for the configured sites.

    python server.py

Set MISSAV_DOMAIN, JABLE_DOMAIN, SUPJAV_DOMAIN, or PORN91_DOMAIN (or put them in a .env file
next to this script). Missav home is {MISSAV_DOMAIN}/dm247/cn and search is
{MISSAV_DOMAIN}/cn/search/{query}. Jable home is {JABLE_DOMAIN}/ and search is
{JABLE_DOMAIN}/search/?q={query}. Supjav home is {SUPJAV_DOMAIN}/ and search
is {SUPJAV_DOMAIN}/?s={query}. 91Porn home is {PORN91_DOMAIN}/ and search is {PORN91_DOMAIN}/search_result.php?search_id={query}&search_type=search_videos. Every upstream GET sends that site's root as
Origin and Referer.

Requires: pip install requests
"""

import argparse
import hashlib
import hmac
import html
import ipaddress
import json
import os
import re
import secrets
import shutil
import socket
import subprocess
import sys
import tempfile
import threading
import time
import uuid
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qs, quote, unquote, urlencode, urljoin, urlparse, urlunparse

INDEX_PATH = Path(__file__).with_name("static") / "index.html"
FAVICON_PATH = Path(__file__).with_name("static") / "favicon.svg"
ENV_PATH = Path(__file__).with_name(".env")
DOWNLOAD_DIR = Path(__file__).with_name("downloads")
HLS_SCRIPT = Path(__file__).with_name("download_hls.py")
SAVE_DIR = DOWNLOAD_DIR
SAVE_LOCK = threading.Lock()
TOKEN = secrets.token_urlsafe(24)
SLUG_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]{0,160}$")
DOWNLOAD_JOBS = {}
DOWNLOAD_ORDER = []
DOWNLOAD_LOCK = threading.Lock()
MAX_DOWNLOADS = 3
MAX_RETRIES = 3
MAX_BYTES = 20 * 1024 * 1024
MAX_LIST_PAGES = 40
PAGE_SIZE = 12
TEXT_PREVIEW_BYTES = 2 * 1024 * 1024
UA = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/122.0.0.0 Safari/537.36"
)
REDIRECTS = {301, 302, 303, 307, 308}
_DOH_CACHE = {}
_DOH_LOCK = threading.Lock()
_DOH_TTL = 300
_DOH_ENDPOINTS = (
    "https://cloudflare-dns.com/dns-query?name={host}&type=A",
    "https://dns.google/resolve?name={host}&type=A",
)


def read_env_file() -> None:
    """Fill empty environment variables from a local .env file."""
    if not ENV_PATH.is_file():
        return
    for line in ENV_PATH.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line or line.startswith("#") or "=" not in line:
            continue
        key, value = line.split("=", 1)
        key = key.strip()
        value = value.strip().strip('"').strip("'")
        if key:
            os.environ.setdefault(key, value)


def root_domain(value: str) -> str:
    value = (value or "").strip().rstrip("/")
    if not value:
        return ""
    if "://" not in value:
        value = "https://" + value
    parts = urlparse(value)
    if parts.scheme not in ("http", "https") or not parts.hostname:
        return ""
    return f"{parts.scheme}://{parts.netloc}"


read_env_file()


def build_sites():
    """One entry per top-bar tab. Later tabs only need these fields filled in."""
    missav = root_domain(os.environ.get("MISSAV_DOMAIN", "https://missav.live"))
    jable = root_domain(os.environ.get("JABLE_DOMAIN", "https://jable.tv"))
    supjav = root_domain(os.environ.get("SUPJAV_DOMAIN", "https://supjav.com"))
    porn91 = root_domain(os.environ.get("PORN91_DOMAIN", "https://91porn.com"))
    return [
        {
            "id": "missav",
            "name": "MISSAV",
            "domain": missav,
            "home": "/dm247/cn",
            "search": "/cn/search/{query}",
            "watch": "/cn/{slug}",
            "enabled": bool(missav),
        },
        {
            "id": "jable",
            "name": "JABLE",
            "domain": jable,
            "home": "/",
            "search": "/search/?q={query}",
            "watch": "/videos/{slug}/",
            "page_style": "path",
            "page_size": 24,
            "enabled": bool(jable),
        },
        {
            "id": "supjav",
            "name": "SUPJAV",
            "domain": supjav,
            "home": "/",
            "search": "/?s={query}",
            "watch": "/{slug}.html",
            "page_style": "wordpress",
            "page_size": 24,
            "enabled": bool(supjav),
        },
        {
            "id": "91porn",
            "name": "91PORN",
            "domain": porn91,
            "home": "/",
            "search": "/search_result.php?search_id={query}&search_type=search_videos",
            "watch": "/view_video.php?viewkey={slug}",
            "enabled": bool(porn91),
        },
    ]


SITES = build_sites()
