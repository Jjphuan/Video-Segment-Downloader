#!/usr/bin/env python3
"""
Local viewer for the configured sites.

    python server.py

Set MISSAV_DOMAIN, JABLE_DOMAIN, SUPJAV_DOMAIN, PORN91_DOMAIN, PO85_DOMAIN, or XCHINA_DOMAIN (or put them in a .env file
next to this script). Missav home is {MISSAV_DOMAIN}/dm247/cn and search is
{MISSAV_DOMAIN}/cn/search/{query}. Jable home is {JABLE_DOMAIN}/ and search is
{JABLE_DOMAIN}/search/?q={query}. Supjav home is {SUPJAV_DOMAIN}/ and search
is {SUPJAV_DOMAIN}/?s={query}. 91Porn home is {PORN91_DOMAIN}/ and search is {PORN91_DOMAIN}/search_result.php?search_id={query}&search_type=search_videos&min_duration=. Every upstream GET sends that site's root as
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
import sqlite3
from contextlib import closing
import subprocess
import sys
import tempfile
import threading
import time
import uuid
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import parse_qs, quote, unquote, urlencode, urljoin, urlparse, urlsplit, urlunparse

INDEX_PATH = Path(__file__).with_name("static") / "index.html"
FAVICON_PATH = Path(__file__).with_name("static") / "favicon.svg"
ENV_PATH = Path(__file__).with_name(".env")
DOWNLOAD_DIR = Path(__file__).with_name("downloads")
X_SESSION_PATH = Path(__file__).with_name("x_session.json")
PORN91_SESSION_PATH = Path(__file__).with_name("porn91_session.json")
HLS_SCRIPT = Path(__file__).with_name("download_hls.py")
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
    """One entry per sub-tab. Main tabs are groups; hover opens the dropdown."""
    missav = root_domain(os.environ.get("MISSAV_DOMAIN", "https://missav.live"))
    jable = root_domain(os.environ.get("JABLE_DOMAIN", "https://jable.tv"))
    supjav = root_domain(os.environ.get("SUPJAV_DOMAIN", "https://supjav.com/zh"))
    hanime1 = root_domain(os.environ.get("HANIME1_DOMAIN", "https://hanime1.me"))
    return [
        {
            "id": "missav",
            "name": "MISSAV",
            "group": "JAPAN",
            "domain": missav,
            "home": "/dm247/cn",
            "search": "/cn/search/{query}",
            "watch": "/cn/{slug}",
            "enabled": bool(missav),
        },
        {
            "id": "jable",
            "name": "JABLE",
            "group": "JAPAN",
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
            "group": "JAPAN",
            "domain": supjav,
            "home": "/",
            "search": "/?s={query}",
            "watch": "/{slug}.html",
            "page_style": "wordpress",
            "page_size": 24,
            "enabled": bool(supjav),
        },
        {
            "id": "hanime1",
            "name": "HANIME",
            "domain": hanime1,
            "home": "/search?genre=%E8%A3%8F%E7%95%AA",
            "search": "/search?query={query}",
            "watch": "/watch?v={slug}",
            "enabled": bool(hanime1),
        },
        {
            "id": "example-5",
            "name": "Example 5",
            "domain": "",
            "home": "/",
            "search": "/search/{query}",
            "enabled": False,
        },
    ]


SITES = build_sites()


def site_by_id(site_id: str):
    for site in SITES:
        if site["id"] == site_id:
            return site
    return None


def public_sites():
    return [
        {
            "id": site["id"],
            "name": site["name"],
            "group": site.get("group") or "",
            "domain": site["domain"],
            "enabled": site["enabled"],
        }
        for site in SITES
    ]


def site_for_domain(domain: str):
    domain = (domain or "").rstrip("/")
    for site in SITES:
        if (site.get("domain") or "").rstrip("/") == domain:
            return site
    return None


def site_page_size(site) -> int:
    try:
        size = int((site or {}).get("page_size") or PAGE_SIZE)
    except (TypeError, ValueError):
        size = PAGE_SIZE
    return max(1, min(size, 40))


def watch_page_url(site_domain: str, slug: str) -> str:
    """Video page for this site. Missav stays on /cn/{slug}."""
    root = (site_domain or "").rstrip("/")
    entry = site_for_domain(root)
    template = (entry or {}).get("watch") or "/cn/{slug}"
    path = template.replace("{slug}", quote(slug, safe="-_."))
    if not path.startswith("/"):
        path = "/" + path
    return root + path


def site_page_url(site, query: str, page: int) -> str:
    """Home is {domain}{home}. Search is {domain}{search} with the query filled in."""
    root = site["domain"].rstrip("/")
    if query:
        path = site["search"].replace("{query}", quote(query, safe=""))
    else:
        path = site["home"]
    if not path.startswith("/"):
        path = "/" + path
    url = root + path
    if page > 1:
        if site.get("page_style") == "path":
            url = with_path_page(url, page)
        elif site.get("page_style") == "wordpress":
            url = with_wp_page(url, page)
        else:
            url = with_page(url, page)
    return url

_SCRIPT_RE = re.compile(r"<script\b[^>]*>.*?</script\s*>", re.I | re.S)
_STYLE_RE = re.compile(r"<style\b[^>]*>.*?</style\s*>", re.I | re.S)
_BASE_RE = re.compile(r"<base\b[^>]*>", re.I)
_HEAD_RE = re.compile(r"<head[^>]*>", re.I)
_INTEGRITY_RE = re.compile(
    r"""\s+integrity\s*=\s*(?:"[^"]*"|'[^']*')""",
    re.I,
)
_CROSSORIGIN_RE = re.compile(
    r"""\s+crossorigin(?:\s*=\s*(?:"[^"]*"|'[^']*'|[^\s>]*))?""",
    re.I,
)
_ATTR_RE = re.compile(
    r"""(?P<attr>\b(?:href|src|action|poster|formaction|data-src|data-href))\s*=\s*(?P<q>["'])(?P<val>.*?)(?P=q)""",
    re.I | re.S,
)
_ATTR_UNQUOTED_RE = re.compile(
    r"""(?P<attr>\b(?:href|src|action|poster|formaction|data-src|data-href))\s*=\s*(?P<val>[^\s"'=<>`]+)""",
    re.I,
)
_SRCSET_RE = re.compile(
    r"""(?P<attr>\bsrcset)\s*=\s*(?P<q>["'])(?P<val>.*?)(?P=q)""",
    re.I | re.S,
)
_STYLE_ATTR_RE = re.compile(
    r"""(?P<attr>\bstyle)\s*=\s*(?P<q>["'])(?P<val>.*?)(?P=q)""",
    re.I | re.S,
)
_CSS_URL_RE = re.compile(r"""url\(\s*(['"]?)(.*?)\1\s*\)""", re.I | re.S)
_CSS_IMPORT_RE = re.compile(
    r"""@import\s+(?!url\()(['"])([^'"]+)\1""",
    re.I,
)
_CHARSET_RE = re.compile(r"""charset\s*=\s*['"]?([\w.-]+)""", re.I)
_TOKEN_LOG_RE = re.compile(r"token=[^&\s]+")


class FetchError(Exception):
    pass


def token_ok(got: str) -> bool:
    if not got or len(got) != len(TOKEN):
        return False
    return hmac.compare_digest(got, TOKEN)


def blocked_ip(ip: ipaddress._BaseAddress) -> bool:
    if (
        ip.is_private
        or ip.is_loopback
        or ip.is_link_local
        or ip.is_reserved
        or ip.is_multicast
        or ip.is_unspecified
    ):
        return True
    if ip.version == 4 and ip in ipaddress.ip_network("100.64.0.0/10"):
        return True
    if ip.version == 6 and ip in ipaddress.ip_network("fc00::/7"):
        return True
    return False


def assert_public_url(url: str) -> None:
    parsed = urlparse(url)
    if parsed.scheme not in ("http", "https"):
        raise FetchError("Only http and https links are supported")
    host = parsed.hostname
    if not host:
        raise FetchError("Link is missing a host")
    lowered = host.lower().rstrip(".")
    if lowered == "localhost" or lowered.endswith(
        (".local", ".localhost", ".internal", ".localdomain")
    ):
        raise FetchError("That host is not allowed")
    port = parsed.port or (443 if parsed.scheme == "https" else 80)
    try:
        literal = ipaddress.ip_address(lowered)
        ips = [literal]
    except ValueError:
        try:
            infos = socket.getaddrinfo(lowered, port, type=socket.SOCK_STREAM)
        except socket.gaierror:
            raise FetchError(f"Could not resolve {lowered}")
        ips = []
        for info in infos:
            try:
                ips.append(ipaddress.ip_address(info[4][0]))
            except ValueError:
                continue
        if not ips:
            raise FetchError(f"Could not resolve {lowered}")
    for ip in ips:
        if blocked_ip(ip):
            raise FetchError("That host is not allowed")


def root_origin(url: str) -> str:
    """Scheme and host only, with no path. This is the Origin value."""
    parts = urlparse(url.strip())
    if parts.scheme not in ("http", "https") or not parts.hostname:
        raise FetchError("Only http and https links are supported")
    try:
        host = parts.hostname.encode("idna").decode("ascii")
    except UnicodeError:
        raise FetchError("That host is not allowed")
    if ":" in host:
        host = f"[{host}]"
    netloc = f"{host}:{parts.port}" if parts.port else host
    return f"{parts.scheme}://{netloc}"


def clean_site_origin(value: str, fallback_url: str) -> str:
    """Origin/Referer root. Defaults to the root of the searched link."""
    value = (value or "").strip()
    if not value:
        origin = root_origin(fallback_url)
    else:
        if len(value) > 300 or "\r" in value or "\n" in value:
            raise FetchError("Origin is not a valid link")
        parts = urlparse(value)
        if parts.username or parts.password or parts.query or parts.fragment:
            raise FetchError("Origin is not a valid link")
        if parts.path not in ("", "/"):
            raise FetchError("Origin is not a valid link")
        origin = root_origin(value)
    assert_public_url(origin + "/")
    return origin


def _looks_like_media(url: str) -> bool:
    parsed = urlparse(url or "")
    path = parsed.path.lower()
    if path.endswith((".mp4", ".m3u8", ".m3u", ".ts", ".m4s", ".aac", ".webm", ".key", ".mpd")):
        return True
    # Surrit names MPEG-TS segments video0.jpeg, video1.jpeg, and so on.
    host = (parsed.hostname or "").lower()
    return host.endswith(".surrit.com") and bool(re.search(r"/video\d+\.jpe?g$", path))


def rewrite_m3u8(text: str, base: str, origin: str, token: str, site: str) -> str:
    def repl_uri(match):
        return 'URI="' + to_proxy(match.group(1), base, origin, token, site) + '"'

    text = re.sub(r'URI="([^"]+)"', repl_uri, text or "")
    lines = []
    for line in text.splitlines():
        stripped = line.strip()
        if stripped and not stripped.startswith("#"):
            lines.append(to_proxy(stripped, base, origin, token, site))
        else:
            lines.append(line)
    return "\n".join(lines)


def to_proxy(raw: str, base: str, origin: str, token: str, site: str) -> str:
    raw = (raw or "").strip()
    if not raw:
        return raw
    lowered = raw.lower()
    if lowered.startswith(("#", "javascript:", "mailto:", "data:", "blob:", "tel:", "about:")):
        return raw
    absolute = urljoin(base, raw)
    parsed = urlparse(absolute)
    if parsed.scheme not in ("http", "https"):
        return raw
    return (
        f"{origin}/proxy?token={token}&origin={quote(site, safe='')}"
        f"&url={quote(absolute, safe='')}"
    )


def rewrite_css(css: str, base: str, origin: str, token: str, site: str) -> str:
    def repl_url(match):
        q = match.group(1) or ""
        raw = match.group(2).strip()
        if not raw or raw.startswith("#") or raw.lower().startswith("data:"):
            return match.group(0)
        proxied = to_proxy(raw, base, origin, token, site)
        return f"url({q}{proxied}{q})"

    css = _CSS_URL_RE.sub(repl_url, css)

    def repl_import(match):
        q, raw = match.group(1), match.group(2)
        return f"@import {q}{to_proxy(raw, base, origin, token, site)}{q}"

    return _CSS_IMPORT_RE.sub(repl_import, css)


def rewrite_attrs(text: str, base: str, origin: str, token: str, site: str) -> str:
    text = _INTEGRITY_RE.sub("", text)
    text = _CROSSORIGIN_RE.sub("", text)

    def repl_style(match):
        q = match.group("q")
        val = html.unescape(match.group("val"))
        new = rewrite_css(val, base, origin, token, site)
        return f"style={q}{html.escape(new, quote=True)}{q}"

    def repl_srcset(match):
        q = match.group("q")
        parts = []
        for part in html.unescape(match.group("val")).split(","):
            part = part.strip()
            if not part:
                continue
            bits = part.split()
            bits[0] = to_proxy(bits[0], base, origin, token, site)
            parts.append(" ".join(bits))
        return f"srcset={q}{html.escape(', '.join(parts), quote=True)}{q}"

    def repl_attr(match):
        attr = match.group("attr")
        q = match.group("q")
        val = html.unescape(match.group("val")).strip()
        new = to_proxy(val, base, origin, token, site)
        return f"{attr}={q}{html.escape(new, quote=True)}{q}"

    def repl_unquoted(match):
        attr = match.group("attr")
        val = html.unescape(match.group("val")).strip()
        new = to_proxy(val, base, origin, token, site)
        return f'{attr}="{html.escape(new, quote=True)}"'

    text = _STYLE_ATTR_RE.sub(repl_style, text)
    text = _SRCSET_RE.sub(repl_srcset, text)
    text = _ATTR_RE.sub(repl_attr, text)
    text = _ATTR_UNQUOTED_RE.sub(repl_unquoted, text)
    return text


def rewrite_script_block(block: str, base: str, origin: str, token: str, site: str) -> str:
    match = re.match(r"(?is)(<script\b[^>]*>)(.*?)(</script\s*>)\Z", block)
    if not match:
        return block
    opening = rewrite_attrs(match.group(1), base, origin, token, site)
    return opening + match.group(2) + match.group(3)


def rewrite_style_block(block: str, base: str, origin: str, token: str, site: str) -> str:
    match = re.match(r"(?is)(<style\b[^>]*>)(.*?)(</style\s*>)\Z", block)
    if not match:
        return block
    opening = rewrite_attrs(match.group(1), base, origin, token, site)
    css = rewrite_css(match.group(2), base, origin, token, site)
    return opening + css + match.group(3)


def prepare_html(text: str, base: str, origin: str, token: str, site: str) -> str:
    """Rewrite resource links so the browser loads them through this viewer."""
    text = _BASE_RE.sub("", text)
    scripts = []
    styles = []

    def hold_script(match):
        scripts.append(match.group(0))
        return f"\x00S{len(scripts) - 1}\x00"

    def hold_style(match):
        styles.append(match.group(0))
        return f"\x00C{len(styles) - 1}\x00"

    text = _SCRIPT_RE.sub(hold_script, text)
    text = _STYLE_RE.sub(hold_style, text)
    text = rewrite_attrs(text, base, origin, token, site)
    for i, block in enumerate(styles):
        text = text.replace(
            f"\x00C{i}\x00",
            rewrite_style_block(block, base, origin, token, site),
        )
    for i, block in enumerate(scripts):
        text = text.replace(
            f"\x00S{i}\x00",
            rewrite_script_block(block, base, origin, token, site),
        )
    base_tag = f'<base href="{html.escape(base, quote=True)}">'
    head = _HEAD_RE.search(text)
    if head:
        text = text[: head.end()] + base_tag + text[head.end() :]
    else:
        text = base_tag + text
    entry = site_for_domain(site)
    if entry and entry.get("id") == "hanime1":
        text = anchor_hanime_form(text) + HANIME_ARTIST_SCRIPT
    if entry and entry.get("id") == "91porn":
        text += AGE_GATE_SCRIPT
    return text


HANIME_ARTIST_SCRIPT = """
<script>
{
  const artist = document.getElementById("video-artist-name");
  const profile = document.getElementById("video-user-avatar")?.closest("a[href]");
  if (artist && profile) artist.href = profile.href;
}
</script>
"""

AGE_GATE_LABELS = ("我已年满18岁", "Yes, I am at least 18 years old", "18 years old")
_AGE_GATE_HREF_RE = re.compile(
    r'<a\b[^>]*href=["\']([^"\']+)["\'][^>]*>(.*?)</a>',
    re.I | re.S,
)


def age_gate_target(html_text: str, base_url: str) -> str:
    """Link the 91porn confirmation points at. Falls back to /index.php."""
    source = html_text or ""
    if not any(label in source for label in AGE_GATE_LABELS):
        return ""
    for match in _AGE_GATE_HREF_RE.finditer(source):
        inner = re.sub(r"<[^>]+>", "", match.group(2))
        if not any(label in inner for label in AGE_GATE_LABELS):
            continue
        href = html.unescape(match.group(1)).strip()
        if href and not href.lower().startswith(("javascript:", "#")):
            return urljoin(base_url, href)
    return urljoin(base_url, "/index.php")


AGE_GATE_SCRIPT = """
<script>
(function () {
  var LABELS = ["我已年满18岁", "Yes, I am at least 18 years old", "18 years old"];
  function original(href) {
    try {
      var parsed = new URL(href, location.href);
      var raw = parsed.searchParams.get("url");
      if (raw) return raw;
      var origin = parsed.searchParams.get("origin");
      if (origin) return origin.replace(/\/$/, "") + "/index.php";
    } catch (err) {}
    return href;
  }
  function go() {
    var links = document.getElementsByTagName("a");
    for (var i = 0; i < links.length; i++) {
      var link = links[i];
      var text = (link.innerText || link.textContent || "");
      var hit = false;
      for (var j = 0; j < LABELS.length; j++) {
        if (text.indexOf(LABELS[j]) !== -1) { hit = true; break; }
      }
      if (!hit) continue;
      var href = link.getAttribute("href") || link.href;
      if (!href) continue;
      location.replace(original(href));
      return true;
    }
    return false;
  }
  if (!go()) {
    var tries = 0;
    var timer = setInterval(function () {
      tries += 1;
      if (go() || tries > 40) clearInterval(timer);
    }, 200);
  }
})();
</script>
"""


_CARD_MARK_RE = re.compile(r'class=["\']thumbnail group["\']', re.I)
_DURATION_RE = re.compile(r"(?<!\d)(\d{1,2}:\d{2}(?::\d{2})?)(?!\d)")


def with_page(url: str, number: int) -> str:
    parts = urlparse(url)
    query = parse_qs(parts.query, keep_blank_values=True)
    query["page"] = [str(number)]
    encoded = urlencode([(key, value) for key, values in query.items() for value in values])
    return urlunparse((parts.scheme, parts.netloc, parts.path, parts.params, encoded, ""))


def page_number(url: str) -> int:
    raw = (parse_qs(urlparse(url).query).get("page") or ["1"])[0]
    return int(raw) if raw.isdigit() and int(raw) > 0 else 1


def _strip_path_page(path: str) -> str:
    path = path or "/"
    path = re.sub(r"/(\d+)/?$", "/", path)
    if not path.endswith("/"):
        path += "/"
    return path


def path_page_number(url: str) -> int:
    match = re.search(r"/(\d+)/?$", urlparse(url).path or "/")
    if not match:
        return 1
    number = int(match.group(1))
    return number if number > 0 else 1


def with_path_page(url: str, number: int) -> str:
    """Page 2 of /latest-updates/ is /latest-updates/2/. The query string stays."""
    parts = urlparse(url)
    path = _strip_path_page(parts.path)
    if number > 1:
        path += str(number) + "/"
    return urlunparse((parts.scheme, parts.netloc, path, parts.params, parts.query, ""))


_WP_PAGE_RE = re.compile(r"/page/(\d+)/?$", re.I)


def wp_page_number(url: str) -> int:
    match = _WP_PAGE_RE.search(urlparse(url).path or "/")
    if not match:
        return 1
    number = int(match.group(1))
    return number if number > 0 else 1


def with_wp_page(url: str, number: int) -> str:
    """Page 2 of / or /?s=q is /page/2/ with the query string kept."""
    parts = urlparse(url)
    path = re.sub(r"/page/\d+/?$", "/", parts.path or "/")
    if not path.endswith("/"):
        path += "/"
    if number > 1:
        path += f"page/{number}/"
    return urlunparse((parts.scheme, parts.netloc, path, parts.params, parts.query, ""))


def max_wp_page(url: str, text: str) -> int:
    numbers = [wp_page_number(url)]
    host = (urlparse(url).netloc or "").lower()
    for raw in re.findall(r'href="([^"]+)"', text or "", re.I):
        href = html.unescape(raw).split("#", 1)[0]
        if href.startswith("http"):
            other = urlparse(href)
            if other.netloc and other.netloc.lower() != host:
                continue
            path = other.path
        elif href.startswith("/"):
            path = href.split("?", 1)[0]
        else:
            continue
        match = _WP_PAGE_RE.search(path or "/")
        if match:
            numbers.append(int(match.group(1)))
    return max(numbers) if numbers else 1


def page_style_for(site_domain: str) -> str:
    entry = site_for_domain(site_domain)
    return str((entry or {}).get("page_style") or "")


def uses_path_pages(site_domain: str) -> bool:
    return page_style_for(site_domain) == "path"


def list_page_number(url: str, site_domain: str) -> int:
    style = page_style_for(site_domain)
    if style == "path":
        return path_page_number(url)
    if style == "wordpress":
        return wp_page_number(url)
    return page_number(url)


def list_with_page(url: str, number: int, site_domain: str) -> str:
    style = page_style_for(site_domain)
    if style == "path":
        return with_path_page(url, number)
    if style == "wordpress":
        return with_wp_page(url, number)
    return with_page(url, number)


def max_path_page(url: str, text: str) -> int:
    parts = urlparse(url)
    base = _strip_path_page(parts.path)
    numbers = [path_page_number(url)]
    for raw in re.findall(r'href="([^"]+)"', text, re.I):
        href = html.unescape(raw).split("#", 1)[0]
        if href.startswith("http"):
            other = urlparse(href)
            if other.netloc and other.netloc.lower() != (parts.netloc or "").lower():
                continue
            path = other.path
        elif href.startswith("/"):
            path = href.split("?", 1)[0]
        else:
            continue
        if _strip_path_page(path) != base:
            continue
        match = re.search(r"/(\d+)/?$", path)
        if match:
            numbers.append(int(match.group(1)))
    return max(numbers) if numbers else 1


def max_list_page(url: str, text: str, site_domain: str) -> int:
    style = page_style_for(site_domain)
    if style == "path":
        return max_path_page(url, text)
    if style == "wordpress":
        return max_wp_page(url, text)
    return max_result_page(url, text)


def max_result_page(url: str, text: str) -> int:
    numbers = [int(n) for n in re.findall(r"[?&](?:amp;)?page=(\d+)", text)]
    numbers.append(page_number(url))
    return max(numbers) if numbers else 1


def is_result_list(url: str, text: str, site: str = "") -> bool:
    """A listing page, including the home page. A single video URL is not one."""
    if video_slug(url):
        return False
    return len(cards_for_page(text, site)) >= 2


_ACTRESS_UL_RE = re.compile(
    r'<ul class="mx-auto grid grid-cols-2[^"]*"[^>]*>(.*?)</ul>',
    re.I | re.S,
)


def extract_actresses(text: str):
    """Round portrait row that some search pages place above the videos."""
    match = _ACTRESS_UL_RE.search(text)
    if not match:
        return []
    items = []
    for part in re.split(r"<li\b", match.group(1), flags=re.I)[1:]:
        href_match = re.search(r'href="(https?://[^"]*?/actresses/[^"]+)"', part, re.I)
        if not href_match:
            continue
        image_match = re.search(
            r'(?:data-src|src)="(https?://[^"]+\.(?:jpg|jpeg|png|webp)(?:\?[^"]*)?)"',
            part,
            re.I,
        )
        name_match = re.search(r"<h4\b[^>]*>(.*?)</h4>", part, re.I | re.S)
        meta_match = re.search(r"<p\b[^>]*>(.*?)</p>", part, re.I | re.S)
        name = html.unescape(re.sub(r"\s+", " ", re.sub(r"<[^>]+>", " ", name_match.group(1) if name_match else ""))).strip()
        meta = html.unescape(re.sub(r"\s+", " ", re.sub(r"<[^>]+>", " ", meta_match.group(1) if meta_match else ""))).strip()
        initial = ""
        if not image_match:
            letter = re.search(r'text-center">\s*([^<]+?)\s*<', part, re.I)
            initial = html.unescape(letter.group(1)).strip() if letter else name[:1]
        items.append({
            "href": html.unescape(href_match.group(1)),
            "img": image_match.group(1) if image_match else "",
            "title": name,
            "meta": meta,
            "initial": initial,
        })
    return items


def extract_cards(text: str):
    items = []
    marks = [match.start() for match in _CARD_MARK_RE.finditer(text)]
    for index, start in enumerate(marks):
        end = marks[index + 1] if index + 1 < len(marks) else start + 8000
        part = text[start:end]
        href = ""
        slug = ""
        for tag in re.finditer(r"<a\b([^>]*)>", part, re.I):
            attrs = tag.group(1)
            href_match = re.search(r'\bhref="(https?://[^"]+)"', attrs, re.I)
            alt_match = re.search(r'\balt="([^"]*)"', attrs, re.I)
            if href_match and not href:
                href = html.unescape(href_match.group(1))
            if href_match and alt_match:
                href = html.unescape(href_match.group(1))
                slug = html.unescape(alt_match.group(1)).strip()
                break
        if not href:
            continue
        if not slug:
            slug = urlparse(href).path.rstrip("/").split("/")[-1]
        image_match = re.search(
            r'data-src="(https?://[^"]+\.(?:jpg|jpeg|png|webp)(?:\?[^"]*)?)"',
            part,
            re.I,
        )
        alts = [
            html.unescape(value).strip()
            for value in re.findall(r'\balt="([^"]*)"', part, re.I)
            if value.strip() and value.strip() != slug
        ]
        if "-" not in slug or not SLUG_RE.fullmatch(slug) or not image_match:
            continue
        duration = _DURATION_RE.search(re.sub(r"<[^>]+>", " ", part))
        items.append({
            "href": href,
            "img": image_match.group(1),
            "title": max(alts, key=len) if alts else slug,
            "slug": slug,
            "meta": duration.group(1) if duration else "",
        })
    return items[:PAGE_SIZE]



def _drop_div_by_id(text: str, element_id: str) -> str:
    """Remove one div, including nested divs, by its id."""
    for needle in (f'id="{element_id}"', f"id='{element_id}'"):
        idx = text.find(needle)
        if idx >= 0:
            break
    else:
        return text
    open_at = text.rfind("<div", 0, idx)
    if open_at < 0:
        return text
    i = open_at
    depth = 0
    lower = text.lower()
    while i < len(text):
        if lower.startswith("<div", i):
            depth += 1
            end = text.find(">", i)
            if end < 0:
                return text
            i = end + 1
            continue
        if lower.startswith("</div>", i):
            depth -= 1
            i += 6
            if depth == 0:
                return text[:open_at] + text[i:]
            continue
        i += 1
    return text


def _drop_balanced(text: str, open_at: int, tag: str, replacement: str = "") -> str:
    """Replace one element, including nested tags of the same name."""
    tag = tag.lower()
    open_token = f"<{tag}"
    close_token = f"</{tag}>"
    lower = text.lower()
    i = open_at
    depth = 0
    while i < len(text):
        if lower.startswith(open_token, i):
            nxt = i + len(open_token)
            if nxt >= len(lower) or not lower[nxt].isalnum():
                depth += 1
                end = text.find(">", i)
                if end < 0:
                    return text
                i = end + 1
                continue
        if lower.startswith(close_token, i):
            depth -= 1
            i += len(close_token)
            if depth == 0:
                return text[:open_at] + replacement + text[i:]
            continue
        i += 1
    return text


def _drop_by_class(text: str, class_name: str, tag: str = "div") -> str:
    pattern = re.compile(
        rf'<{tag}\b[^>]*\bclass="[^"]*\b{re.escape(class_name)}\b[^"]*"',
        re.I,
    )
    while True:
        match = pattern.search(text)
        if not match:
            return text
        updated = _drop_balanced(text, match.start(), tag)
        if updated == text:
            return text
        text = updated
    return text


class HanimePlayerSources(HTMLParser):
    """Read the watch player only; the same document includes video previews."""

    def __init__(self, page_url):
        super().__init__()
        self.page_url = page_url
        self.in_player = False
        self.sources = []

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if tag == "video":
            self.in_player = attrs.get("id") == "player"
        if not self.in_player or tag not in ("video", "source") or not attrs.get("src"):
            return
        url = urljoin(self.page_url, attrs["src"])
        parsed = urlsplit(url)
        if parsed.scheme not in ("http", "https") or not parsed.hostname:
            return
        path = parsed.path.lower()
        mime = (attrs.get("type") or "").lower()
        if mime == "video/mp4" or path.endswith(".mp4"):
            kind = "mp4"
        elif "mpegurl" in mime or path.endswith((".m3u8", ".m3u")):
            kind = "hls"
        else:
            return
        size = attrs.get("size") or ""
        self.sources.append((int(size) if size.isascii() and size.isdigit() else 0, kind, url))

    def handle_endtag(self, tag):
        if tag == "video":
            self.in_player = False


def hanime_player_source(text: str, page_url: str):
    player = HanimePlayerSources(page_url)
    player.feed(text)
    if not player.sources:
        return "", ""
    _, kind, url = max(player.sources, key=lambda item: item[0])
    return kind, url


HANIME_DOWNLOAD_SCRIPT = """
<script>
(() => {
  const panels = document.querySelectorAll(".viewer-watch-download");
  if (!panels.length) return;
  const endpoint = panels[0].dataset.endpoint;
  async function update(start = false) {
    for (const panel of panels) panel.querySelector("button").disabled = true;
    try {
      const folder = start && window.chooseDownloadFolder ? await window.chooseDownloadFolder() : "";
      if (folder === null) return update();
      const response = await fetch(endpoint, start ? {method: "POST", body: new URLSearchParams({folder})} : {});
      const job = await response.json();
      const busy = job.status === "queued" || job.status === "running";
      let note = "";
      if (job.status === "queued") note = "Queued";
      if (job.status === "running") note = job.phase === "combining" ? "Combining…" :
        (job.total ? "Downloading " + job.percent + "%" : "Downloading…");
      if (job.status === "done") note = "Saved to " + job.output;
      if (!job.ok) note = job.detail || "Download failed";
      for (const panel of panels) {
        panel.querySelector("button").disabled = busy;
        panel.querySelector("output").textContent = note;
      }
      if (busy) setTimeout(update, 1500);
    } catch {
      for (const panel of panels) {
        panel.querySelector("button").disabled = false;
        panel.querySelector("output").textContent = "Could not reach the download queue";
      }
    }
  }
  for (const panel of panels) panel.querySelector("button").onclick = () => update(true);
  update();
})();
</script>"""


def hanime_download_controls(text: str, page_url: str, origin: str) -> str:
    parsed = urlsplit(page_url)
    slug = parse_qs(parsed.query).get("v", [""])[0]
    if parsed.path.rstrip("/") != "/watch" or not re.fullmatch(r"[0-9]{1,20}", slug):
        return text
    kind, _ = hanime_player_source(text, page_url)
    endpoint = html.escape(f"{origin}/api/download?site=hanime1&slug={slug}", quote=True)
    control = (
        f'<div class="viewer-watch-download" data-endpoint="{endpoint}">'
        '<button type="button" disabled>Download</button><output aria-live="polite"></output></div>'
        if kind else '<p>Download unavailable for this video.</p>'
    )
    grid = re.search(r"""<div\b[^>]*\bclass=(["'])[^"']*\bsidebar-ad-grid\b[^"']*\1""", text, re.I)
    mobile = control
    if grid:
        replaced = _drop_balanced(text, grid.start(), "div", control)
        if replaced != text:
            text = replaced
            mobile = '<div class="viewer-mobile-download">' + control + '</div>'
    heading = re.search(r"""<h3\b[^>]*\bid=(["'])shareBtn-title\1""", text, re.I)
    if heading:
        text = text[:heading.start()] + mobile + text[heading.start():]
    else:
        text = re.sub(r"</video\s*>", lambda m: m[0] + mobile, text, count=1, flags=re.I)
    return text + """<style>
.viewer-watch-download {margin: 0 0 15px; padding: 12px 0}
.viewer-watch-download button {background: #d43b64; color: white; border: 0; border-radius: 5px;
  font: inherit; font-weight: 600; padding: 9px 22px; cursor: pointer}
.viewer-watch-download button:disabled {opacity: .65; cursor: default}
.viewer-watch-download output {display: block; color: inherit; overflow-wrap: anywhere}
@media (min-width: 992px) {.viewer-mobile-download {display: none}}
</style>""" + (HANIME_DOWNLOAD_SCRIPT if kind else "")


def strip_hanime_nav(text: str) -> str:
    """Drop the Hanime top bar, logo included. The filter row stays."""
    text = text or ""
    text = _drop_div_by_id(text, "main-nav")
    text = _drop_div_by_id(text, "main-nav-home-mobile")
    text = re.sub(
        r'<a\b[^>]*class="[^"]*\bnav-icon\b[^"]*"[^>]*>.*?</a>',
        "",
        text,
        flags=re.I | re.S,
    )
    text = re.sub(
        r'<div style="display: inline-block; position: relative;">\s*'
        r'<input\b[^>]*\bid="query"[^>]*>.*?</div>\s*</div>',
        "",
        text,
        count=1,
        flags=re.I | re.S,
    )
    text = re.sub(
        r'<input\b[^>]*\bid="type"[^>]*>',
        "",
        text,
        count=1,
        flags=re.I,
    )
    text = re.sub(
        r'<div class="dropdown no-select search-nav-opacity scrollable-search-type-button">.*?</div>',
        "",
        text,
        count=1,
        flags=re.I | re.S,
    )
    text = re.sub(
        r'<div class="home-genre-tabs-wrapper search-type-button"[^>]*>.*?</div>',
        "",
        text,
        count=1,
        flags=re.I | re.S,
    )
    arrow = (
        '<svg viewBox="0 0 24 24" width="22" height="22" aria-hidden="true" '
        'style="vertical-align:middle;display:inline-block;fill:currentColor;">'
        '<path d="M7 10l5 5 5-5z"/></svg>'
    )
    text = re.sub(
        r'<(?:i|span)\b[^>]*\bmaterial-icons(?:-outlined)?\b[^>]*>\s*arrow_drop_down\s*</(?:i|span)>',
        arrow,
        text,
        flags=re.I,
    )
    text = re.sub(
        r'<button\b[^>]*\bid="comment-tablink"[^>]*>.*?</button>',
        "",
        text,
        flags=re.I | re.S,
    )
    text = _drop_by_class(text, "video-description-panel")
    text = _drop_by_class(text, "video-buttons-wrapper")
    return _drop_untitled_previews(text)


def _preview_title(block: str) -> str:
    match = re.search(
        r'class="[^"]*\bhome-rows-videos-title\b[^"]*"[^>]*>(.*?)</div>',
        block,
        re.I | re.S,
    )
    if not match:
        return ""
    plain = re.sub(r"<[^>]+>", "", match.group(1))
    return html.unescape(plain).replace("\xa0", " ").strip()


def _drop_untitled_previews(text: str) -> str:
    """Hide a main-page card when its preview has no title text."""

    def keep(match):
        return match.group(0) if _preview_title(match.group(0)) else ""

    return re.sub(
        r'<a\b[^>]*>\s*<div\b[^>]*\bhome-rows-videos-div\b.*?</a>',
        keep,
        text,
        flags=re.I | re.S,
    )


def anchor_hanime_form(text: str) -> str:
    """Keep a GET filter submit on this viewer. The action query would otherwise be replaced."""
    match = re.search(
        r'(<form\b[^>]*\bid="hentai-form"[^>]*\baction=)(["\'])(.*?)(\2)',
        text or "",
        re.I | re.S,
    )
    if not match:
        return text or ""
    action = html.unescape(match.group(3))
    parsed = urlparse(action)
    qs = parse_qs(parsed.query, keep_blank_values=True)
    token = (qs.get("token") or [""])[0]
    origin = (qs.get("origin") or [""])[0]
    target = (qs.get("url") or [""])[0]
    if parsed.path != "/proxy" or not token or not target:
        return text
    bare = urlunparse((parsed.scheme, parsed.netloc, "/proxy", "", "", ""))
    hidden = (
        f'<input type="hidden" name="token" value="{html.escape(token, quote=True)}">'
        f'<input type="hidden" name="origin" value="{html.escape(origin, quote=True)}">'
        f'<input type="hidden" name="url" value="{html.escape(target, quote=True)}">'
    )
    replaced = text[: match.start(3)] + html.escape(bare, quote=True) + text[match.end(3) :]
    form_end = replaced.find(">", match.start())
    if form_end < 0:
        return replaced
    return replaced[: form_end + 1] + hidden + replaced[form_end + 1 :]


def strip_91porn_chrome(text: str) -> str:
    """Drop the ad banners and the site navbar. The card list replaces them."""
    text = re.sub(r'<div class="cont6\b.*?</div>\s*', "", text or "", flags=re.I | re.S)
    text = re.sub(r'<div class="navbar\b.*?</div>\s*<div class="submenu\b.*?</div>\s*</div>', "", text, flags=re.I | re.S)
    text = re.sub(r'<div class="navbar navbar-inverse\b.*?</div>\s*</div>\s*</div>', "", text, flags=re.I | re.S)
    return text


def extract_91porn_cards(text: str, site: str, limit: int) -> list:
    """Cards on 91porn. Each is a well with a view_video.php link."""
    root = (site or "").rstrip("/")
    items = []
    seen = set()
    parts = re.split(r'<div class="well well-sm\b', text or "", flags=re.I)[1:]
    for part in parts:
        window = part[:8000]
        href_match = re.search(r'href="([^"]*?view_video\.php(?:\?|%3[Ff])[^"]*viewkey(?:=|%3[Dd])[^"&]+)', window, re.I)
        if not href_match:
            continue
        href = _abs_site_url(html.unescape(href_match.group(1)), root)
        parsed = urlparse(href)
        key_match = re.search(r"(?:^|[?&])viewkey=([^&]+)", parsed.query, re.I)
        if not key_match:
            continue
        slug = unquote(key_match.group(1)).strip()
        if not slug or slug.lower() in seen:
            continue
        image_match = re.search(
            r'(?:data-src|src)="(https?://[^"]+\.(?:jpg|jpeg|png|webp)(?:\?[^"]*)?)"',
            window,
            re.I,
        )
        title_match = re.search(
            r'<span class="video-title[^"]*">(.*?)</span>',
            window,
            re.I | re.S,
        )
        duration_match = re.search(r'<span class="duration">(.*?)</span>', window, re.I | re.S)
        title = _plain_text(title_match.group(1)) if title_match else slug
        meta = _plain_text(duration_match.group(1)) if duration_match else ""
        vid_match = re.search(r'id="playvthumb_(\d+)"', window, re.I)
        vid = vid_match.group(1) if vid_match else ""
        preview = f"https://vthumb.killcovid2021.com/thumb/{vid}.mp4" if vid else ""
        seen.add(slug.lower())
        items.append({
            "href": href.split("#", 1)[0],
            "img": image_match.group(1) if image_match else "",
            "title": title or slug,
            "slug": slug,
            "meta": meta,
            "preview": preview,
            "facts": _91porn_facts(window),
        })
        if len(items) >= limit:
            break
    remember_91porn_cards(items)
    return items


_PORN91_CARD_LOCK = threading.Lock()
_PORN91_CARDS = {}
_PORN91_CARD_ORDER = []
_PORN91_INFO_RE = re.compile(
    r'<span class="info">\s*(Added|From|Views|Favorites|Comments|添加时间|作者|查看|收藏|留言)\s*:\s*</span>\s*([^<]+)',
    re.I,
)
_PORN91_HIDDEN = {"login to view", "登录可见", "登錄可見", "登录后可见", "登錄後可見"}


def _91porn_facts(window: str) -> list:
    facts = []
    seen = set()
    for match in _PORN91_INFO_RE.finditer(window or ""):
        label = _plain_text(match.group(1)).rstrip(":：")
        value = _plain_text(match.group(2))
        if not label or not value or value.casefold() in _PORN91_HIDDEN or label.casefold() in seen:
            continue
        seen.add(label.casefold())
        facts.append({"label": label, "items": [{"text": value}]})
    return facts


def remember_91porn_cards(items):
    with _PORN91_CARD_LOCK:
        for item in items or []:
            slug = (item.get("slug") or "").strip()
            if not slug:
                continue
            if slug in _PORN91_CARDS:
                try:
                    _PORN91_CARD_ORDER.remove(slug)
                except ValueError:
                    pass
            _PORN91_CARDS[slug] = item
            _PORN91_CARD_ORDER.append(slug)
        while len(_PORN91_CARD_ORDER) > 400:
            _PORN91_CARDS.pop(_PORN91_CARD_ORDER.pop(0), None)


def porn91_card(slug: str):
    with _PORN91_CARD_LOCK:
        item = _PORN91_CARDS.get((slug or "").strip())
        return dict(item) if item else None


def porn91_related(slug: str, limit: int = 12) -> list:
    current = (slug or "").strip().lower()
    with _PORN91_CARD_LOCK:
        ordered = [key for key in reversed(_PORN91_CARD_ORDER) if key.lower() != current]
        return [dict(_PORN91_CARDS[key]) for key in ordered[:limit] if key in _PORN91_CARDS]


def _porn91_host(host: str) -> bool:
    host = (host or "").lower().lstrip(".")
    if not host:
        return False
    names = {"91porn.com", "91porna.com"}
    site = site_by_id("91porn")
    configured = (urlparse((site or {}).get("domain") or "").hostname or "").lower()
    if configured:
        names.add(configured)
    return any(host == name or host.endswith("." + name) for name in names)


def _is_91porn_watch(url: str) -> bool:
    parsed = urlparse(url or "")
    if not _porn91_host(parsed.hostname or ""):
        return False
    return "view_video.php" in (parsed.path or "").lower()


def _host_is_91porn(url: str) -> bool:
    return _porn91_host(urlparse(url or "").hostname or "")


_PORN91_SESSION_LOCK = threading.Lock()
_LOGIN_ERROR_MARKS = (
    "验证码",
    "驗證碼",
    "密码错误",
    "密碼錯誤",
    "用户名或密码",
    "用戶名或密碼",
    "登录失败",
    "登錄失敗",
    "帐号不存在",
    "账号不存在",
    "incorrect password",
    "invalid password",
)
_CAPTCHA_NAMES = {"captcha", "validate", "validatecode", "verify", "vercode", "seccode", "safecode"}
_MEDIA_URL_RE = re.compile(r"https?://[^'\"\s>]+\.(?:mp4|m3u8|m3u)(?:\?[^'\"\s>]*)?", re.I)


def load_porn91_session() -> dict:
    with _PORN91_SESSION_LOCK:
        if not PORN91_SESSION_PATH.is_file():
            return {}
        try:
            data = json.loads(PORN91_SESSION_PATH.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            return {}
        return data if isinstance(data, dict) else {}


def save_porn91_session(data: dict) -> None:
    with _PORN91_SESSION_LOCK:
        tmp = PORN91_SESSION_PATH.with_suffix(".json.tmp")
        tmp.write_text(json.dumps(data, ensure_ascii=False, indent=2), encoding="utf-8")
        tmp.replace(PORN91_SESSION_PATH)


def porn91_logged_in() -> bool:
    data = load_porn91_session()
    cookies = data.get("cookies")
    return bool(data.get("ok") and isinstance(cookies, dict) and cookies)


def porn91_cookie_header() -> str:
    cookies = load_porn91_session().get("cookies") or {}
    if not isinstance(cookies, dict):
        return ""
    parts = []
    for name, value in cookies.items():
        name = str(name or "").strip()
        value = str(value or "")
        if not name or any(ch in name + value for ch in "\r\n;"):
            continue
        parts.append(f"{name}={value}")
    return "; ".join(parts)


def merge_porn91_cookies(updates: dict) -> None:
    if not updates:
        return
    data = load_porn91_session()
    cookies = dict(data.get("cookies") or {})
    for name, value in updates.items():
        name = str(name or "").strip()
        if not name or value is None or any(ch in name for ch in "\r\n;="):
            continue
        cookies[name] = str(value)
    data["cookies"] = cookies
    save_porn91_session(data)


def _set_cookie_pairs(header_text: str) -> dict:
    found = {}
    for line in (header_text or "").splitlines():
        if not line.lower().startswith("set-cookie:"):
            continue
        pair = line.split(":", 1)[1].strip().split(";", 1)[0]
        if "=" not in pair:
            continue
        name, value = pair.split("=", 1)
        name = name.strip()
        if name:
            found[name] = value.strip()
    return found


def _keep_91_session(session) -> None:
    found = {}
    for cookie in session.cookies:
        domain = (cookie.domain or "").lstrip(".").lower()
        if _porn91_host(domain):
            found[cookie.name] = cookie.value
    merge_porn91_cookies(found)


def _cookie_for_url(url: str) -> str:
    if not _host_is_91porn(url):
        return ""
    return porn91_cookie_header()


def porn91_next_path(value: str) -> str:
    """Local viewer path to open after login. Drops anything off this machine."""
    raw = (value or "").strip()
    if not raw:
        return ""
    parsed = urlparse(raw)
    if parsed.scheme or parsed.netloc:
        host = (parsed.hostname or "").lower()
        if parsed.scheme not in ("http", "https") or host not in {"127.0.0.1", "localhost", "::1"}:
            return ""
    if (parsed.path or "") not in ("/proxy", "/api/open"):
        return ""
    location = parsed.path
    if parsed.query:
        location += "?" + parsed.query
    return location


def porn91_login_form(next_url: str, logged_in: bool, message: str = "") -> str:
    note = message or (
        "The saved session did not unlock this video. Log in again to refresh it."
        if logged_in
        else "Log in to load the full video. A successful login is saved on this computer and reused next time."
    )
    nxt = porn91_next_path(next_url)
    return (
        '<form class="login" method="post" action="/api/91porn/login">'
        f"<p>{html.escape(note)}</p>"
        f'<input type="hidden" name="next" value="{html.escape(nxt, quote=True)}">'
        '<label>Username<input name="username" autocomplete="username" required></label>'
        '<label>Password<input name="password" type="password" autocomplete="current-password" required></label>'
        "<button type=\"submit\">Log in</button>"
        "</form>"
    )


def porn91_login_page(next_url: str, message: str) -> str:
    form = porn91_login_form(next_url, porn91_logged_in(), message)
    return f"""<!DOCTYPE html>
<html><head><meta charset="utf-8"><title>Log in</title><style>
body {{ margin: 0; background: #0c0e13; color: #e7edf6; font: 14px/1.4 "Segoe UI", sans-serif; }}
main {{ max-width: 420px; margin: 48px auto; padding: 0 16px; }}
h1 {{ font-size: 18px; }}
form.login {{ display: grid; gap: 8px; padding: 16px; border: 1px solid #2a3140; border-radius: 12px; background: #141820; }}
form.login p {{ margin: 0 0 4px; color: #e6c07b; }}
form.login label {{ display: grid; gap: 4px; color: #8b95a8; font-size: 12px; }}
form.login input {{ height: 36px; padding: 0 10px; border-radius: 8px; border: 1px solid #2a3140; background: #0d1118; color: #e7edf6; font: inherit; }}
form.login button {{ height: 36px; border: 0; border-radius: 8px; background: #4c7dff; color: #fff; font: inherit; font-weight: 700; cursor: pointer; }}
</style></head><body><main><h1>Log in</h1>{form}</main></body></html>"""


def _maybe_decode_blob(raw: str) -> str:
    raw = html.unescape(raw or "")
    if "\\x" in raw or "\\u" in raw:
        try:
            raw = raw.encode("utf-8").decode("unicode_escape")
        except UnicodeError:
            pass
    text = unquote(raw)
    if "<" in text or "http" in text.lower():
        return text
    try:
        import base64
        pad = raw + "=" * (-len(raw) % 4)
        decoded = base64.b64decode(pad).decode("utf-8", "replace")
    except (ValueError, UnicodeError):
        return text
    decoded = unquote(decoded)
    if "http" in decoded.lower() or "<" in decoded:
        return decoded
    return text


def porn91_media_url(text: str) -> str:
    """Full file on a watch page. Thumb previews are not the movie."""
    blobs = [text or ""]
    for match in re.finditer(r"strencode2\(\s*(['\"])(.*?)\1\s*\)", text or "", flags=re.I | re.S):
        blobs.append(_maybe_decode_blob(match.group(2)))
    for match in re.finditer(r"strencode\(\s*(['\"])(.*?)\1\s*\)", text or "", flags=re.I | re.S):
        blobs.append(_maybe_decode_blob(match.group(2)))
    joined = "\n".join(blobs)
    playlist = find_m3u8(joined)
    if playlist and not _is_thumb_media(playlist):
        return playlist
    candidates = []

    def add(url: str) -> None:
        url = html.unescape((url or "").replace("\\/", "/")).strip()
        if not url.lower().startswith("http") or _is_thumb_media(url):
            return
        low = url.lower().split("#", 1)[0]
        if ".mp4" not in low and ".m3u8" not in low and ".m3u" not in low:
            return
        if url not in candidates:
            candidates.append(url)

    for blob in blobs:
        for match in re.finditer(r"<source\b[^>]*\bsrc\s*=\s*(['\"])(.*?)\1", blob, flags=re.I | re.S):
            add(match.group(2))
        for match in re.finditer(r"(?:file|src|video_url)\s*[:=]\s*(['\"])(https?://.*?)\1", blob, flags=re.I):
            add(match.group(2))
        for match in _MEDIA_URL_RE.finditer(blob):
            add(match.group(0))
    full = [url for url in candidates if "preview" not in url.lower()]
    pool = full or candidates
    return pool[0] if pool else ""


def _is_thumb_media(url: str) -> bool:
    low = (url or "").lower()
    return "vthumb." in low or "/thumb/" in low


def _login_fields(page: str):
    forms = re.findall(r"<form\b[^>]*>.*?</form>", page or "", flags=re.I | re.S)
    chosen = ""
    for form in forms:
        if re.search(r"type\s*=\s*['\"]password['\"]", form, flags=re.I):
            chosen = form
            break
    if not chosen:
        return "", {}, ""
    action_match = re.search(r"\baction\s*=\s*['\"]([^'\"]*)['\"]", chosen, flags=re.I)
    action = html.unescape(action_match.group(1)) if action_match else "/login.php"
    fields = {}
    captcha = ""
    tags = re.findall(r"<input\b[^>]*>", chosen, flags=re.I)
    tags += re.findall(r"<button\b[^>]*>", chosen, flags=re.I)
    for tag in tags:
        name_match = re.search(r"\bname\s*=\s*['\"]([^'\"]+)['\"]", tag, flags=re.I)
        if not name_match:
            continue
        name = html.unescape(name_match.group(1))
        type_match = re.search(r"\btype\s*=\s*['\"]([^'\"]+)['\"]", tag, flags=re.I)
        kind = type_match.group(1).lower() if type_match else "text"
        value_match = re.search(r"\bvalue\s*=\s*['\"]([^'\"]*)['\"]", tag, flags=re.I)
        value = html.unescape(value_match.group(1)) if value_match else ""
        if kind in ("submit", "button", "image", "reset"):
            if kind == "submit" and name not in fields:
                fields[name] = value or "登录"
            continue
        if name.lower() in _CAPTCHA_NAMES and not value:
            captcha = "This login form asks for a verification code."
        fields[name] = value
    return action, fields, captcha


def _read_cookie_jar(path: str) -> dict:
    cookies = {}
    try:
        lines = Path(path).read_text(encoding="utf-8", errors="replace").splitlines()
    except OSError:
        return cookies
    for line in lines:
        if not line or line.startswith("#"):
            continue
        parts = line.split("\t")
        if len(parts) >= 7 and parts[5]:
            cookies[parts[5]] = parts[6]
    return cookies


def _curl_exchange(url: str, site: str, jar_path: str, data=None):
    curl = shutil.which("curl") or shutil.which("curl.exe")
    if not curl:
        return None
    host = urlparse(url).hostname or ""
    header_path = tempfile.NamedTemporaryFile(delete=False)
    body_path = tempfile.NamedTemporaryFile(delete=False)
    header_path.close()
    body_path.close()
    command = [
        curl,
        "-s",
        "-L",
        "--ipv4",
        "--max-redirs",
        "8",
        "--max-time",
        "40",
        "--connect-timeout",
        "8",
        "-A",
        UA,
        "-H",
        "Accept: text/html,application/xhtml+xml",
        "-H",
        "Accept-Language: zh-CN,zh;q=0.9,en;q=0.8",
        "-c",
        jar_path,
        "-b",
        jar_path,
        "-D",
        header_path.name,
        "-o",
        body_path.name,
        "-w",
        "%{url_effective}\n%{http_code}",
    ]
    for ip in dns_pins(host):
        command.extend(["--resolve", f"{host}:443:{ip}", "--resolve", f"{host}:80:{ip}"])
    if data is not None:
        command.extend([
            "-H",
            f"Origin: {site}",
            "-H",
            f"Referer: {site.rstrip('/')}/login.php",
            "-H",
            "Content-Type: application/x-www-form-urlencoded",
            "--data",
            urlencode({str(key): str(value) for key, value in data.items()}),
        ])
    command.append(url)
    try:
        completed = subprocess.run(command, capture_output=True, timeout=50, check=False)
        body = Path(body_path.name).read_bytes()
        header_text = Path(header_path.name).read_text(encoding="utf-8", errors="replace")
    except (OSError, subprocess.TimeoutExpired):
        return None
    finally:
        for path in (header_path.name, body_path.name):
            try:
                os.remove(path)
            except OSError:
                pass
    if completed.returncode != 0:
        return None
    lines = [line.strip() for line in completed.stdout.decode("utf-8", "replace").splitlines() if line.strip()]
    if len(lines) < 2 or not lines[-1].isdigit():
        return None
    return int(lines[-1]), body.decode("utf-8", "replace"), lines[-2], header_text


def _login_success(text: str, cookies: dict) -> bool:
    for name, value in (cookies or {}).items():
        if str(name).lower() in {"username", "91username", "userid", "user_id"} and str(value or "").strip():
            return True
    raw = text or ""
    low = raw.lower()
    return "logout.php" in low or "action=logout" in low or "退出" in raw or "登出" in raw


def _login_failure_message(text: str) -> str:
    raw = text or ""
    low = raw.lower()
    if "验证码" in raw or "驗證碼" in raw or "captcha" in low:
        return "The site asked for a verification code."
    for mark in _LOGIN_ERROR_MARKS:
        if mark.lower() in low or mark in raw:
            return "The username or password was not accepted."
    if "just a moment" in low or "challenge-platform" in low:
        return "The site blocked the login request."
    return "Login did not succeed."


def porn91_login(username: str, password: str):
    site = site_by_id("91porn")
    root = ((site or {}).get("domain") or "").rstrip("/")
    if not root:
        return False, "91PORN is not set up."
    username = (username or "").strip()
    if not username or password is None or password == "":
        return False, "Enter a username and password."
    if len(username) > 80 or len(password) > 200:
        return False, "That login is too long."
    host = urlparse(root).hostname or "91porn.com"
    jar = tempfile.NamedTemporaryFile(delete=False)
    jar.close()
    jar_path = jar.name
    try:
        Path(jar_path).write_text(
            "# Netscape HTTP Cookie File\n"
            f".{host}\tTRUE\t/\tFALSE\t0\tlanguage\tcn_CN\n",
            encoding="utf-8",
        )
        opened = _curl_exchange(root + "/login.php", root, jar_path)
        if not opened:
            return False, "Could not open the login page."
        _status, text, final_url, _headers = opened
        action, fields, captcha = _login_fields(text)
        if captcha:
            return False, captcha
        if not action:
            if "just a moment" in text.lower():
                return False, "The site blocked the login request."
            action = "/login.php"
            fields = {"action": "login"}
        for key in list(fields):
            lowered = key.lower()
            if lowered in {"username", "user", "email", "userid"}:
                fields[key] = username
            elif lowered in {"password", "pass", "pwd"}:
                fields[key] = password
        if not any(key.lower() in {"username", "user", "email"} for key in fields):
            fields["username"] = username
        if not any(key.lower() in {"password", "pass", "pwd"} for key in fields):
            fields["password"] = password
        if not any(key.lower() == "action" for key in fields):
            fields["action"] = "login"
        posted = _curl_exchange(urljoin(final_url or (root + "/login.php"), action), root, jar_path, fields)
        if not posted:
            return False, "The login request failed."
        _status, text, _final, header_text = posted
        cookies = _read_cookie_jar(jar_path)
        cookies.update(_set_cookie_pairs(header_text))
        if _login_success(text, cookies):
            save_porn91_session({"ok": True, "username": username, "cookies": cookies})
            return True, ""
        return False, _login_failure_message(text)
    finally:
        try:
            os.remove(jar_path)
        except OSError:
            pass


def build_91porn_watch_page(slug: str, text: str, challenged: bool, site: str, origin: str, token: str) -> str:
    """Details page for one 91porn video. Listing data is used when the watch URL is blocked."""
    cached = porn91_card(slug) or {}
    source = "" if challenged else (text or "")
    if not cached and not source:
        return ""
    title = cached.get("title") or slug
    image = cached.get("img") or ""
    facts = list(cached.get("facts") or [])
    preview = cached.get("preview") or ""
    playlist = ""
    related = []
    if source:
        title = page_title(source, title)
        image = page_image(source) or image
        playlist = find_m3u8(source)
        parsed = _91porn_facts(source.split('class="well well-sm', 1)[0])
        if parsed:
            facts = parsed
        related = [
            item for item in extract_91porn_cards(source, site, 16)
            if (item.get("slug") or "").lower() != (slug or "").lower()
        ]
        if not preview:
            vid = re.search(r'id="playvthumb_(\d+)"', source, re.I)
            if vid:
                preview = f"https://vthumb.killcovid2021.com/thumb/{vid.group(1)}.mp4"
    if not related:
        related = porn91_related(slug, 12)
    media = porn91_media_url(source) if source else ""
    if not media and playlist and not _is_thumb_media(playlist):
        media = playlist
    return render_video_page(
        slug,
        title,
        image,
        bool(media),
        "91porn",
        origin,
        token,
        site,
        facts,
        [],
        related,
        media or preview,
    )


def _plain_text(fragment: str) -> str:
    return html.unescape(re.sub(r"\s+", " ", re.sub(r"<[^>]+>", " ", fragment or ""))).strip()


def _abs_site_url(href: str, site: str) -> str:
    href = html.unescape(href or "").strip()
    root = (site or "").rstrip("/")
    if href.startswith("//"):
        return "https:" + href
    if href.lower().startswith(("http://", "https://")):
        return href
    if href.startswith(("javascript:", "mailto:", "#")):
        return href
    if href.startswith("/"):
        return root + href
    return root + "/" + href.lstrip("./")


_JABLE_IMG_RE = re.compile(
    r'(?P<attr>data-src|\bsrc)="(?P<url>https?://[^"]+\.(?:jpg|jpeg|png|webp)(?:\?[^"]*)?)"',
    re.I,
)


def _jable_cover_url(window: str) -> str:
    """Prefer the lazy-load cover. src is often a blank placeholder."""
    found = []
    for match in _JABLE_IMG_RE.finditer(window or ""):
        url = html.unescape(match.group("url"))
        found.append((match.group("attr").lower(), url))
    for attr, url in found:
        if attr == "data-src" and "placeholder" not in url.lower():
            return url
    for _attr, url in found:
        if "placeholder" not in url.lower():
            return url
    return found[0][1] if found else ""


def extract_jable_cards(text: str, site: str, limit: int) -> list:
    """Cards inside .video-img-box. Ads and tag links are not videos."""
    root = (site or "").rstrip("/")
    host = urlparse(root).netloc.lower()
    items = []
    seen = set()
    parts = re.split(r'<div class="video-img-box\b', text or "", flags=re.I)[1:]
    for part in parts:
        window = part[:12000]
        href_match = re.search(r'href="([^"]*?/videos/[^"]+)"', window, re.I)
        if not href_match:
            continue
        href = _abs_site_url(href_match.group(1), root)
        parsed = urlparse(href)
        if host and parsed.netloc.lower() != host:
            continue
        slug_match = re.search(r"/videos/([^/?#]+)/?", parsed.path, re.I)
        if not slug_match:
            continue
        slug = unquote(slug_match.group(1)).strip()
        if "-" not in slug or not SLUG_RE.fullmatch(slug) or slug.lower() in seen:
            continue
        image = _jable_cover_url(window)
        if not image:
            continue
        title_match = re.search(
            r'<h6\b[^>]*class="[^"]*\btitle\b[^"]*"[^>]*>(.*?)</h6>',
            window,
            re.I | re.S,
        )
        title = _plain_text(title_match.group(1)) if title_match else ""
        label = re.search(
            r'class="label"[^>]*>\s*(\d{1,2}:\d{2}(?::\d{2})?)\s*<',
            window,
            re.I,
        )
        preview_match = re.search(
            r'(?:data-preview|data-src)="(https?://[^"]+\.mp4[^"]*)"',
            window,
            re.I,
        )
        seen.add(slug.lower())
        items.append({
            "href": href.split("#", 1)[0],
            "img": image,
            "title": title or slug,
            "slug": slug,
            "meta": label.group(1) if label else "",
            "preview": html.unescape(preview_match.group(1)) if preview_match else "",
        })
        if len(items) >= limit:
            break
    return items


def cards_for_page(text: str, site: str) -> list:
    entry = site_for_domain(site)
    if entry and entry.get("id") == "jable":
        return extract_jable_cards(text, site, site_page_size(entry))
    if entry and entry.get("id") == "supjav":
        return extract_supjav_cards(text, site, site_page_size(entry))
    if entry and entry.get("id") == "91porn":
        return extract_91porn_cards(text, site, site_page_size(entry))
    return extract_cards(text)


_JABLE_NAV_TITLES = {"選片", "衣著", "身材", "交合", "玩法", "劇情", "角色", "地點", "雜項"}


def _heading_before(text: str, pos: int) -> str:
    window = text[max(0, pos - 900):pos]
    found = list(re.finditer(r"<h[2-4]\b[^>]*>(.*?)</h[2-4]>", window, re.I | re.S))
    if not found:
        return ""
    title = _plain_text(found[-1].group(1))
    if not title or len(title) > 32 or title in _JABLE_NAV_TITLES:
        return ""
    return title


def extract_jable_home(text: str, site: str) -> list:
    """Video rows already on the home page. Each 更多 link opens that list."""
    sections = []
    matches = list(re.finditer(
        r'<a\b[^>]*href="([^"]+)"[^>]*>\s*更多(?:\s|<)',
        text or "",
        re.I,
    ))
    used = set()
    for index, match in enumerate(matches):
        href = _abs_site_url(match.group(1), site)
        parsed = urlparse(href)
        root_host = urlparse((site or "").rstrip("/")).netloc.lower()
        if root_host and parsed.netloc.lower() not in ("", root_host):
            continue
        path = parsed.path or "/"
        if path.rstrip("/") in ("/categories", "/tags", "/models"):
            continue
        end = matches[index + 1].start() if index + 1 < len(matches) else match.end() + 25000
        after = text[match.end():end]
        before = text[max(0, match.start() - 20000):match.start()]
        cards = extract_jable_cards(after, site, 12)
        if len(cards) < 2:
            cards = extract_jable_cards(before, site, 12)
        if len(cards) < 2:
            continue
        key = tuple(item["slug"].lower() for item in cards[:3])
        if key in used:
            continue
        used.add(key)
        title = _heading_before(text, match.start())
        if not title:
            title = path.strip("/").replace("-", " ") or "Videos"
        sections.append({
            "title": title,
            "items": cards,
            "more_href": href.split("#", 1)[0],
        })
        if len(sections) >= 6:
            break
    return sections


def jable_related(text: str, site: str, slug: str) -> list:
    match = re.search(r"<h2\b[^>]*>[^<]*猜你喜歡[^<]*</h2>", text or "", re.I)
    if not match:
        return []
    body = text[match.end():match.end() + 40000]
    nxt = re.search(r"<h2\b", body, re.I)
    if nxt:
        body = body[:nxt.start()]
    current = (slug or "").lower()
    return [item for item in extract_jable_cards(body, site, 16) if item["slug"].lower() != current]


def supjav_preview_url(title: str) -> str:
    """Match a catalogue code to the short clips used by the existing viewer.

    Supjav's numeric post IDs are not media IDs. Use the title rather than
    cover filenames, which can have extra digits for duplicate uploads.
    Unknown codes deliberately keep their cover instead of guessing a clip.
    """
    fc2 = re.search(r"\bFC2[\s_-]*PPV[\s_-]*(\d{5,9})\b", title or "", re.I)
    code = re.search(r"\b([A-Z]{2,12})-(\d{2,7})\b", title or "", re.I)
    if fc2:
        slug = f"fc2-ppv-{fc2.group(1)}"
    elif code:
        slug = code.group(0).lower()
    else:
        return ""
    return f"https://d.surrit.com/{slug}/preview.mp4"


def extract_supjav_cards(text: str, site: str, limit: int) -> list:
    """Cards inside div.post. Watch URLs are /{id}.html."""
    root = (site or "").rstrip("/")
    host = urlparse(root).netloc.lower()
    items = []
    seen = set()
    parts = re.split(r'<div class="post">', text or "", flags=re.I)[1:]
    for part in parts:
        window = part[:8000]
        href_match = re.search(
            r'href="((?:https://[^"]+)?/(?:zh/|en/|ja/)?\d+\.html)"',
            window,
            re.I,
        )
        if not href_match:
            continue
        href = _abs_site_url(href_match.group(1), root)
        parsed = urlparse(href)
        if host and parsed.netloc.lower() not in ("", host):
            continue
        slug = video_slug(href)
        if not slug or slug in seen:
            continue
        image_match = re.search(
            r'<img\b[^>]*class="[^"]*\bthumb\b[^"]*"[^>]*src="([^"]+)"|'
            r'<img\b[^>]*src="([^"]+)"[^>]*class="[^"]*\bthumb\b[^"]*"',
            window,
            re.I,
        )
        image = ""
        if image_match:
            image = html.unescape(image_match.group(1) or image_match.group(2) or "")
        title_match = re.search(
            r"<h3\b[^>]*>\s*<a\b[^>]*>(.*?)</a>",
            window,
            re.I | re.S,
        )
        title = _plain_text(title_match.group(1)) if title_match else ""
        meta_match = re.search(
            r'<div class="meta">\s*([^<]*)<span class="date">\s*([^<]*)</span>',
            window,
            re.I | re.S,
        )
        meta = ""
        if meta_match:
            meta = " · ".join(
                bit for bit in (_plain_text(meta_match.group(1)), _plain_text(meta_match.group(2))) if bit
            )
        seen.add(slug)
        items.append({
            "href": href.split("#", 1)[0],
            "img": image,
            "title": title or slug,
            "slug": slug,
            "meta": meta,
            "preview": supjav_preview_url(title),
        })
        if len(items) >= limit:
            break
    return items


def supjav_related(text: str, site: str, slug: str) -> list:
    match = re.search(r"You May Also Like", text or "", re.I)
    if not match:
        return extract_supjav_cards(text, site, 16)
    body = text[match.end():]
    current = (slug or "").lower()
    return [item for item in extract_supjav_cards(body, site, 16) if item["slug"].lower() != current]


def extract_supjav_facts(text: str, site: str) -> list:
    match = re.search(r'<div class="cats">', text or "", re.I)
    if not match:
        return []
    window = text[match.end():match.end() + 4000]
    close = window.lower().find("</div>")
    if close >= 0:
        window = window[:close]
    items = []
    seen = set()
    root = (site or "").rstrip("/")
    for tag in re.finditer(r'<a\b[^>]*href="([^"]+)"[^>]*>(.*?)</a>', window, re.I | re.S):
        href = _abs_site_url(tag.group(1), root)
        path = urlparse(href).path.lower()
        if not any(bit in path for bit in ("/category/", "/tag/", "/maker/", "/cast/")):
            continue
        label = _plain_text(tag.group(2))
        if not label or label.lower() in seen:
            continue
        seen.add(label.lower())
        items.append({"text": label, "href": href.split("#", 1)[0]})
        if len(items) >= 12:
            break
    if not items:
        return []
    return [{"label": "Tags", "items": items}]


def supjav_playlist(text: str, site: str) -> str:
    """Resolve the first working server embed to a playlist URL."""
    tokens = []
    for raw in re.findall(r'class="btn-server[^"]*"[^>]*data-link="([^"]+)"', text or "", re.I):
        token = html.unescape(raw).strip()
        if _SUPJAV_TOKEN_RE.fullmatch(token) and token not in tokens:
            tokens.append(token)
    for token in tokens[:3]:
        embed = f"{_SUPJAV_PLAYER}?c={quote(token[::-1], safe='')}"
        try:
            _status, body, content_type, _final = fetch_upstream(embed, "text/html", site)
        except FetchError:
            continue
        html_text = decode_body(body, content_type)
        playlist = find_m3u8(html_text)
        if playlist:
            return playlist
    return ""


def extract_jable_facts(text: str, site: str) -> list:
    """Tag links under the video title, not the header tag cloud."""
    mark = text.find("<h4")
    if mark < 0:
        return []
    window = text[mark:mark + 12000]
    items = []
    seen = set()
    for match in re.finditer(r'<a\b[^>]*href="([^"]+)"[^>]*>(.*?)</a>', window, re.I | re.S):
        href = _abs_site_url(match.group(1), site)
        path = urlparse(href).path.lower()
        if "/tags/" not in path and "/categories/" not in path:
            continue
        label = _plain_text(match.group(2))
        if not label or len(label) > 24 or label in seen:
            continue
        seen.add(label)
        items.append({"text": label, "href": href.split("#", 1)[0]})
        if len(items) >= 24:
            break
    if not items:
        return []
    return [{"label": "標籤", "items": items}]


_VIDEO_PATH_RE = re.compile(r"/(?:dm\d+/)?cn/([^/]+)/?$", re.I)
_JABLE_VIDEO_PATH_RE = re.compile(r"/videos/([^/]+)/?$", re.I)
_SUPJAV_VIDEO_PATH_RE = re.compile(r"/(?:(?:zh|en|ja)/)?(\d+)\.html$", re.I)
_SUPJAV_TOKEN_RE = re.compile(r"^[0-9a-f]{32,256}$", re.I)
_SUPJAV_PLAYER = "https://lk1.supremejav.com/supjav.php"
_PACKER_RE = re.compile(
    r"\}\(\s*'((?:\\'|[^'])*)'\s*,\s*(\d+)\s*,\s*(\d+)\s*,\s*'((?:\\'|[^'])*)'\.split\('\|'\)"
)
_M3U8_RE = re.compile(r"https?://[^\\'\"\s>]+\.m3u8[^\\'\"\s>]*", re.I)


def video_slug(url: str) -> str:
    """Slug from /cn/{title}, /videos/{slug}/, /{id}.html, or view_video.php?viewkey=."""
    parsed = urlparse(url)
    key_match = re.search(r"(?:^|[?&])viewkey=([^&]+)", parsed.query or "", re.I)
    if key_match and "view_video.php" in (parsed.path or "").lower():
        slug = unquote(key_match.group(1)).strip()
        return slug if slug else ""
    path = unquote(parsed.path)
    html_match = _SUPJAV_VIDEO_PATH_RE.search(path)
    if html_match:
        slug = html_match.group(1).strip()
        return slug if SLUG_RE.fullmatch(slug) else ""
    match = _VIDEO_PATH_RE.search(path) or _JABLE_VIDEO_PATH_RE.search(path)
    if not match:
        return ""
    slug = match.group(1).strip()
    if "-" not in slug or not SLUG_RE.fullmatch(slug):
        return ""
    return slug


def _unpack_packer(payload: str, radix: int, keywords: str) -> str:
    words = keywords.split("|")

    def repl(match):
        token = match.group(0)
        try:
            index = int(token, radix)
        except ValueError:
            return token
        if 0 <= index < len(words) and words[index]:
            return words[index]
        return token

    return re.sub(r"[0-9A-Za-z]+", repl, payload)


def find_m3u8(text: str) -> str:
    """First playlist URL on a video page. Master playlist wins over a variant."""
    found = []
    for match in _PACKER_RE.finditer(text):
        radix = int(match.group(2))
        if not 2 <= radix <= 36:
            continue
        unpacked = _unpack_packer(match.group(1), radix, match.group(4))
        found.extend(_M3U8_RE.findall(unpacked))
    found.extend(_M3U8_RE.findall(text))
    ordered = []
    for raw in found:
        url = html.unescape(raw.replace("\\/", "/")).strip()
        parsed = urlparse(url)
        if parsed.scheme in ("http", "https") and parsed.netloc and url not in ordered:
            ordered.append(url)
    for url in ordered:
        if urlparse(url).path.lower().endswith("playlist.m3u8"):
            return url
    return ordered[0] if ordered else ""


def page_title(text: str, fallback: str) -> str:
    match = re.search(
        r'<meta[^>]+property=["\']og:title["\'][^>]*content=["\']([^"\']*)["\']',
        text,
        re.I,
    )
    if not match:
        match = re.search(
            r'<meta[^>]+content=["\']([^"\']*)["\'][^>]+property=["\']og:title["\']',
            text,
            re.I,
        )
    if not match:
        match = re.search(r"<title[^>]*>(.*?)</title>", text, re.I | re.S)
    if not match:
        return fallback
    title = html.unescape(re.sub(r"\s+", " ", re.sub(r"<[^>]+>", " ", match.group(1)))).strip()
    return title or fallback


def page_image(text: str) -> str:
    match = re.search(
        r'<meta[^>]+property=["\']og:image["\'][^>]*content=["\']([^"\']+)["\']',
        text,
        re.I,
    )
    if not match:
        match = re.search(
            r'<meta[^>]+content=["\']([^"\']+)["\'][^>]+property=["\']og:image["\']',
            text,
            re.I,
        )
    if not match:
        match = re.search(
            r'class="player-wrap"[^>]*url\((https?://[^)]+)\)',
            text,
            re.I,
        )
    if not match:
        return ""
    return html.unescape(match.group(1)).strip()


def site_id_for_domain(domain: str) -> str:
    domain = (domain or "").rstrip("/")
    for site in SITES:
        if (site.get("domain") or "").rstrip("/") == domain:
            return site["id"]
    return ""


def split_card_meta(meta: str):
    """Duration stays on the thumbnail. Any other note stays under the title."""
    text = re.sub(r"\s+", " ", meta or "").strip()
    if not text:
        return "", ""
    clock = ""
    flags = []
    for bit in (part.strip() for part in text.split("·")):
        if bit and not clock and re.fullmatch(r"\d{1,3}:\d{2}(?::\d{2})?", bit):
            clock = bit
        elif bit:
            flags.append(bit)
    return clock, " · ".join(flags)


def render_result_cards(items, viewer_origin: str, token: str, site: str) -> str:
    rows = []
    for item in items:
        slug = item["slug"]
        selectable = bool(SLUG_RE.fullmatch(slug or ""))
        entry = site_for_domain(site)
        if entry and entry.get("id") in ("jable", "supjav"):
            watch = item.get("href") or (watch_page_url(site, slug) if selectable else "")
        elif selectable:
            watch = watch_page_url(site, slug)
        else:
            watch = item.get("href") or ""
        href = to_proxy(watch, watch, viewer_origin, token, site) if watch else ""
        preview_url = item.get("preview") or ""
        if not preview_url and (not entry or entry.get("id") == "missav"):
            preview_url = f"https://d.surrit.com/{quote(slug, safe='-_.')}/preview.mp4"
        preview = to_proxy(preview_url, preview_url, viewer_origin, token, site) if preview_url else ""
        image = ""
        if item.get("img"):
            src = to_proxy(item["img"], item["img"], viewer_origin, token, site)
            image = f'<img alt="" src="{html.escape(src, quote=True)}">'
        title = html.escape(item.get("title") or slug)
        clock, flag = split_card_meta(item.get("meta") or "")
        duration = f'<span class="time">{html.escape(clock)}</span>' if clock else ""
        meta = f'<span class="meta">{html.escape(flag)}</span>' if flag else ""
        pick = '<button type="button" class="pick" aria-pressed="false" aria-label="Select"></button>' if selectable else ""
        inner = (
            "<span class=\"thumb\">{image}<video muted loop playsinline preload=\"none\"></video>"
            "{duration}<span class=\"badge\" hidden></span></span>"
            "<span class=\"title\">{title}</span>{meta}"
        ).format(image=image, duration=duration, title=title, meta=meta)
        if href:
            body = f'<a class="view" href="{html.escape(href, quote=True)}">{inner}</a>'
        else:
            body = f'<div class="view">{inner}</div>'
        rows.append(
            "<li class=\"card\" data-slug=\"{slug}\" data-preview=\"{preview}\">{body}{pick}</li>".format(
                slug=html.escape(slug, quote=True),
                preview=html.escape(preview, quote=True),
                body=body,
                pick=pick,
            )
        )
    return "".join(rows)


def render_ordered_list(items, page_url: str, source_html: str, viewer_origin: str, token: str, site: str, people=None, sections=None) -> str:
    people = people or []
    entry = site_for_domain(site)
    page_cap = site_page_size(entry)
    current = list_page_number(page_url, site)
    found = max_list_page(page_url, source_html, site)
    if found > current:
        last = min(found, MAX_LIST_PAGES)
    elif (
        len(items) >= page_cap
        and current < MAX_LIST_PAGES
        and not sections
        and page_style_for(site) not in ("wordpress",)
    ):
        # The home page still accepts ?page= even when the HTML has no page links.
        last = current + 1
    else:
        last = current
    people_rows = []
    for person in people:
        href = to_proxy(person["href"], person["href"], viewer_origin, token, site)
        if person["img"]:
            src = to_proxy(person["img"], person["img"], viewer_origin, token, site)
            face = f'<img alt="" src="{html.escape(src, quote=True)}">'
        else:
            face = f'<span class="letter">{html.escape(person["initial"] or "?")}</span>'
        meta = f'<span class="count">{html.escape(person["meta"])}</span>' if person["meta"] else ""
        people_rows.append(
            "<li><a href=\"{href}\"><span class=\"avatar\">{face}</span>"
            "<span class=\"name\">{title}</span>{meta}</a></li>".format(
                href=html.escape(href, quote=True),
                face=face,
                title=html.escape(person["title"]),
                meta=meta,
            )
        )
    people_html = f'<ul class="people">{"".join(people_rows)}</ul>' if people_rows else ""
    cards_html = render_result_cards(items, viewer_origin, token, site)

    def page_anchor(number, label):
        target = list_with_page(page_url, number, site)
        href = to_proxy(target, target, viewer_origin, token, site)
        return f'<a class="page" href="{html.escape(href, quote=True)}">{html.escape(label)}</a>'

    nav = []
    if items:
        if current > 1:
            nav.append(page_anchor(current - 1, "Previous"))
        nav.append(f'<span class="here">Page {current}</span>')
        if last > current:
            nav.append(page_anchor(current + 1, "Next"))
        summary = f"{len(items)} videos · page {current}"
    elif sections:
        summary = "Home"
    else:
        summary = f"{len(people)} results"
    nav_html = "".join(nav)
    site_id = site_id_for_domain(site)
    batch = ""
    if (items or sections) and site_id:
        batch = (
            f'<button type="button" id="download-selected" data-site="{html.escape(site_id, quote=True)}" hidden>'
            'Download selected</button><span id="batch-note"></span>'
        )
    section_blocks = []
    for section in sections or []:
        block_cards = render_result_cards(section.get("items") or [], viewer_origin, token, site)
        if not block_cards:
            continue
        more = ""
        more_href = section.get("more_href") or ""
        if more_href:
            proxied = to_proxy(more_href, more_href, viewer_origin, token, site)
            more = f'<a class="more" href="{html.escape(proxied, quote=True)}">More</a>'
        recomm = section.get("recomm") or ""
        if not more and recomm and site_id and _RECOMM_ID_RE.fullmatch(recomm):
            more_count = max(1, min(int(section.get("more") or 8), 24))
            more = (
                f'<button type="button" class="more" data-recomm="{html.escape(recomm, quote=True)}" '
                f'data-site="{html.escape(site_id, quote=True)}" data-count="{more_count}" '
                f'data-locale="{html.escape(page_locale(source_html, page_url), quote=True)}">Load more</button>'
            )
        section_blocks.append(
            f'<section class="recs"><h2>{html.escape(section.get("title") or "")}</h2>'
            f'<ol>{block_cards}</ol>{more}</section>'
        )
    sections_html = "".join(section_blocks)
    pager = f'<footer class="pager"><nav>{nav_html}</nav></footer>' if nav else ""
    return f"""<!DOCTYPE html>
<html><head><meta charset="utf-8"><style>
body {{ margin: 0; background: #0c0e13; color: #e7edf6; font: 12px/1.35 "Segoe UI", sans-serif; }}
header, footer.pager {{
  display: flex; gap: 12px; align-items: center; justify-content: space-between;
  padding: 10px 36px; font-weight: 650; font-size: 13px;
}}
header {{
  position: sticky; top: 0; z-index: 3;
  background: rgba(12, 14, 19, 0.92); border-bottom: 1px solid #2a3140;
  backdrop-filter: blur(10px);
}}
footer.pager {{ justify-content: center; padding-bottom: 22px; }}
nav {{ display: flex; gap: 8px; align-items: center; font-weight: 550; }}
a.page, .here {{
  border: 1px solid #2a3140; border-radius: 4px; padding: 4px 12px; text-decoration: none; color: inherit;
}}
a.page:hover {{ border-color: #6b93ff; color: #d6e2ff; }}
.here {{ background: #243044; }}
ol {{
  display: grid;
  grid-template-columns: repeat(2, minmax(0, 1fr));
  gap: 28px 36px;
  list-style: none;
  margin: 0;
  padding: 20px 36px;
}}
@media (min-width: 700px) {{
  ol {{ grid-template-columns: repeat(3, minmax(0, 1fr)); }}
}}
@media (min-width: 1100px) {{
  ol {{ grid-template-columns: repeat(4, minmax(0, 1fr)); }}
}}
ol .card {{ position: relative; min-width: 0; }}
a.view, .view {{
  display: flex; flex-direction: column; gap: 6px; min-width: 0;
  color: inherit; text-decoration: none;
}}
.thumb {{
  position: relative; width: 100%; aspect-ratio: 16 / 9; overflow: hidden;
  border-radius: 10px; background: #1a1f2b;
}}
.thumb img, .thumb video {{
  width: 100%; height: 100%; object-fit: cover; background: #1a1f2b; display: block;
  transition: transform 0.2s ease;
}}
.thumb video {{ position: absolute; inset: 0; z-index: 1; display: none; background: #000; }}
ol .card:hover video.preview-playing {{ display: block; }}
ol .card:hover .thumb img {{ transform: scale(1.04); }}
.time {{
  position: absolute; z-index: 2; right: 6px; bottom: 6px;
  border-radius: 4px; padding: 1px 5px; background: rgba(0, 0, 0, 0.78); color: #fff;
  font-size: 11px; font-weight: 700;
}}
.badge {{
  position: absolute; z-index: 2; right: 6px; top: 6px;
  border-radius: 999px; padding: 2px 7px; background: #d97706; color: #fff;
  font-size: 11px; font-weight: 700;
}}
.badge.queued {{ background: #4c7dff; }}
.badge.done {{ background: #0f7a3d; }}
.badge.failed {{ background: #b42318; }}
button.pick {{
  position: absolute; z-index: 4; left: 8px; top: 8px;
  width: 22px; height: 22px; padding: 0; border-radius: 6px; cursor: pointer;
  border: 2px solid #fff; background: rgba(0, 0, 0, 0.45);
}}
ol .card.selected button.pick {{ border-color: #d97706; background: #d97706; }}
ol .card.selected button.pick::after {{
  content: ""; display: block; width: 5px; height: 9px; margin: 1px auto 0;
  border: solid #fff; border-width: 0 2px 2px 0; transform: rotate(45deg);
}}
ol .card.selected .thumb {{ box-shadow: 0 0 0 2px #d97706; }}
#download-selected {{
  border: 0; border-radius: 4px; padding: 5px 12px; background: #d97706; color: #fff;
  font: inherit; font-size: 12px; font-weight: 700; cursor: pointer;
}}
#download-selected:disabled {{ opacity: 0.6; cursor: default; }}
#batch-note {{ color: #8b95a8; font-weight: 550; font-size: 12px; }}
.recs {{ margin: 8px 0 18px; }}
.recs h2 {{ margin: 16px 36px 0; font-size: 16px; }}
.recs ol {{ padding-top: 8px; }}
button.more, a.more {{
  display: block; margin: 0 auto 8px; border: 0; background: transparent;
  color: #8eb0ff; font: inherit; font-weight: 650; cursor: pointer;
  text-align: center; text-decoration: none;
}}
button.more:disabled {{ opacity: 0.6; }}
.title {{
  display: -webkit-box;
  -webkit-line-clamp: 2;
  -webkit-box-orient: vertical;
  overflow: hidden;
  font-size: 12px;
  font-weight: 600;
  line-height: 1.35;
}}
.meta {{ display: block; margin-top: 2px; color: #8b95a8; font-weight: 400; font-size: 11px; }}
ul.people {{
  display: grid;
  grid-template-columns: repeat(2, minmax(0, 1fr));
  gap: 16px 10px;
  list-style: none;
  margin: 0;
  padding: 14px 10px 6px;
  text-align: center;
}}
@media (min-width: 700px) {{
  ul.people {{ grid-template-columns: repeat(3, minmax(0, 1fr)); }}
}}
@media (min-width: 1100px) {{
  ul.people {{ grid-template-columns: repeat(6, minmax(0, 1fr)); }}
}}
ul.people a {{
  display: flex;
  flex-direction: column;
  align-items: center;
  gap: 6px;
  min-width: 0;
  text-decoration: none;
  color: inherit;
}}
.avatar {{
  width: 72px;
  height: 72px;
  border-radius: 999px;
  overflow: hidden;
  background: #5e81ac;
  color: #fff;
  display: grid;
  place-items: center;
}}
.avatar img {{ width: 100%; height: 100%; object-fit: cover; object-position: top; display: block; }}
.letter {{ font-size: 22px; font-weight: 650; line-height: 1; }}
ul.people .name {{
  display: block;
  max-width: 100%;
  overflow: hidden;
  text-overflow: ellipsis;
  white-space: nowrap;
  font-size: 12px;
  font-weight: 600;
}}
ul.people .count {{ color: #8b95a8; font-size: 11px; }}
</style></head>
<body data-site="{html.escape(site_id, quote=True)}">
<header><span>{html.escape(summary)}</span><nav>{nav_html}{batch}</nav></header>
{people_html}
{"<ol>" + cards_html + "</ol>" if cards_html else ""}
{sections_html}
{pager}
<script>
function bindCard(card) {{
  if (card.dataset.bound) return;
  card.dataset.bound = "1";
  const video = card.querySelector("video");
  video.addEventListener("playing", () => {{
    if (card.matches(":hover")) video.classList.add("preview-playing");
    else video.pause();
  }});
  video.addEventListener("error", () => video.classList.remove("preview-playing"));
  card.addEventListener("mouseenter", () => {{
    if (!card.dataset.preview) return;
    if (!video.getAttribute("src")) video.src = card.dataset.preview;
    const play = video.play();
    if (play) play.catch(() => video.classList.remove("preview-playing"));
  }});
  card.addEventListener("mouseleave", () => {{
    video.classList.remove("preview-playing");
    video.pause();
    try {{ video.currentTime = 0; }} catch (err) {{}}
  }});
  const pick = card.querySelector("button.pick");
  if (!pick) return;
  pick.addEventListener("click", (event) => {{
    event.preventDefault();
    event.stopPropagation();
    const on = card.classList.toggle("selected");
    pick.setAttribute("aria-pressed", on ? "true" : "false");
    pick.setAttribute("aria-label", on ? "Selected" : "Select");
    const count = document.querySelectorAll("li.card.selected").length;
    const batch = document.getElementById("download-selected");
    if (!batch) return;
    batch.hidden = count === 0;
    batch.textContent = count ? "Download selected (" + count + ")" : "Download selected";
  }});
}}
document.querySelectorAll("li.card").forEach(bindCard);
document.querySelectorAll("button.more").forEach((button) => {{
  button.addEventListener("click", async () => {{
    const list = button.previousElementSibling;
    if (!list) return;
    button.disabled = true;
    try {{
      const res = await fetch("/api/home-more", {{
        method: "POST",
        headers: {{ "Content-Type": "application/x-www-form-urlencoded" }},
        body: new URLSearchParams({{
          site: button.dataset.site,
          recomm: button.dataset.recomm,
          count: button.dataset.count || "8",
          locale: button.dataset.locale || "cn"
        }})
      }});
      const data = await res.json();
      if (!data.ok || !data.html) {{
        button.hidden = true;
        return;
      }}
      const holder = document.createElement("div");
      holder.innerHTML = "<ol>" + data.html + "</ol>";
      holder.querySelectorAll("li.card").forEach((card) => {{
        list.appendChild(card);
        bindCard(card);
      }});
      if (data.recomm) button.dataset.recomm = data.recomm;
      else button.hidden = true;
      button.disabled = false;
    }} catch (err) {{
      button.disabled = false;
    }}
  }});
}});
const batch = document.getElementById("download-selected");
if (batch) {{
  batch.addEventListener("click", async () => {{
    const note = document.getElementById("batch-note");
    const slugs = Array.from(document.querySelectorAll("li.card.selected")).map((card) => card.dataset.slug);
    if (!slugs.length) return;
    batch.disabled = true;
    note.textContent = "Queuing " + slugs.length + "…";
    let folder = "";
    try {{
      const info = await fetch("/api/folders");
      const data = await info.json();
      folder = data.path || "";
    }} catch (err) {{
      folder = "";
    }}
    if (window.chooseDownloadFolder) {{
      folder = await window.chooseDownloadFolder(folder);
      if (folder === null) {{ batch.disabled = false; note.textContent = ""; return; }}
    }}
    let started = 0;
    let failed = 0;
    for (const slug of slugs) {{
      try {{
        const res = await fetch("/api/download", {{
          method: "POST",
          headers: {{ "Content-Type": "application/x-www-form-urlencoded" }},
          body: new URLSearchParams({{ site: batch.dataset.site, slug, folder }})
        }});
        const data = await res.json();
        if (data.ok) started += 1;
        else failed += 1;
      }} catch (err) {{
        failed += 1;
      }}
    }}
    note.textContent = "Queued " + started + (folder ? " to " + folder : "") + (failed ? " · " + failed + " failed" : "");
    batch.disabled = false;
  }});
}}
const listSite = document.body.dataset.site;
function paintDownloads(jobs) {{
  const mine = {{}};
  (jobs || []).forEach((job) => {{
    if (job.site === listSite) mine[job.slug] = job;
  }});
  document.querySelectorAll("li.card").forEach((card) => {{
    const badge = card.querySelector(".badge");
    if (!badge) return;
    const job = mine[card.dataset.slug];
    if (!job) {{
      badge.hidden = true;
      badge.textContent = "";
      return;
    }}
    badge.hidden = false;
    badge.className = "badge " + job.status;
    const retry = job.retries ? " " + job.retries + "/" + (job.retry_limit || 3) : "";
    if (job.status === "running") {{
      badge.textContent = job.phase === "combining" ? "Combining" : (job.total ? "Downloading " + job.percent + "%" : "Downloading");
    }} else if (job.status === "queued") {{
      badge.textContent = "Queued" + retry;
    }} else if (job.status === "done") {{
      badge.textContent = "Done";
    }} else {{
      badge.textContent = "Failed";
    }}
  }});
}}
async function refreshDownloads() {{
  try {{
    const res = await fetch("/api/downloads");
    const data = await res.json();
    if (data.ok) paintDownloads(data.jobs);
  }} catch (err) {{}}
  setTimeout(refreshDownloads, 2000);
}}
if (listSite) refreshDownloads();
</script>
</body></html>"""


def extract_video_facts(text: str):
    """Labelled details under the video: date, code, title, and linked names."""
    mark = text.find("发行日期")
    if mark < 0:
        return []
    start = text.rfind('<div class="space-y-2">', 0, mark)
    if start < 0:
        return []
    depth = 0
    index = start
    end = start
    while index < len(text):
        next_open = text.find("<div", index)
        next_close = text.find("</div>", index)
        if next_close < 0:
            break
        if next_open != -1 and next_open < next_close:
            depth += 1
            index = next_open + 4
        else:
            depth -= 1
            index = next_close + 6
            if depth == 0:
                end = index
                break
    facts = []
    for part in re.split(r'<div class="text-secondary">', text[start:end])[1:]:
        close = part.find("</div>")
        body = part[:close] if close >= 0 else part
        label_match = re.search(r"<span>(.*?)</span>", body, re.S)
        if not label_match:
            continue
        label = html.unescape(re.sub(r"<[^>]+>", "", label_match.group(1))).strip().rstrip(":：")
        rest = body[label_match.end():]
        items = []
        position = 0
        for match in re.finditer(
            r'<a\b([^>]*)>(.*?)</a>|<time\b[^>]*>(.*?)</time>|<span\b[^>]*>(.*?)</span>',
            rest,
            re.I | re.S,
        ):
            gap = re.sub(r"\s+", " ", html.unescape(re.sub(r"<[^>]+>", "", rest[position:match.start()]))).strip()
            if gap == ",":
                gap = ", "
            if gap:
                items.append({"text": gap})
            if match.group(1) is not None:
                href_match = re.search(r'\bhref="([^"]*)"', match.group(1), re.I)
                name = re.sub(r"\s+", " ", html.unescape(re.sub(r"<[^>]+>", "", match.group(2)))).strip()
                href = html.unescape(href_match.group(1)).strip() if href_match else ""
                if name or href:
                    items.append({"text": name, "href": href})
            else:
                value = re.sub(
                    r"\s+",
                    " ",
                    html.unescape(re.sub(r"<[^>]+>", "", match.group(3) or match.group(4) or "")),
                ).strip()
                if value:
                    items.append({"text": value})
            position = match.end()
        tail = re.sub(r"\s+", " ", html.unescape(re.sub(r"<[^>]+>", "", rest[position:]))).strip()
        if tail:
            items.append({"text": tail})
        if label and items:
            facts.append({"label": label, "items": items})
    return facts


def format_clock(seconds) -> str:
    try:
        total = int(float(seconds))
    except (TypeError, ValueError):
        return ""
    if total < 0:
        return ""
    hours, rem = divmod(total, 3600)
    minutes, secs = divmod(rem, 60)
    return f"{hours}:{minutes:02d}:{secs:02d}"


def page_locale(text: str, url: str) -> str:
    match = re.search(r"locale:\s*'([A-Za-z]{2,12})'", text)
    if match:
        return match.group(1)
    part = urlparse(url).path.strip("/").split("/", 1)[0]
    if part in ("cn", "en", "ja", "zh"):
        return part
    return "cn"


_APP_SCRIPT_RE = re.compile(
    r'src="(https?://[^"]+/build/assets/app\.[A-Za-z0-9]+\.js)"',
    re.I,
)
_RECOMBEE_CLIENT_RE = re.compile(
    r'ApiClient\(\s*"([^"]+)"\s*,\s*"([^"]+)"\s*,\s*\{baseUri:\s*"([^"]+)"'
)
_RECOMBEE_CACHE = {}
_RECOMBEE_LOCK = threading.Lock()
_RECOMBEE_USER = str(uuid.uuid4())


def recombee_client(page_html: str, site: str):
    """Public recommendation client named in the page's own script."""
    match = _APP_SCRIPT_RE.search(page_html or "")
    if not match:
        return None
    script_url = match.group(1)
    with _RECOMBEE_LOCK:
        cached = _RECOMBEE_CACHE.get(script_url)
    if cached:
        return cached
    import requests

    try:
        assert_public_url(script_url)
        resp = requests.get(
            script_url,
            headers={
                "User-Agent": UA,
                "Accept": "*/*",
                "Origin": site,
                "Referer": site + "/",
            },
            timeout=(8, 20),
        )
    except (FetchError, requests.exceptions.RequestException):
        return None
    if resp.status_code != 200:
        return None
    found = _RECOMBEE_CLIENT_RE.search(resp.text)
    if not found or not re.fullmatch(r"[A-Za-z0-9.-]+", found.group(3)):
        return None
    client = (found.group(1), found.group(2), found.group(3))
    with _RECOMBEE_LOCK:
        _RECOMBEE_CACHE[script_url] = client
    return client


_RECOMBEE_SITE = {}
_RECOMM_ID_RE = re.compile(r"^[A-Za-z0-9-]{16,80}$")


def _recombee_batch(client, requests_list, distinct=True):
    database, token, host = client
    payload = {"requests": requests_list}
    if distinct:
        payload["distinctRecomms"] = True
    stamp = int(time.time())
    signed = f"/{database}/batch/?frontend_timestamp={stamp}"
    sign = hmac.new(token.encode(), signed.encode(), hashlib.sha1).hexdigest()
    url = f"https://{host}{signed}&frontend_sign={sign}"
    import requests

    try:
        assert_public_url(f"https://{host}/")
        resp = requests.post(
            url,
            json=payload,
            headers={
                "User-Agent": UA,
                "Accept": "application/json",
                "Content-Type": "application/json",
            },
            timeout=(8, 12),
        )
        data = resp.json()
    except (FetchError, requests.exceptions.RequestException, ValueError):
        return None
    if not isinstance(data, list):
        return None
    return data


def _part_json(part):
    if isinstance(part, dict) and isinstance(part.get("json"), dict):
        return part["json"]
    return {}


def _title_key(locale: str) -> str:
    return "title" if locale == "ja" else f"title_{locale}"


def _card_meta(values, locale: str) -> str:
    bits = []
    clock = format_clock(values.get("duration"))
    if clock:
        bits.append(clock)
    if locale == "cn" and values.get("has_chinese_subtitle"):
        bits.append("中文字幕")
    elif values.get("has_english_subtitle"):
        bits.append("英文字幕")
    elif values.get("is_uncensored_leak"):
        bits.append("无码影片")
    elif values.get("has_chinese_subtitle"):
        bits.append("中文字幕")
    return " · ".join(bits)


def _items_from_recomms(recomms, title_key: str, seen, locale: str):
    items = []
    if not isinstance(recomms, list):
        return items
    for rec in recomms:
        if not isinstance(rec, dict):
            continue
        item_id = str(rec.get("id") or "").strip()
        if not SLUG_RE.fullmatch(item_id) or "-" not in item_id or item_id.lower() in seen:
            continue
        seen.add(item_id.lower())
        values = rec.get("values") if isinstance(rec.get("values"), dict) else {}
        name = re.sub(r"\s+", " ", str(values.get(title_key) or "")).strip()
        code = item_id.upper()
        items.append({
            "slug": item_id,
            "title": f"{code} {name}".strip() if name else code,
            "img": f"https://d.surrit.com/{quote(item_id, safe='-_.')}/cover-t.jpg",
            "meta": _card_meta(values, locale),
        })
    return items


def fetch_recommendations(page_html: str, site: str, slug: str, locale: str):
    """Side list (13) and bottom grid (16) for this video. Ads are not included."""
    client = recombee_client(page_html, site)
    if not client:
        return [], []
    title_key = _title_key(locale)
    fields = [title_key, "duration"]

    def one(scenario, count):
        return {
            "method": "POST",
            "path": f"/recomms/items/{quote(slug, safe='')}/items/",
            "params": {
                "targetUserId": _RECOMBEE_USER,
                "count": count,
                "scenario": scenario,
                "cascadeCreate": True,
                "returnProperties": True,
                "includedProperties": fields,
            },
        }

    data = _recombee_batch(client, [
        one("desktop-watch-next-side", 13),
        one("desktop-watch-next-bottom", 16),
    ])
    if not data:
        return [], []
    lists = []
    seen = {slug.lower()}
    for part in data:
        lists.append(_items_from_recomms(_part_json(part).get("recomms"), title_key, seen, locale))
    while len(lists) < 2:
        lists.append([])
    return lists[0], lists[1]


def _json_object_at(text: str, mark: int):
    start = text.find("{", mark)
    if start < 0:
        return {}
    depth = 0
    for index in range(start, min(len(text), start + 200000)):
        char = text[index]
        if char == "{":
            depth += 1
        elif char == "}":
            depth -= 1
            if depth == 0:
                try:
                    data = json.loads(text[start:index + 1])
                except json.JSONDecodeError:
                    return {}
                return data if isinstance(data, dict) else {}
    return {}


def _page_number_setting(text: str, name: str, default: int, limit: int) -> int:
    match = re.search(rf"window\.{name}\s*=\s*(\d+)", text or "")
    if not match:
        return default
    return max(1, min(int(match.group(1)), limit))


def _genre_map(text: str) -> dict:
    match = re.search(r"window\.genreMap\s*=\s*\{", text or "")
    if not match:
        return {}
    data = _json_object_at(text, match.end() - 1)
    return {str(key): str(value) for key, value in data.items() if isinstance(value, str)}


def _home_heading(locale: str) -> str:
    if locale == "cn":
        return "推荐给你"
    if locale == "ja":
        return "おすすめ"
    return "Recommended"


def recombee_for_site(site_dict):
    domain = (site_dict.get("domain") or "").rstrip("/")
    if not domain:
        return None
    with _RECOMBEE_LOCK:
        cached = _RECOMBEE_SITE.get(domain)
    if cached:
        return cached
    home = site_dict.get("home") or "/"
    if not home.startswith("/"):
        home = "/" + home
    try:
        status, body, content_type, _final = fetch_upstream(domain + home, "text/html", domain)
    except FetchError:
        return None
    if status >= 400 or not looks_like_html(content_type, body):
        return None
    client = recombee_client(decode_body(body, content_type), domain)
    if client:
        with _RECOMBEE_LOCK:
            _RECOMBEE_SITE[domain] = client
    return client


def _user_items_request(user_id: str, count: int, scenario: str, fields, item_filter="", logic=None):
    params = {
        "count": count,
        "scenario": scenario,
        "cascadeCreate": True,
        "returnProperties": True,
        "includedProperties": fields,
    }
    if item_filter:
        params["filter"] = item_filter
    if logic:
        params["logic"] = logic
    return {
        "method": "POST",
        "path": f"/recomms/users/{quote(user_id, safe='')}/items/",
        "params": params,
    }


def fetch_home_sections(page_html: str, site: str, locale: str):
    """Recommendation rows under the home grid. Ad frames are left out."""
    client = recombee_client(page_html, site)
    if not client:
        return []
    with _RECOMBEE_LOCK:
        _RECOMBEE_SITE[site.rstrip("/")] = client
    rows = _page_number_setting(page_html, "recommendedRows", 4, 8)
    count = _page_number_setting(page_html, "recommendedQuantity", 4, 24)
    names = _genre_map(page_html)
    title_key = _title_key(locale)
    fields = [
        title_key,
        "duration",
        "has_chinese_subtitle",
        "has_english_subtitle",
        "is_uncensored_leak",
    ]
    segments = _recombee_batch(client, [{
        "method": "POST",
        "path": f"/recomms/users/{quote(_RECOMBEE_USER, safe='')}/item-segments/",
        "params": {
            "count": max(rows - 1, 1),
            "scenario": "desktop-home-segments",
            "cascadeCreate": True,
        },
    }], distinct=False)
    segment_ids = []
    if segments:
        for rec in _part_json(segments[0]).get("recomms") or []:
            if isinstance(rec, dict) and rec.get("id"):
                segment_ids.append(str(rec["id"]))
    segment_ids = segment_ids[: max(rows - 1, 0)]
    requests_list = [
        _user_items_request(
            _RECOMBEE_USER,
            count,
            "desktop-home-recommended",
            fields,
            logic={"name": "missav:personal", "settings": {"spotlightVideoIds": []}},
        )
    ]
    for segment_id in segment_ids:
        safe_id = segment_id.replace("\\", "\\\\").replace('"', '\\"')
        requests_list.append(_user_items_request(
            _RECOMBEE_USER,
            count,
            "desktop-home-segment-items",
            fields,
            item_filter=f'"{safe_id}" in \'genres\'',
        ))
    data = _recombee_batch(client, requests_list)
    if not data:
        return []
    sections = []
    seen = set()
    for index, part in enumerate(data):
        blob = _part_json(part)
        items = _items_from_recomms(blob.get("recomms"), title_key, seen, locale)
        if not items:
            continue
        if index == 0:
            heading = _home_heading(locale)
        else:
            segment_id = segment_ids[index - 1] if index - 1 < len(segment_ids) else ""
            heading = names.get(segment_id) or segment_id or _home_heading(locale)
        sections.append({
            "title": heading,
            "items": items,
            "recomm": str(blob.get("recommId") or ""),
            "more": count * 2,
        })
    return sections


def fetch_more_items(client, recomm_id: str, count: int, locale: str):
    if not _RECOMM_ID_RE.fullmatch(recomm_id or ""):
        return [], ""
    data = _recombee_batch(client, [{
        "method": "POST",
        "path": f"/recomms/next/items/{quote(recomm_id, safe='')}",
        "params": {"count": count},
    }], distinct=False)
    if not data:
        return [], ""
    blob = _part_json(data[0])
    items = _items_from_recomms(blob.get("recomms"), _title_key(locale), set(), locale)
    return items, str(blob.get("recommId") or "")


def render_video_facts(facts, viewer_origin: str, token: str, site: str) -> str:
    rows = []
    for fact in facts:
        bits = []
        for item in fact["items"]:
            text = html.escape(item.get("text") or "")
            href = item.get("href") or ""
            if href:
                proxied = to_proxy(href, href, viewer_origin, token, site)
                bits.append(f'<a href="{html.escape(proxied, quote=True)}">{text}</a>')
            else:
                bits.append(text)
        rows.append(
            f'<div class="fact"><span class="k">{html.escape(fact["label"])}</span>'
            f'<span class="v">{"".join(bits)}</span></div>'
        )
    if not rows:
        return ""
    return f'<section class="facts">{"".join(rows)}</section>'


def render_watch_items(items, viewer_origin: str, token: str, site: str) -> str:
    rows = []
    for item in items:
        slug = item["slug"]
        entry = site_for_domain(site)
        if entry and entry.get("id") in ("jable", "supjav"):
            watch = item.get("href") or watch_page_url(site, slug)
        else:
            watch = watch_page_url(site, slug)
        href = to_proxy(watch, watch, viewer_origin, token, site)
        preview_url = item.get("preview") or ""
        if not preview_url and (not entry or entry.get("id") == "missav"):
            preview_url = f"https://d.surrit.com/{quote(slug, safe='-_.')}/preview.mp4"
        preview = to_proxy(preview_url, preview_url, viewer_origin, token, site) if preview_url else ""
        image = ""
        if item.get("img"):
            src = to_proxy(item["img"], item["img"], viewer_origin, token, site)
            image = f'<img alt="" src="{html.escape(src, quote=True)}">'
        clock, flag = split_card_meta(item.get("meta") or "")
        duration = f'<span class="time">{html.escape(clock)}</span>' if clock else ""
        meta = f'<span class="meta">{html.escape(flag)}</span>' if flag else ""
        rows.append(
            "<li><a href=\"{href}\" data-preview=\"{preview}\">"
            "<span class=\"thumb\">{image}<video muted loop playsinline preload=\"none\"></video>{duration}</span>"
            "<span class=\"copy\"><span class=\"title\">{title}</span>{meta}</span></a></li>".format(
                href=html.escape(href, quote=True),
                preview=html.escape(preview, quote=True),
                image=image,
                duration=duration,
                title=html.escape(item.get("title") or slug),
                meta=meta,
            )
        )
    return "".join(rows)


def render_video_page(
    slug: str,
    title: str,
    image: str,
    ready: bool,
    site_id: str,
    viewer_origin: str,
    token: str,
    site: str,
    facts=None,
    side=None,
    bottom=None,
    player_url: str = "",
    notice: str = "",
) -> str:
    poster = ""
    cover = ""
    if image:
        src = to_proxy(image, image, viewer_origin, token, site)
        poster = f' poster="{html.escape(src, quote=True)}"'
        cover = f'<img alt="" src="{html.escape(src, quote=True)}">'
    if site_id == "91porn" and player_url:
        src = to_proxy(player_url, player_url, viewer_origin, token, site)
        player = (
            f'<div class="player"><video controls playsinline preload="metadata" '
            f'src="{html.escape(src, quote=True)}"{poster}></video></div>'
        )
    elif site_id in ("jable", "supjav", "91porn"):
        player = f'<div class="player">{cover}</div>'
    else:
        media_url = player_url if player_url and "preview" not in player_url.lower() else ""
        if media_url:
            src = to_proxy(media_url, media_url, viewer_origin, token, site)
            preload = "none" if ".m3u8" in media_url.lower() else "metadata"
            player = (
                f'<div class="player"><video controls playsinline preload="{preload}" '
                f'src="{html.escape(src, quote=True)}"{poster}></video></div>'
            )
        else:
            preview_url = f"https://d.surrit.com/{quote(slug, safe='-_.')}/preview.mp4"
            preview = to_proxy(preview_url, preview_url, viewer_origin, token, site)
            player = (
                f'<div class="player"><video controls playsinline preload="none" '
                f'src="{html.escape(preview, quote=True)}"{poster}></video></div>'
            )
    root = (site or "").rstrip("/")
    home_path = "/"
    for entry in SITES:
        if (entry.get("domain") or "").rstrip("/") == root:
            home_path = entry.get("home") or "/"
            break
    if not str(home_path).startswith("/"):
        home_path = "/" + str(home_path)
    home_url = root + home_path
    home_href = html.escape(to_proxy(home_url, home_url, viewer_origin, token, site), quote=True)
    heading = html.escape(title or slug)
    if ready and site_id:
        action = (
            '<div class="actions">'
            f'<button type="button" id="download" data-site="{html.escape(site_id, quote=True)}" '
            f'data-slug="{html.escape(slug, quote=True)}">Download</button>'
            '<button type="button" id="change-folder" class="ghost">Save to <span id="save-path"></span></button>'
            '</div>'
            '<div id="meter" hidden><i></i></div>'
            '<p id="job"></p>'
            '<section id="picker" hidden>'
            '<p class="k">Choose a folder</p>'
            '<div id="drives"></div>'
            '<div id="crumb"></div>'
            '<ul id="dirs"></ul>'
            '<p id="picker-note"></p>'
            '</section>'
        )
    elif ready:
        action = '<p class="ready">Download ready</p><p id="job">This tab cannot start a download.</p>'
    elif site_id == "91porn":
        action = '<p id="job"></p>'
    else:
        action = '<p class="missing">No playlist link on this page</p><p id="job"></p>'
    side_html = ""
    if side:
        side_html = (
            '<aside><h2>Up next</h2><ol class="side">'
            + render_watch_items(side, viewer_origin, token, site)
            + "</ol></aside>"
        )
    bottom_html = ""
    if bottom:
        bottom_html = (
            '<section class="related"><h2>Related</h2><ol class="bottom">'
            + render_watch_items(bottom, viewer_origin, token, site)
            + "</ol></section>"
        )
    hover = ""
    if side or bottom:
        hover = """
<script>
document.querySelectorAll("a[data-preview]").forEach((link) => {
  const video = link.querySelector("video");
  video.addEventListener("playing", () => {
    if (link.matches(":hover")) video.classList.add("preview-playing");
    else video.pause();
  });
  video.addEventListener("error", () => video.classList.remove("preview-playing"));
  link.addEventListener("mouseenter", () => {
    if (!link.dataset.preview) return;
    if (!video.getAttribute("src")) video.src = link.dataset.preview;
    const play = video.play();
    if (play) play.catch(() => video.classList.remove("preview-playing"));
  });
  link.addEventListener("mouseleave", () => {
    video.classList.remove("preview-playing");
    video.pause();
    try { video.currentTime = 0; } catch (err) {}
  });
});
</script>"""
    hls = ""
    if player_url and ".m3u8" in player_url.lower():
        hls = (
            '<script src="https://cdn.jsdelivr.net/npm/hls.js@1.5.17/dist/hls.min.js"></script>'
            "<script>(function(){var video=document.querySelector('.player video');"
            "if(!video||!window.Hls||!Hls.isSupported())return;"
            "var src=video.getAttribute('src');if(!src)return;video.removeAttribute('src');"
            "var player=new Hls({enableWorker:false});"
            "player.loadSource(src);player.attachMedia(video);})();</script>"
        )
    return f"""<!DOCTYPE html>
<html><head><meta charset="utf-8"><style>
body {{ margin: 0; background: #0c0e13; color: #e7edf6; font: 14px/1.4 "Segoe UI", sans-serif; }}
main {{ max-width: 1280px; margin: 0 auto; padding: 14px 16px 28px; }}
.navline {{ display: flex; gap: 14px; align-items: center; margin: 0 0 10px; }}
.navline a, button.text {{ color: #8eb0ff; text-decoration: none; font-weight: 650; font-size: 13px; }}
button.text {{ border: 0; background: transparent; padding: 0; cursor: pointer; }}
.stage {{ display: grid; grid-template-columns: minmax(0, 1fr); gap: 18px; }}
@media (min-width: 960px) {{
  .stage {{ grid-template-columns: minmax(0, 1fr) 340px; align-items: start; }}
}}
.player {{ background: #000; border-radius: 12px; overflow: hidden; aspect-ratio: 16 / 9; }}
.player video, .player img {{ width: 100%; height: 100%; object-fit: contain; background: #000; display: block; }}
h1 {{ font-size: 18px; line-height: 1.35; margin: 12px 0 8px; }}
h2 {{ font-size: 16px; margin: 0 0 10px; }}
.ready {{ color: #8fcaa8; font-weight: 650; margin: 0 0 10px; }}
.missing {{ color: #e6c07b; margin: 0; }}
.actions {{ display: flex; flex-wrap: wrap; gap: 10px 16px; align-items: center; margin: 8px 0; }}
#download {{
  border: 0; border-radius: 999px; height: 40px; padding: 0 18px; background: #4c7dff; color: #fff;
  font: inherit; font-weight: 700; cursor: pointer;
}}
#download:disabled {{ opacity: 0.6; cursor: default; }}
button.ghost {{
  border: 0; background: transparent; color: #c5cedd; font: inherit; cursor: pointer;
  text-align: left; padding: 0; max-width: 100%;
}}
#save-path {{ font-weight: 650; word-break: break-all; }}
#meter {{ height: 4px; margin: 8px 0; border-radius: 999px; background: #2a3140; overflow: hidden; }}
#meter[hidden] {{ display: none; }}
#meter i {{ display: block; height: 100%; width: 0; background: #d97706; }}
#job {{ min-height: 1.2em; margin: 6px 0 0; color: #8b95a8; font-size: 13px; }}
#picker {{
  margin: 10px 0 12px; padding: 12px; border: 1px solid #2a3140; border-radius: 12px; background: #141820;
}}
#picker[hidden] {{ display: none; }}
#drives, #crumb {{ display: flex; flex-wrap: wrap; gap: 6px; margin: 0 0 8px; }}
button.drive, button.crumb, #dirs button {{
  border: 1px solid #2a3140; border-radius: 8px; background: #0d1118; color: #e7edf6;
  font: inherit; font-weight: 550; padding: 6px 10px; cursor: pointer;
}}
button.drive.here, button.crumb.here {{ border-color: #6b93ff; color: #d6e2ff; }}
#dirs {{
  list-style: none; margin: 0 0 8px; padding: 0; max-height: 240px; overflow: auto;
  border: 1px solid #2a3140; border-radius: 10px; background: #0d1118;
}}
#dirs button {{
  display: block; width: 100%; text-align: left; border: 0; border-radius: 0;
  border-bottom: 1px solid #2a3140;
}}
#dirs button:hover {{ background: #1c2433; }}
#picker-note {{ margin: 0; min-height: 1.2em; color: #e6c07b; font-size: 13px; }}
.facts {{
  display: grid; gap: 6px; margin: 12px 0 0; padding: 12px;
  border: 1px solid #2a3140; border-radius: 12px; background: #141820; font-size: 13px;
}}
.fact {{ display: grid; grid-template-columns: 4.5em minmax(0, 1fr); gap: 8px; }}
.k {{ color: #8b95a8; }}
.v {{ min-width: 0; line-height: 1.45; }}
.v a {{ color: #8eb0ff; text-decoration: none; }}
.v a:hover {{ text-decoration: underline; }}
form.login {{
  display: grid; gap: 8px; max-width: 360px; margin: 8px 0 12px; padding: 12px;
  border: 1px solid #2a3140; border-radius: 12px; background: #141820;
}}
form.login p {{ margin: 0 0 4px; color: #e6c07b; }}
form.login label {{ display: grid; gap: 4px; color: #8b95a8; font-size: 12px; }}
form.login input {{
  height: 36px; padding: 0 10px; border-radius: 8px; border: 1px solid #2a3140;
  background: #0d1118; color: #e7edf6; font: inherit;
}}
form.login button {{
  height: 36px; border: 0; border-radius: 8px; background: #4c7dff; color: #fff;
  font: inherit; font-weight: 700; cursor: pointer;
}}
.related {{ margin-top: 22px; }}
ol {{ list-style: none; margin: 0; padding: 0; }}
ol a {{ min-width: 0; text-decoration: none; color: inherit; }}
.thumb {{ position: relative; width: 100%; aspect-ratio: 16 / 9; overflow: hidden; border-radius: 8px; background: #1a1f2b; }}
.thumb img, .thumb video {{ width: 100%; height: 100%; object-fit: cover; background: #1a1f2b; display: block; }}
.thumb video {{ position: absolute; inset: 0; display: none; background: #000; }}
ol a:hover video.preview-playing {{ display: block; }}
.time {{
  position: absolute; z-index: 2; right: 4px; bottom: 4px;
  border-radius: 4px; padding: 1px 4px; background: rgba(0, 0, 0, 0.78); color: #fff;
  font-size: 11px; font-weight: 700;
}}
ol .title {{
  display: -webkit-box; -webkit-line-clamp: 2; -webkit-box-orient: vertical;
  overflow: hidden; font-size: 12px; font-weight: 600; line-height: 1.35;
}}
ol .meta {{ display: block; margin-top: 2px; color: #8b95a8; font-weight: 400; font-size: 11px; }}
ol.side {{ display: grid; gap: 10px; }}
ol.side a {{ display: grid; grid-template-columns: 160px minmax(0, 1fr); gap: 8px; align-items: center; }}
ol.bottom {{
  display: grid; grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 12px 10px;
}}
ol.bottom a {{ display: flex; flex-direction: column; gap: 6px; }}
@media (min-width: 700px) {{
  ol.bottom {{ grid-template-columns: repeat(3, minmax(0, 1fr)); }}
}}
@media (min-width: 1100px) {{
  ol.bottom {{ grid-template-columns: repeat(4, minmax(0, 1fr)); }}
}}
</style></head>
<body>
<main>
<div class="stage">
<div class="primary">
<p class="navline"><a href="{home_href}">Home</a><button type="button" id="back" class="text" data-home="{home_href}">Back</button></p>
{player}
<h1>{heading}</h1>
{notice}
{action}
{render_video_facts(facts or [], viewer_origin, token, site)}
</div>
{side_html}
</div>
{bottom_html}
</main>
{hover}
<script>
const button = document.getElementById("download");
const job = document.getElementById("job");
let savePath = "";
const pickerNote = document.getElementById("picker-note");
const back = document.getElementById("back");
if (back) {{
  back.addEventListener("click", () => {{
    if (history.length > 1) history.back();
    else if (back.dataset.home) location.href = back.dataset.home;
  }});
}}
const changeFolder = document.getElementById("change-folder");
const picker = document.getElementById("picker");
if (changeFolder && picker) {{
  changeFolder.addEventListener("click", () => {{
    picker.hidden = !picker.hidden;
  }});
}}
const meter = document.getElementById("meter");
const meterFill = meter ? meter.querySelector("i") : null;
function setMeter(on, percent) {{
  if (!meter || !meterFill) return;
  meter.hidden = !on;
  meterFill.style.width = Math.max(0, Math.min(100, percent || 0)) + "%";
}}
function addButton(parent, className, label, path, current) {{
  const item = document.createElement("button");
  item.type = "button";
  item.className = className + (current ? " here" : "");
  item.textContent = label;
  item.addEventListener("click", () => loadFolders(path));
  parent.appendChild(item);
}}
async function loadFolders(path) {{
  if (pickerNote) pickerNote.textContent = "";
  try {{
    const query = path ? "?path=" + encodeURIComponent(path) : "";
    const res = await fetch("/api/folders" + query);
    const data = await res.json();
    if (!data.ok) {{
      if (pickerNote) pickerNote.textContent = data.detail || "Could not open that folder";
      return;
    }}
    savePath = data.path || "";
    const shown = document.getElementById("save-path");
    if (shown) shown.textContent = savePath;
    const drives = document.getElementById("drives");
    const crumb = document.getElementById("crumb");
    const dirs = document.getElementById("dirs");
    if (drives) {{
      drives.replaceChildren();
      (data.drives || []).forEach((drive) => addButton(drives, "drive", drive, drive, savePath.toLowerCase().startsWith(String(drive).toLowerCase())));
    }}
    if (crumb) {{
      crumb.replaceChildren();
      (data.crumbs || []).forEach((bit) => addButton(crumb, "crumb", bit.name, bit.path, bit.path === savePath));
    }}
    if (dirs) {{
      dirs.replaceChildren();
      const rows = data.dirs || [];
      if (!rows.length) {{
        const empty = document.createElement("li");
        empty.textContent = "No folders in this path";
        dirs.appendChild(empty);
      }}
      rows.forEach((entry) => {{
        const line = document.createElement("li");
        addButton(line, "dir", entry.name, entry.path, false);
        dirs.appendChild(line);
      }});
    }}
  }} catch (err) {{
    if (pickerNote) pickerNote.textContent = "Could not read folders";
  }}
}}
if (button && job) {{
  const site = button.dataset.site;
  const slug = button.dataset.slug;
  const query = "site=" + encodeURIComponent(site) + "&slug=" + encodeURIComponent(slug);
  loadFolders("");
  function show(data) {{
    const retry = data.retries ? " · retry " + data.retries + " of " + (data.retry_limit || 3) : "";
    if (data.status === "queued") {{
      job.textContent = "Queued" + retry;
      button.disabled = true;
      setMeter(true, 8);
      return true;
    }}
    if (data.status === "running") {{
      if (data.phase === "combining") {{
        job.textContent = "Combining…" + retry;
        setMeter(true, 100);
      }} else if (data.total) {{
        job.textContent = "Downloading " + data.percent + "% · " + data.done + "/" + data.total + retry;
        setMeter(true, data.percent || 0);
      }} else {{
        job.textContent = "Downloading…" + retry;
        setMeter(true, 8);
      }}
      button.disabled = true;
      return true;
    }}
    if (data.status === "done") {{
      job.textContent = "Saved to " + (data.output || "downloads");
      button.disabled = false;
      button.textContent = "Download";
      setMeter(false, 0);
      return false;
    }}
    if (data.status === "failed" || data.ok === false) {{
      job.textContent = data.detail || "Download failed";
      button.disabled = false;
      setMeter(false, 0);
      return false;
    }}
    return false;
  }}
  async function refresh() {{
    try {{
      const res = await fetch("/api/download?" + query);
      const data = await res.json();
      if (show(data)) setTimeout(refresh, 2000);
    }} catch (err) {{
      job.textContent = "Could not read download status";
      button.disabled = false;
    }}
  }}
  button.addEventListener("click", async () => {{
    button.disabled = true;
    job.textContent = "Starting download…";
    if (picker) picker.hidden = true;
    try {{
      const folder = window.chooseDownloadFolder ? await window.chooseDownloadFolder(savePath) : savePath;
      if (folder === null) {{ button.disabled = false; job.textContent = ""; return; }}
      const body = new URLSearchParams({{ site, slug, folder }});
      const res = await fetch("/api/download", {{
        method: "POST",
        headers: {{ "Content-Type": "application/x-www-form-urlencoded" }},
        body
      }});
      const data = await res.json();
      if (show(data)) setTimeout(refresh, 2000);
    }} catch (err) {{
      job.textContent = "Could not start download";
      button.disabled = false;
    }}
  }});
  refresh();
}}
</script>
{hls}
</body></html>"""


def media_type(content_type: str) -> str:
    return content_type.split(";", 1)[0].strip().lower()


def looks_like_html(content_type: str, body: bytes) -> bool:
    mt = media_type(content_type)
    if "html" in mt or "xhtml" in mt:
        return True
    sample = body[:256].lstrip().lower()
    return sample.startswith((b"<!doctype html", b"<html", b"<head", b"<body"))


def looks_like_css(content_type: str, url: str) -> bool:
    if "text/css" in media_type(content_type):
        return True
    return urlparse(url).path.lower().endswith(".css")


def classify(content_type: str, url: str, body: bytes) -> str:
    if looks_like_html(content_type, body):
        return "html"
    mt = media_type(content_type)
    path = urlparse(url).path.lower()
    if mt.startswith("image/") or path.endswith(
        (".png", ".jpg", ".jpeg", ".gif", ".webp", ".svg", ".ico", ".avif")
    ):
        return "image"
    if mt.startswith("video/") or path.endswith((".mp4", ".webm", ".ogg")):
        return "video"
    if mt.startswith("audio/") or path.endswith((".mp3", ".m4a", ".wav", ".aac")):
        return "audio"
    return "text"


def decode_body(body: bytes, content_type: str) -> str:
    match = _CHARSET_RE.search(content_type or "")
    encoding = match.group(1) if match else ""
    if not encoding:
        sniff = _CHARSET_RE.search(body[:4096].decode("ascii", errors="ignore"))
        encoding = sniff.group(1) if sniff else "utf-8"
    try:
        return body.decode(encoding, errors="replace")
    except LookupError:
        return body.decode("utf-8", errors="replace")


def safe_content_type(value: str, fallback: str) -> str:
    cleaned = (value or "").replace("\r", "").replace("\n", "").strip()
    if not cleaned or len(cleaned) > 200:
        return fallback
    return cleaned


def read_limited(resp) -> bytes:
    chunks = []
    total = 0
    try:
        for chunk in resp.iter_content(64 * 1024):
            if not chunk:
                continue
            total += len(chunk)
            if total > MAX_BYTES:
                raise FetchError("This response is larger than 20 MB")
            chunks.append(chunk)
    finally:
        resp.close()
    return b"".join(chunks)


def is_cloudflare_challenge(status: int, headers, body: bytes) -> bool:
    if status not in (403, 503):
        return False
    if (headers.get("Cf-Mitigated") or "").lower() == "challenge":
        return True
    sample = body[:12000].lower()
    return b"just a moment" in sample or b"challenge-platform" in sample or b"cf-mitigated" in sample


def system_a_records(host: str):
    host = (host or "").strip(".").lower()
    if not host:
        return []
    found = []
    try:
        infos = socket.getaddrinfo(host, 443, type=socket.SOCK_STREAM)
    except socket.gaierror:
        return []
    for info in infos:
        try:
            ip = ipaddress.ip_address(info[4][0])
        except (ValueError, TypeError, IndexError):
            continue
        if ip.version != 4 or blocked_ip(ip):
            continue
        text = str(ip)
        if text not in found:
            found.append(text)
    return found


def doh_a_records(host: str):
    """A records from public DNS. Local DNS for this host is often wrong."""
    host = (host or "").strip(".").lower()
    if not host or len(host) > 253:
        return []
    now = time.time()
    with _DOH_LOCK:
        cached = _DOH_CACHE.get(host)
        if cached and cached[0] > now:
            return list(cached[1])
    curl = shutil.which("curl") or shutil.which("curl.exe")
    if not curl:
        return []
    found = []
    for template in _DOH_ENDPOINTS:
        command = [
            curl,
            "-s",
            "--connect-timeout",
            "6",
            "--max-time",
            "10",
            "-H",
            "Accept: application/dns-json",
            template.format(host=quote(host, safe=".-")),
        ]
        try:
            completed = subprocess.run(command, capture_output=True, timeout=12, check=False)
            data = json.loads(completed.stdout.decode("utf-8", errors="replace") or "{}")
        except (OSError, subprocess.TimeoutExpired, ValueError, json.JSONDecodeError):
            continue
        if not isinstance(data, dict):
            continue
        for answer in data.get("Answer") or []:
            if not isinstance(answer, dict) or int(answer.get("type") or 0) != 1:
                continue
            raw = str(answer.get("data") or "").strip()
            try:
                ip = ipaddress.ip_address(raw)
            except ValueError:
                continue
            if ip.version != 4 or blocked_ip(ip):
                continue
            text = str(ip)
            if text not in found:
                found.append(text)
        if found:
            break
    with _DOH_LOCK:
        _DOH_CACHE[host] = (now + _DOH_TTL, tuple(found))
    return found


def dns_pins(host: str):
    """Public A records for curl --resolve. Local DNS is often wrong here."""
    return doh_a_records(host)


def fetch_with_curl(url: str, accept: str, site: str, document: bool = False, pins=None):
    """Retry a document the HTTP library was challenged on, using the system curl."""
    curl = shutil.which("curl") or shutil.which("curl.exe")
    if not curl:
        return None
    assert_public_url(url)
    header_path = tempfile.NamedTemporaryFile(delete=False)
    body_path = tempfile.NamedTemporaryFile(delete=False)
    header_path.close()
    body_path.close()
    host = urlparse(url).hostname or ""
    command = [
        curl,
        "-sL",
        "--ipv4",
        "--max-redirs",
        "10",
        "--max-filesize",
        str(MAX_BYTES),
        "--connect-timeout",
        "8",
        "-A",
        UA,
        "-H",
        f"Accept: {accept or '*/*'}",
        "-H",
        "Accept-Language: zh-TW,zh;q=0.9,en-US;q=0.8,en;q=0.7",
    ]
    cookie = _cookie_for_url(url)
    if cookie:
        command.extend(["-H", f"Cookie: {cookie}"])
    for ip in pins or []:
        try:
            parsed = ipaddress.ip_address(ip)
        except ValueError:
            continue
        if parsed.version != 4 or blocked_ip(parsed):
            continue
        command.extend(["--resolve", f"{host}:443:{ip}", "--resolve", f"{host}:80:{ip}"])
    if document or "html" in (accept or "").lower():
        command.extend([
            "-H", "Sec-Fetch-Dest: document",
            "-H", "Sec-Fetch-Mode: navigate",
            "-H", "Sec-Fetch-Site: none",
            "-H", "Upgrade-Insecure-Requests: 1",
        ])
    else:
        command.extend(["-H", f"Referer: {site.rstrip('/')}/"])
    command.extend([
        "-D", header_path.name,
        "-o", body_path.name,
        "-w", "%{url_effective}\n%{http_code}",
        url,
    ])
    try:
        completed = subprocess.run(
            command,
            capture_output=True,
            timeout=40,
            check=False,
        )
        raw = Path(body_path.name).read_bytes()
        header_text = Path(header_path.name).read_text(encoding="utf-8", errors="replace")
    except (OSError, subprocess.TimeoutExpired):
        return None
    finally:
        for path in (header_path.name, body_path.name):
            try:
                os.remove(path)
            except OSError:
                pass
    if completed.returncode != 0 or len(raw) > MAX_BYTES:
        return None
    lines = [line.strip() for line in completed.stdout.decode("utf-8", errors="replace").splitlines() if line.strip()]
    if len(lines) < 2 or not lines[-1].isdigit():
        return None
    final_url = lines[-2]
    status = int(lines[-1])
    try:
        assert_public_url(final_url)
    except FetchError:
        return None
    blocks = re.split(r"\r?\n\r?\n", header_text.strip())
    content_type = "application/octet-stream"
    for block in reversed(blocks):
        if not block.upper().startswith("HTTP/"):
            continue
        match = re.search(r"(?im)^content-type:\s*(.+)$", block)
        if match:
            content_type = safe_content_type(match.group(1), content_type)
        break
    if is_cloudflare_challenge(status, {}, raw):
        return None
    if _host_is_91porn(final_url):
        merge_porn91_cookies(_set_cookie_pairs(header_text))
    return status, raw, content_type, final_url


def fetch_with_impersonate(url: str, accept: str, site: str, pins=None):
    """Browser-fingerprint fetch. Plain curl is challenged by this host."""
    try:
        from curl_cffi import CurlOpt
        from curl_cffi import requests as browser_requests
    except ImportError:
        return None
    assert_public_url(url)
    host = urlparse(url).hostname or ""
    headers = {
        "Accept": accept or "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
        "Accept-Language": "zh-CN,zh;q=0.9,en-US;q=0.8,en;q=0.7",
    }
    cookie = _cookie_for_url(url)
    if cookie:
        headers["Cookie"] = cookie
        headers["Referer"] = site.rstrip("/") + "/"
    options = {}
    resolved = []
    for ip in pins or []:
        try:
            parsed = ipaddress.ip_address(ip)
        except ValueError:
            continue
        if parsed.version == 4 and not blocked_ip(parsed):
            resolved.append(f"{host}:443:{ip}")
    if resolved:
        options[CurlOpt.RESOLVE] = resolved

    def attempt(extra):
        try:
            resp = browser_requests.get(
                url,
                headers=headers,
                impersonate="chrome",
                timeout=25,
                allow_redirects=True,
                curl_options=extra or None,
            )
        except Exception:
            return None
        body = resp.content or b""
        if len(body) > MAX_BYTES:
            return None
        final_url = str(resp.url or url)
        try:
            assert_public_url(final_url)
        except FetchError:
            return None
        content_type = safe_content_type(resp.headers.get("content-type") or "", "text/html; charset=utf-8")
        status = int(resp.status_code or 0)
        if is_cloudflare_challenge(status, resp.headers, body):
            return None
        if _host_is_91porn(final_url):
            try:
                merge_porn91_cookies({str(name): str(value) for name, value in resp.cookies.items()})
            except Exception:
                pass
        return status, body, content_type, final_url

    result = attempt(options)
    if result is None and options:
        result = attempt(None)
    return result


def fetch_upstream(url: str, accept: str, site: str):
    import requests

    session = requests.Session()
    if _host_is_91porn(url):
        host = (urlparse(url).hostname or "").lower()
        for name, value in (load_porn91_session().get("cookies") or {}).items():
            session.cookies.set(str(name), str(value), domain=host)
    current = url
    last_status = 0
    # Keep the searched link's root for the whole request, including redirects.
    headers = {
        "User-Agent": UA,
        "Accept": accept or "*/*",
        "Accept-Language": "en-US,en;q=0.9",
        "Origin": site,
        "Referer": site + "/",
    }
    first_host = urlparse(url).hostname or ""
    pins = dns_pins(first_host)
    accept_l = (accept or "").lower()
    document = "html" in accept_l or accept_l in ("", "*/*")
    if document and _host_is_91porn(url):
        impersonated = fetch_with_impersonate(url, accept, site, pins)
        if impersonated:
            status, _body, _content_type, final_url = impersonated
            print(f"upstream {status} {urlparse(final_url).hostname} origin={site}")
            return impersonated
    if pins:
        accept_l = (accept or "").lower()
        document = "html" in accept_l or accept_l in ("", "*/*")
        curled = fetch_with_curl(current, accept, site, document=document, pins=pins)
        if curled:
            status, body, content_type, final_url = curled
            print(f"upstream {status} {urlparse(final_url).hostname} origin={site}")
            return status, body, content_type, final_url
    for _ in range(10):
        assert_public_url(current)
        parts = urlparse(current)
        try:
            resp = session.get(
                current,
                headers=headers,
                allow_redirects=False,
                timeout=(8, 25),
                stream=True,
            )
        except requests.exceptions.SSLError:
            raise FetchError("TLS certificate check failed")
        except requests.exceptions.Timeout:
            raise FetchError("The request timed out")
        except requests.exceptions.ConnectionError:
            raise FetchError("Could not connect to the host")
        except requests.exceptions.RequestException:
            raise FetchError("The request failed")
        last_status = resp.status_code
        if resp.status_code in REDIRECTS:
            loc = resp.headers.get("Location")
            resp.close()
            if not loc:
                raise FetchError("Redirect had no destination")
            current = urljoin(current, loc)
            continue
        body = read_limited(resp)
        content_type = safe_content_type(
            resp.headers.get("Content-Type", ""),
            "application/octet-stream",
        )
        if is_cloudflare_challenge(resp.status_code, resp.headers, body):
            document = looks_like_html(content_type, body)
            host_pins = dns_pins(parts.hostname or "")
            for _ in range(2):
                curled = fetch_with_curl(current, accept, site, document=document, pins=host_pins)
                if curled:
                    status, body, content_type, final_url = curled
                    print(f"upstream {status} {urlparse(final_url).hostname} origin={site}")
                    return status, body, content_type, final_url
            impersonated = fetch_with_impersonate(current, accept, site, host_pins)
            if impersonated:
                status, body, content_type, final_url = impersonated
                print(f"upstream {status} {urlparse(final_url).hostname} origin={site}")
                return status, body, content_type, final_url
            if _host_is_91porn(current):
                raise FetchError("The site blocked this request")
        print(f"upstream {resp.status_code} {parts.hostname} origin={site}")
        _keep_91_session(session)
        return resp.status_code, body, content_type, current
    raise FetchError(f"Too many redirects (last status {last_status})")


def error_page(message: str) -> bytes:
    page = f"""<!DOCTYPE html>
<html><head><meta charset="utf-8"><style>
body {{ margin: 0; font: 15px/1.5 "Segoe UI", sans-serif; background: #f6f7f9; color: #1c2430; }}
main {{ max-width: 640px; margin: 48px auto; padding: 0 20px; }}
h1 {{ font-size: 20px; font-weight: 650; }}
</style></head>
<body><main><h1>Could not load this link</h1><p>{html.escape(message)}</p></main></body></html>"""
    return page.encode("utf-8")


def wrap_document(kind: str, final_url: str, body: bytes, origin: str, token: str, site: str) -> bytes:
    proxied = (
        f"{origin}/proxy?token={token}&origin={quote(site, safe='')}"
        f"&url={quote(final_url, safe='')}"
    )
    safe_src = html.escape(proxied, quote=True)
    if kind == "image":
        inner = f'<img alt="" src="{safe_src}">'
        extra = "body{margin:0;min-height:100vh;display:grid;place-items:center;background:#111}img{max-width:100%;height:auto}"
    elif kind == "video":
        inner = f'<video controls src="{safe_src}"></video>'
        extra = "body{margin:0;min-height:100vh;display:grid;place-items:center;background:#111}video{max-width:100%;height:auto}"
    elif kind == "audio":
        inner = f'<audio controls src="{safe_src}"></audio>'
        extra = "body{margin:0;min-height:100vh;display:grid;place-items:center;background:#f6f7f9}"
    else:
        snippet = body[:TEXT_PREVIEW_BYTES]
        text = snippet.decode("utf-8", errors="replace")
        if len(body) > TEXT_PREVIEW_BYTES:
            text += "\n\n… truncated …"
        inner = f"<pre>{html.escape(text)}</pre>"
        extra = "body{margin:0;background:#f6f7f9;color:#1c2430;font:13px/1.45 ui-monospace,Consolas,monospace}pre{margin:0;padding:20px;white-space:pre-wrap;word-break:break-word}"
    page = f"""<!DOCTYPE html>
<html><head><meta charset="utf-8"><style>{extra}</style></head>
<body>{inner}</body></html>"""
    return page.encode("utf-8")


def request_origin(handler) -> str:
    host = handler.headers.get("Host", "")
    hostname = host
    port = ""
    if host.startswith("[") and "]" in host:
        hostname, _, rest = host[1:].partition("]")
        port = rest[1:] if rest.startswith(":") else ""
    else:
        hostname, sep, port = host.partition(":")
        if not sep:
            port = ""
    if hostname.lower() not in {"127.0.0.1", "localhost", "::1"}:
        hostname = "127.0.0.1"
        port = str(handler.server.server_address[1])
    if port:
        return f"http://{hostname}:{port}"
    return f"http://{hostname}"


def target_from_query(path: str) -> str:
    parsed = urlparse(path)
    qs = parse_qs(parsed.query, keep_blank_values=True)
    raw = (qs.get("url") or [""])[0].strip()
    if not raw:
        raise FetchError("Enter a link first")
    if len(raw) > 8000:
        raise FetchError("That link is too long")
    extra = []
    for key, values in qs.items():
        if key in ("url", "token", "origin"):
            continue
        for value in values:
            extra.append((key, value))
    target = urlsplit(raw)
    query = target.query
    if extra:
        query += ("&" if query else "") + urlencode(extra)
    # Decoding the outer proxy query can leave literal Unicode in the HTTP
    # request target. Keep existing escapes and query separators intact.
    safe = "/:@!$&'()*+,;=%"
    return target._replace(
        path=quote(target.path, safe=safe),
        query=quote(query, safe=safe + "?"),
    ).geturl()


def download_fields(path: str, body: bytes, content_type: str):
    qs = parse_qs(urlparse(path).query, keep_blank_values=True)
    site_id = (qs.get("site") or [""])[0]
    slug = (qs.get("slug") or [""])[0]
    folder = (qs.get("folder") or [""])[0]
    if body:
        if "json" in (content_type or "").lower():
            try:
                data = json.loads(body.decode("utf-8"))
            except json.JSONDecodeError:
                data = {}
            if isinstance(data, dict):
                site_id = str(data.get("site") or site_id)
                slug = str(data.get("slug") or slug)
                folder = str(data.get("folder") or folder)
        else:
            form = parse_qs(body.decode("utf-8", errors="replace"), keep_blank_values=True)
            site_id = (form.get("site") or [site_id])[0]
            slug = (form.get("slug") or [slug])[0]
            folder = (form.get("folder") or [folder])[0]
    return site_id.strip(), slug.strip(), folder.strip()


def list_drives():
    if hasattr(os, "listdrives"):
        found = [drive for drive in os.listdrives() if os.path.exists(drive)]
        if found:
            return found
    found = []
    for letter in "ABCDEFGHIJKLMNOPQRSTUVWXYZ":
        root = f"{letter}:\\"
        if os.path.exists(root):
            found.append(root)
    return found or ["/"]


def path_crumbs(folder: Path):
    chain = []
    current = folder
    while True:
        chain.append(current)
        if current.parent == current:
            break
        current = current.parent
    chain.reverse()
    crumbs = []
    for entry in chain:
        crumbs.append({
            "name": entry.name or str(entry),
            "path": str(entry),
        })
    return crumbs


SETTINGS_PATH = INDEX_PATH.parent.parent / "download_settings.json"
DATABASE_PATH = SETTINGS_PATH.with_name("viewer.sqlite3")


def initialize_database():
    with closing(sqlite3.connect(DATABASE_PATH)) as db, db:
        db.execute("BEGIN IMMEDIATE")
        db.execute("CREATE TABLE IF NOT EXISTS download_settings (id INTEGER PRIMARY KEY CHECK(id=1), default_path TEXT NOT NULL)")
        db.execute("CREATE TABLE IF NOT EXISTS favourite_folders (position INTEGER PRIMARY KEY, type TEXT NOT NULL, path TEXT NOT NULL)")
        db.execute("CREATE TABLE IF NOT EXISTS creator_favourites (platform TEXT NOT NULL, path TEXT NOT NULL, name TEXT NOT NULL, PRIMARY KEY(platform,path))")
        if not db.execute("SELECT 1 FROM download_settings").fetchone():
            settings = json.loads(SETTINGS_PATH.read_text(encoding="utf-8")) if SETTINGS_PATH.exists() else {"default": str(DOWNLOAD_DIR), "favourites": []}
            write_folder_settings(db, settings)


def write_folder_settings(db, settings):
    db.execute("INSERT OR REPLACE INTO download_settings VALUES (1, ?)", (settings["default"],))
    db.execute("DELETE FROM favourite_folders")
    db.executemany("INSERT INTO favourite_folders VALUES (?, ?, ?)",
                   [(i, item["type"], item["path"]) for i, item in enumerate(settings["favourites"])])


def download_settings():
    with closing(sqlite3.connect(DATABASE_PATH)) as db:
        db.execute("BEGIN")
        default = db.execute("SELECT default_path FROM download_settings WHERE id=1").fetchone()[0]
        rows = db.execute("SELECT type, path FROM favourite_folders ORDER BY position")
        return {"default": default, "favourites": [{"type": kind, "path": path} for kind, path in rows]}


def creator_favourite(data):
    platform, path, action = data["platform"], data["path"], data["action"]
    if platform != "hanime1" or not re.fullmatch(r"/(?:user/[0-9]+|watch\?v=[0-9]{1,20})", path):
        raise ValueError("Unknown favourite page")
    key = (platform, path)
    with closing(sqlite3.connect(DATABASE_PATH)) as db, db:
        if action in ("add", "import"):
            name = data["name"]
            if not isinstance(name, str) or not 0 < len(name) <= 200:
                raise ValueError("Invalid creator name")
            db.execute("INSERT OR IGNORE INTO creator_favourites VALUES (?, ?, ?)", (*key, name))
        elif action == "remove":
            db.execute("DELETE FROM creator_favourites WHERE platform=? AND path=?", key)
        elif action != "read":
            raise ValueError("Unknown favourite action")
        saved = db.execute("SELECT 1 FROM creator_favourites WHERE platform=? AND path=?", key).fetchone()
        return {"saved": bool(saved)}


def save_download_settings(data):
    def directory(value):
        if not isinstance(value, str) or not Path(value).is_absolute():
            raise ValueError("Enter an absolute folder path")
        return str(resolve_save_dir(value))

    default = directory(data["default"])
    favourites = []
    for item in data["favourites"]:
        if item["type"] not in ("main", "destination"):
            raise ValueError("Unknown favourite type")
        favourites.append({"type": item["type"], "path": directory(item["path"])})
    settings = {"default": default, "favourites": favourites}
    with closing(sqlite3.connect(DATABASE_PATH)) as db, db:
        write_folder_settings(db, settings)
    return settings


def current_save_dir() -> Path:
    folder = Path(download_settings()["default"])
    if folder == DOWNLOAD_DIR:
        folder.mkdir(parents=True, exist_ok=True)
    return folder


def resolve_save_dir(folder: str) -> Path:
    raw = (folder or "").strip()
    target = Path(raw) if raw else current_save_dir()
    try:
        resolved = target.expanduser().resolve(strict=True)
    except (OSError, RuntimeError, ValueError):
        raise FetchError("Choose a folder that exists")
    if not resolved.is_dir():
        raise FetchError("Choose a folder that exists")
    return resolved


def list_folders(folder: str, include_all: bool = False) -> dict:
    """Drives plus the folders inside the requested path."""
    resolved = resolve_save_dir(folder)
    names = []
    try:
        children = list(resolved.iterdir())
    except OSError:
        if include_all:
            raise FetchError("Cannot read this folder")
        children = []
    for child in children:
        try:
            if (not include_all and child.name.startswith(".")) or not child.is_dir():
                continue
        except OSError:
            continue
        names.append(child.name)
    names.sort(key=str.lower)
    parent = "" if resolved.parent == resolved else str(resolved.parent)
    return {
        "ok": True,
        "path": str(resolved),
        "parent": parent,
        "drives": list_drives(),
        "crumbs": path_crumbs(resolved),
        "dirs": [{"name": name, "path": str(resolved / name)} for name in (names if include_all else names[:400])],
    }


_DONE_RE = re.compile(r"Done! Output: (.+)")


def _blank_job(site_id: str, slug: str, folder: str) -> dict:
    now = time.time()
    return {
        "site": site_id,
        "slug": slug,
        "folder": folder,
        "output": str(Path(folder) / f"{slug}.mp4"),
        "status": "queued",
        "phase": "queued",
        "detail": "",
        "proc": None,
        "log": "",
        "log_file": None,
        "retries": 0,
        "done": 0,
        "total": 0,
        "last_line": "",
        "added": now,
        "started": 0,
        "finished": 0,
    }


def _tail_text(path: Path, size: int = 12000) -> str:
    try:
        with path.open("rb") as handle:
            handle.seek(0, os.SEEK_END)
            handle.seek(max(0, handle.tell() - size))
            return handle.read().decode("utf-8", errors="replace")
    except OSError:
        return ""


def _parse_log(path: str):
    if not path:
        return None
    done = 0
    total = 0
    phase = ""
    last = ""
    try:
        with open(path, "r", encoding="utf-8", errors="replace") as handle:
            for line in handle:
                line = line.strip()
                if not line:
                    continue
                last = line
                if line.startswith("Found ") and line.endswith("segments"):
                    number = line.split()[1] if len(line.split()) > 1 else ""
                    if number.isdigit():
                        total = int(number)
                elif line.startswith("Downloading:"):
                    done += 1
                elif re.fullmatch(r"Progress: \d{1,3}%", line):
                    done, total = int(line[10:-1]), 100
                elif line.startswith("Combining"):
                    phase = "combining"
                elif line.startswith("Done!"):
                    phase = "done"
    except OSError:
        return None
    return done, total, phase, last


def _apply_log(job: dict) -> None:
    if job.get("status") not in ("running", "starting"):
        return
    parsed = _parse_log(job.get("log") or "")
    if not parsed:
        return
    done, total, phase, last = parsed
    job["done"] = done
    job["total"] = total
    job["last_line"] = last
    if phase == "combining" or phase == "done":
        job["phase"] = "combining"
    elif job.get("status") == "running":
        job["phase"] = "downloading"


def _close_log(job: dict) -> None:
    handle = job.get("log_file")
    if not handle:
        return
    try:
        handle.close()
    except OSError:
        pass
    job["log_file"] = None


def _percent(job: dict, status: str) -> int:
    if status == "done" or job.get("phase") == "combining":
        return 100
    total = int(job.get("total") or 0)
    done = int(job.get("done") or 0)
    if status == "running" and total:
        return min(99, int(done * 100 / total))
    return 0


def _public_job(job: dict) -> dict:
    status = job.get("status") or "idle"
    if status == "starting":
        status = "running"
    phase = job.get("phase") or status
    if status == "running" and phase == "queued":
        phase = "downloading"
    return {
        "ok": status != "failed",
        "status": status,
        "phase": phase,
        "site": job.get("site") or "",
        "slug": job.get("slug") or "",
        "done": int(job.get("done") or 0),
        "total": int(job.get("total") or 0),
        "percent": _percent(job, status),
        "retries": int(job.get("retries") or 0),
        "retry_limit": MAX_RETRIES,
        "output": job.get("output") or "",
        "detail": job.get("detail") or "",
        "added": job.get("added") or 0,
        "finished": job.get("finished") or 0,
    }


def _failure_detail(job: dict, code: int) -> str:
    last = (job.get("last_line") or "").strip()
    if last.startswith(("Downloading:", "Found ", "Fetching", "Following", "Combining", "Done!")):
        last = ""
    return (last or f"Download failed ({code})")[:200]


def _fail_or_retry_locked(job: dict, detail: str) -> None:
    job["proc"] = None
    _close_log(job)
    detail = (detail or "Download failed")[:200]
    key = f"{job['site']}:{job['slug']}"
    if int(job.get("retries") or 0) < MAX_RETRIES:
        job["retries"] = int(job.get("retries") or 0) + 1
        job["status"] = "queued"
        job["phase"] = "queued"
        job["detail"] = detail
        job["done"] = 0
        job["total"] = 0
        job["last_line"] = ""
        if key in DOWNLOAD_ORDER:
            DOWNLOAD_ORDER.remove(key)
            DOWNLOAD_ORDER.append(key)
        print(f"retry {job['retries']}/{MAX_RETRIES} {job['site']} {job['slug']}: {detail}")
        return
    job["status"] = "failed"
    job["phase"] = "failed"
    job["detail"] = detail
    job["finished"] = time.time()
    print(f"failed {job['site']} {job['slug']}: {detail}")


def _reap_locked() -> None:
    for job in list(DOWNLOAD_JOBS.values()):
        proc = job.get("proc")
        if job.get("status") != "running" or proc is None:
            continue
        _apply_log(job)
        code = proc.poll()
        if code is None:
            continue
        _close_log(job)
        job["proc"] = None
        if code == 0:
            job["status"] = "done"
            job["phase"] = "done"
            job["detail"] = ""
            job["finished"] = time.time()
            print(f"done {job['site']} {job['slug']}")
        else:
            _fail_or_retry_locked(job, _failure_detail(job, code))


def _claim_locked():
    active = sum(1 for job in DOWNLOAD_JOBS.values() if job.get("status") in ("running", "starting"))
    claimed = []
    for key in list(DOWNLOAD_ORDER):
        if active >= MAX_DOWNLOADS:
            break
        job = DOWNLOAD_JOBS.get(key)
        if not job or job.get("status") != "queued":
            continue
        job["status"] = "starting"
        job["phase"] = "downloading"
        job["started"] = time.time()
        job["done"] = 0
        job["total"] = 0
        claimed.append(job)
        active += 1
    return claimed


def _launch(job: dict) -> str:
    site = site_by_id(job["site"])
    if site is None or not site.get("domain"):
        return "Unknown tab"
    if not HLS_SCRIPT.is_file():
        return "download_hls.py is missing"
    slug = job["slug"]
    page_url = watch_page_url(site["domain"], slug)
    try:
        status, body, content_type, final_url = fetch_upstream(page_url, "text/html", site["domain"])
    except FetchError as exc:
        return str(exc)
    playlist = ""
    direct_file = ""
    if looks_like_html(content_type, body):
        page_text = decode_body(body, content_type)
        if site["id"] == "hanime1":
            if status >= 400:
                return f"Video page returned {status}"
            kind, source = hanime_player_source(page_text, final_url)
            if kind == "mp4":
                direct_file = source
            elif kind == "hls":
                playlist = source
            else:
                return "No downloadable source in this watch player"
        elif site.get("id") == "91porn":
            found = porn91_media_url(page_text)
            if ".m3u8" in (found or "").lower():
                playlist = found
            elif ".mp4" in (found or "").lower():
                direct_file = found
        if not playlist and not direct_file:
            playlist = find_m3u8(page_text)
    if not playlist and not direct_file:
        if status < 400:
            return "No playlist link on this page"
        return f"Video page returned {status}"
    output = Path(job["folder"]) / f"{slug}.mp4"
    try:
        output.parent.mkdir(parents=True, exist_ok=True)
        parts = DOWNLOAD_DIR / site["id"]
        parts.mkdir(parents=True, exist_ok=True)
        workdir = parts / f"{slug}-parts"
        if not direct_file:
            workdir.mkdir(parents=True, exist_ok=True)
        log_path = parts / f"{slug}.log"
        log_file = open(log_path, "w", encoding="utf-8")
    except OSError as exc:
        return f"Could not prepare the download folder: {exc}"
    env = os.environ.copy()
    env["PYTHONUNBUFFERED"] = "1"
    if direct_file and site["id"] == "hanime1":
        argv = [sys.executable, "-u", str(HLS_SCRIPT), direct_file, "--direct",
                "--origin", site["domain"], "--output", str(output)]
    elif direct_file:
        curl = shutil.which("curl") or shutil.which("curl.exe")
        if not curl:
            log_file.close()
            return "curl is missing"
        argv = [
            curl,
            "-L",
            "--fail",
            "-A",
            UA,
            "-H",
            f"Referer: {site['domain'].rstrip('/')}/",
            "-H",
            f"Origin: {site['domain'].rstrip('/')}",
            "-o",
            str(output),
            direct_file,
        ]
        cookie = _cookie_for_url(direct_file)
        if cookie:
            argv[5:5] = ["-H", f"Cookie: {cookie}"]
    else:
        argv = [
            sys.executable,
            "-u",
            str(HLS_SCRIPT),
            playlist,
            "--origin",
            site["domain"],
            "--output",
            str(output),
            "--workdir",
            str(workdir),
        ]
    try:
        proc = subprocess.Popen(
            argv,
            cwd=str(HLS_SCRIPT.parent),
            stdout=log_file,
            stderr=subprocess.STDOUT,
            env=env,
        )
    except OSError as exc:
        log_file.close()
        return str(exc)
    job["proc"] = proc
    job["log"] = str(log_path)
    job["log_file"] = log_file
    job["output"] = str(output)
    print(f"download {site['id']} {slug} -> {output}")
    return ""


def pump_downloads() -> None:
    with DOWNLOAD_LOCK:
        _reap_locked()
        claimed = _claim_locked()
    for job in claimed:
        try:
            error = _launch(job)
        except Exception as exc:
            error = str(exc) or "Download failed"
        with DOWNLOAD_LOCK:
            if error:
                proc = job.get("proc")
                if proc is not None and proc.poll() is None:
                    proc.kill()
                job["proc"] = None
                _fail_or_retry_locked(job, error)
            elif job.get("status") == "starting":
                job["status"] = "running"
                job["phase"] = "downloading"


def download_worker() -> None:
    while True:
        try:
            pump_downloads()
        except Exception as exc:
            print(f"download queue error: {exc}")
        time.sleep(0.5)


def load_download_history() -> None:
    """Show saves that already finished before this viewer started."""
    if not DOWNLOAD_DIR.is_dir():
        return
    found = []
    for site_dir in DOWNLOAD_DIR.iterdir():
        if not site_dir.is_dir():
            continue
        if site_dir.name == "x":
            # X saves MP4s directly and older downloads have no queue log.
            for video in site_dir.glob("*.mp4"):
                try:
                    if video.is_file() and (stat := video.stat()).st_size > 0:
                        found.append((stat.st_mtime, "x", video.stem, str(video), ""))
                except OSError:
                    continue
        for log in site_dir.glob("*.log"):
            slug = log.stem
            numeric_watch = site_dir.name == "hanime1" and re.fullmatch(r"[0-9]{1,20}", slug)
            if site_dir.name != "x" and (not SLUG_RE.fullmatch(slug) or ("-" not in slug and not numeric_watch)):
                continue
            match = None
            for match in _DONE_RE.finditer(_tail_text(log)):
                pass
            if not match:
                continue
            output = match.group(1).strip()
            try:
                finished = log.stat().st_mtime
            except OSError:
                finished = time.time()
            found.append((finished, site_dir.name, slug, output, str(log)))
    found.sort()
    with DOWNLOAD_LOCK:
        for finished, site_id, slug, output, log_path in found:
            key = f"{site_id}:{slug}"
            if key in DOWNLOAD_JOBS:
                continue
            folder = str(Path(output).parent) if output else str(DOWNLOAD_DIR)
            job = _blank_job(site_id, slug, folder)
            job["status"] = "done"
            job["phase"] = "done"
            job["output"] = output
            job["log"] = log_path
            job["added"] = finished
            job["started"] = finished
            job["finished"] = finished
            DOWNLOAD_JOBS[key] = job
            DOWNLOAD_ORDER.append(key)


def enqueue_download(site: dict, slug: str, folder: str = ""):
    try:
        chosen = resolve_save_dir(folder)
    except FetchError as exc:
        return {"ok": False, "status": "failed", "detail": str(exc), "site": site["id"], "slug": slug}
    key = f"{site['id']}:{slug}"
    with DOWNLOAD_LOCK:
        current = DOWNLOAD_JOBS.get(key)
        if current and current.get("status") in ("queued", "starting", "running"):
            _apply_log(current)
            return _public_job(current)
        job = _blank_job(site["id"], slug, str(chosen))
        DOWNLOAD_JOBS[key] = job
        if key in DOWNLOAD_ORDER:
            DOWNLOAD_ORDER.remove(key)
        DOWNLOAD_ORDER.append(key)
        payload = _public_job(job)
    print(f"queue {site['id']} {slug}")
    return payload


def job_snapshot(site_id: str, slug: str):
    key = f"{site_id}:{slug}"
    with DOWNLOAD_LOCK:
        job = DOWNLOAD_JOBS.get(key)
        if not job:
            return {"ok": True, "status": "idle"}
        _apply_log(job)
        return _public_job(job)


def downloads_payload() -> dict:
    with DOWNLOAD_LOCK:
        jobs = []
        for key in list(DOWNLOAD_ORDER):
            job = DOWNLOAD_JOBS.get(key)
            if not job:
                continue
            _apply_log(job)
            jobs.append(_public_job(job))
    running = sum(1 for item in jobs if item["status"] == "running")
    queued = sum(1 for item in jobs if item["status"] == "queued")
    return {
        "ok": True,
        "limit": MAX_DOWNLOADS,
        "running": running,
        "queued": queued,
        "jobs": jobs,
    }


X_BEARER = (
    "AAAAAAAAAAAAAAAAAAAAANRILgAAAAAAnNwIzUejRCOuH5E6I8xnZz4puTs"
    "%3D1Zv7ttfk8LF81IUq16cHjhLTvJu4FA33AGWWjCpTnA"
)
X_SEARCH_ID = "WcMk5GS1l9BTv_pVWxqS8A"
X_HISTORY_ID = "H8fbyXUuihgv28taXPRdvA"
X_HOME_ID = "tj7MjXSJlkhQxs0kVJHQWw"
X_DETAIL_ID = "JSFuBgYJEe9FMyB4P9XwwA"
X_UNBOOKMARK_ID = "jTTS9lZmxUq-eYwmY8pHiA"
X_BOOKMARK_ID = "9559L3Eb62SZndMSVHIeNw"
X_PAGE_SIZE = 15
X_SEARCH_FEATURES = {
    "rweb_video_screen_enabled": True,
    "rweb_cashtags_enabled": True,
    "profile_label_improvements_pcf_label_in_post_enabled": True,
    "responsive_web_profile_redirect_enabled": True,
    "rweb_tipjar_consumption_enabled": True,
    "verified_phone_label_enabled": True,
    "creator_subscriptions_tweet_preview_api_enabled": True,
    "responsive_web_graphql_timeline_navigation_enabled": True,
    "premium_content_api_read_enabled": True,
    "communities_web_enable_tweet_community_results_fetch": True,
    "c9s_tweet_anatomy_moderator_badge_enabled": True,
    "responsive_web_grok_analyze_button_fetch_trends_enabled": True,
    "responsive_web_grok_analyze_post_followups_enabled": True,
    "rweb_cashtags_composer_attachment_enabled": True,
    "responsive_web_jetfuel_frame": True,
    "rweb_sports_post_context_enabled": True,
    "x_elections_post_context_enabled": True,
    "responsive_web_grok_share_attachment_enabled": True,
    "responsive_web_grok_annotations_enabled": True,
    "articles_preview_enabled": True,
    "responsive_web_edit_tweet_api_enabled": True,
    "rweb_conversational_replies_downvote_enabled": True,
    "graphql_is_translatable_rweb_tweet_is_translatable_enabled": True,
    "view_counts_everywhere_api_enabled": True,
    "longform_notetweets_consumption_enabled": True,
    "responsive_web_twitter_article_tweet_consumption_enabled": True,
    "content_disclosure_indicator_enabled": True,
    "content_disclosure_ai_generated_indicator_enabled": True,
    "responsive_web_grok_show_grok_translated_post": True,
    "responsive_web_grok_analysis_button_from_backend": True,
    "post_ctas_fetch_enabled": True,
    "freedom_of_speech_not_reach_fetch_enabled": True,
    "standardized_nudges_misinfo": True,
    "tweet_with_visibility_results_prefer_gql_limited_actions_policy_enabled": True,
    "longform_notetweets_rich_text_read_enabled": True,
    "longform_notetweets_inline_media_enabled": True,
    "responsive_web_nested_quote_preview_enabled": True,
    "responsive_web_grok_image_annotation_enabled": True,
    "responsive_web_grok_imagine_annotation_enabled": True,
    "responsive_web_made_on_x_label_enabled": True,
    "responsive_web_grok_community_note_auto_translation_is_enabled": True,
    "responsive_web_enhance_cards_enabled": True,
}
X_SEARCH_TOGGLES = {
    "withPayments": True,
    "withDmBlocks": True,
    "withAuxiliaryUserLabels": True,
    "withArticleRichContentState": True,
    "withArticlePlainText": True,
    "withArticleSummaryText": True,
    "withArticleVoiceOver": True,
    "withGrokAnalyze": True,
    "withDisallowedReplyControls": True,
}


def load_x_session() -> dict:
    if not X_SESSION_PATH.is_file():
        return {}
    try:
        data = json.loads(X_SESSION_PATH.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError):
        return {}
    return data if isinstance(data, dict) else {}


def save_x_session(data: dict) -> None:
    X_SESSION_PATH.write_text(json.dumps(data), encoding="utf-8")


def x_logged_in() -> bool:
    data = load_x_session()
    return bool(data.get("auth_token") and data.get("ct0"))


X_HISTORY_VARIABLES = {
    "__relay_internal__pv__xclientsfeaturesappviewerisloggedinrelayprovider": True,
    "__relay_internal__pv__replydownvoteenabledrelayprovider": True,
    "__relay_internal__pv__xclientsfeaturestweetcomponentspostctapostctafetchenabledrelayprovider": True,
    "__relay_internal__pv__xclientsfeaturestweetcomponentsgrokanalyzepostrelayprovider": True,
    "__relay_internal__pv__xclientsfeaturestranslationgroktranslatedpostenabledrelayprovider": True,
    "__relay_internal__pv__xclientsfeaturestranslationnoteautotranslationenabledrelayprovider": True,
    "__relay_internal__pv__composerv2enabledrelayprovider": True,
    "__relay_internal__pv__xclientsfeaturestweetliveeventpostcontextliveeventpostcontextenabledrelayprovider": True,
    "__relay_internal__pv__xclientsfeaturestweetsportspostcontextenabledrelayprovider": True,
    "__relay_internal__pv__timelineuserbioautotranslationrelayprovider": True,
}


def _x_headers(session: dict, referer: str = "https://x.com/search") -> dict:
    return {
        "authorization": f"Bearer {X_BEARER}",
        "x-csrf-token": session.get("ct0") or "",
        "cookie": f"auth_token={session.get('auth_token')}; ct0={session.get('ct0')}",
        "user-agent": UA,
        "accept": "*/*",
        "content-type": "application/json",
        "referer": referer,
        "x-twitter-auth-type": "OAuth2Session",
        "x-twitter-active-user": "yes",
        "x-twitter-client-language": "en",
    }


def _walk_videos(node, found):
    if isinstance(node, dict):
        media = node.get("video_info") or node.get("media_info")
        if isinstance(media, dict) and media.get("variants"):
            variants = [v for v in media["variants"] if isinstance(v, dict) and v.get("url")]
            mp4s = [v for v in variants if "mp4" in (v.get("content_type") or "")]
            best = max(mp4s, key=lambda v: int(v.get("bitrate") or 0), default=None)
            if best:
                found.append(best["url"])
        for value in node.values():
            _walk_videos(value, found)
    elif isinstance(node, list):
        for item in node:
            _walk_videos(item, found)


def _card_image(result: dict) -> str:
    values = (((result.get("card") or {}).get("legacy") or {}).get("binding_values") or [])
    best = ""
    best_area = -1
    for item in values:
        if not isinstance(item, dict):
            continue
        image = ((item.get("value") or {}).get("image_value") or {})
        url = image.get("url") or ""
        if not isinstance(url, str) or not url.startswith("https://"):
            continue
        area = int(image.get("width") or 0) * int(image.get("height") or 0)
        if area >= best_area:
            best = url
            best_area = area
    return best


def _bookmarkable_tweet(result: dict) -> dict:
    """X rejects bookmarks on a retweet, so use the original post."""
    if result.get("__typename") == "TweetWithVisibilityResults":
        result = result.get("tweet") or {}
    if not isinstance(result, dict):
        return {}
    original = (((result.get("legacy") or {}).get("retweeted_status_results") or {}).get("result") or {})
    if original.get("__typename") == "TweetWithVisibilityResults":
        original = original.get("tweet") or {}
    if isinstance(original, dict) and (original.get("rest_id") or (original.get("legacy") or {}).get("id_str")):
        return original
    return result


def _tweet_cards(payload: dict, timeline_path: tuple = (), require_video: bool = True, limit: int = X_PAGE_SIZE):
    items = []
    node = payload.get("data") or {}
    if timeline_path:
        for key in timeline_path:
            node = (node or {}).get(key) or {}
        instructions = (node.get("timeline") or node).get("instructions") or []
    else:
        instructions = (
            (((node.get("search_by_raw_query") or {}).get("search_timeline") or {}).get("timeline") or {})
        ).get("instructions") or []
    entries = []
    for inst in instructions:
        entries.extend(inst.get("entries") or [])
    cursor = ""
    for entry in entries:
        content = entry.get("content") or {}
        if content.get("__typename") == "TimelineTimelineItem" and isinstance(content.get("content"), dict):
            content = content["content"]
        cursor_type = content.get("cursorType") or content.get("cursor_type") or ""
        if content.get("entryType") == "TimelineTimelineCursor" or content.get("__typename") == "TimelineTimelineCursor" or cursor_type:
            if cursor_type == "Bottom":
                cursor = content.get("value") or cursor
            continue
        item = content.get("itemContent") or content
        result = ((item.get("tweet_results") or {}).get("result") or {})
        result = _bookmarkable_tweet(result)
        legacy = result.get("legacy") or {}
        details = result.get("details") or {}
        urls = []
        _walk_videos(result, urls)
        text = legacy.get("full_text") or legacy.get("text") or details.get("full_text") or ""
        if require_video and not urls:
            continue
        if not text and not urls:
            continue
        core_user = (((result.get("core") or {}).get("user_results") or {}).get("result") or {})
        user = core_user.get("legacy") or {}
        screen = user.get("screen_name") or (core_user.get("core") or {}).get("screen_name") or ""
        media_list = ((legacy.get("extended_entities") or {}).get("media") or result.get("media_entities2") or [])
        media = media_list[0] if media_list else {}
        thumb = media.get("media_url_https") or media.get("media_url") or _card_image(result)
        tweet_id = result.get("rest_id") or legacy.get("id_str") or ""
        items.append({
            "id": tweet_id,
            "text": text[:180],
            "user": screen,
            "thumb": thumb,
            "url": urls[0] if urls else "",
            "href": f"https://x.com/{screen}/status/{tweet_id}" if screen and tweet_id else "",
        })
    return items[:limit], cursor


def fetch_x_videos(query: str, cursor: str) -> dict:
    session = load_x_session()
    if not session.get("auth_token") or not session.get("ct0"):
        return {"ok": False, "error": "Not logged in"}
    variables = {
        "rawQuery": query or "filter:videos",
        "count": X_PAGE_SIZE,
        "querySource": "typed_query",
        "product": "Latest",
        "withGrokTranslatedBio": False,
    }
    if cursor:
        variables["cursor"] = cursor
    url = f"https://x.com/i/api/graphql/{X_SEARCH_ID}/SearchTimeline"
    body = {
        "variables": variables,
        "features": X_SEARCH_FEATURES,
        "fieldToggles": X_SEARCH_TOGGLES,
    }
    try:
        import requests
        resp = requests.post(url, headers=_x_headers(session), json=body, timeout=20)
    except Exception as exc:
        return {"ok": False, "error": str(exc)}
    if resp.status_code == 401:
        return {"ok": False, "error": "X rejected this session. Paste auth_token and ct0 again."}
    if resp.status_code != 200:
        return {"ok": False, "error": f"X returned {resp.status_code}"}
    try:
        payload = resp.json()
    except ValueError:
        return {"ok": False, "error": "X returned non-JSON"}
    messages = [
        str(item.get("message") or "")
        for item in (payload.get("errors") or [])
        if isinstance(item, dict)
    ]
    if any("Suspended" in message for message in messages):
        return {"ok": False, "error": "This X account is suspended, so search is blocked."}
    items, next_cursor = _tweet_cards(payload)
    if not items and messages:
        return {"ok": False, "error": messages[0][:180]}
    return {"ok": True, "videos": items, "cursor": next_cursor}


def fetch_x_history(cursor: str) -> dict:
    session = load_x_session()
    if not session.get("auth_token") or not session.get("ct0"):
        return {"ok": False, "error": "Not logged in"}
    variables = {"count": 20, **X_HISTORY_VARIABLES}
    if cursor:
        variables["cursor"] = cursor
    url = f"https://x.com/i/api/graphql/{X_HISTORY_ID}/BookmarkTimeline"
    body = {
        "variables": variables,
        "features": X_SEARCH_FEATURES,
        "fieldToggles": X_SEARCH_TOGGLES,
    }
    try:
        import requests
        resp = requests.post(
            url,
            headers=_x_headers(session, "https://x.com/i/history"),
            json=body,
            timeout=20,
        )
    except Exception as exc:
        return {"ok": False, "error": str(exc)}
    if resp.status_code == 401:
        return {"ok": False, "error": "X rejected this session. Paste auth_token and ct0 again."}
    if resp.status_code != 200:
        return {"ok": False, "error": f"X returned {resp.status_code}"}
    try:
        payload = resp.json()
    except ValueError:
        return {"ok": False, "error": "X returned non-JSON"}
    messages = [
        str(item.get("message") or "")
        for item in (payload.get("errors") or [])
        if isinstance(item, dict)
    ]
    if any("Suspended" in message for message in messages):
        return {"ok": False, "error": "This X account is suspended, so history is blocked."}
    items, next_cursor = _tweet_cards(
        payload,
        ("bookmark_timeline_v2",),
        require_video=False,
        limit=20,
    )
    if not items and messages:
        return {"ok": False, "error": messages[0][:180]}
    return {"ok": True, "posts": items, "cursor": next_cursor, "count": len(items)}


def fetch_x_home(cursor: str) -> dict:
    session = load_x_session()
    if not session.get("auth_token") or not session.get("ct0"):
        return {"ok": False, "error": "Not logged in"}
    variables = {
        "count": 20,
        "requestContext": "launch" if not cursor else "ptr",
        **X_HISTORY_VARIABLES,
    }
    if cursor:
        variables["cursor"] = cursor
    url = f"https://x.com/i/api/graphql/{X_HOME_ID}/HomeTimeline"
    body = {
        "variables": variables,
        "features": X_SEARCH_FEATURES,
        "fieldToggles": X_SEARCH_TOGGLES,
    }
    try:
        import requests
        resp = requests.post(
            url,
            headers=_x_headers(session, "https://x.com/home"),
            json=body,
            timeout=20,
        )
    except Exception as exc:
        return {"ok": False, "error": str(exc)}
    if resp.status_code == 401:
        return {"ok": False, "error": "X rejected this session. Paste auth_token and ct0 again."}
    if resp.status_code != 200:
        return {"ok": False, "error": f"X returned {resp.status_code}"}
    try:
        payload = resp.json()
    except ValueError:
        return {"ok": False, "error": "X returned non-JSON"}
    messages = [
        str(item.get("message") or "")
        for item in (payload.get("errors") or [])
        if isinstance(item, dict)
    ]
    if any("Suspended" in message for message in messages):
        return {"ok": False, "error": "This X account is suspended, so the home timeline is blocked."}
    items, next_cursor = _tweet_cards(
        payload,
        ("home", "home_timeline_urt"),
        require_video=False,
        limit=20,
    )
    if not items and messages:
        return {"ok": False, "error": messages[0][:180]}
    return {"ok": True, "posts": items, "cursor": next_cursor}


def remove_x_bookmark(tweet_id: str) -> dict:
    if not tweet_id.isdigit() or not 1 <= len(tweet_id) <= 25:
        return {"ok": False, "error": "Unknown post"}
    session = load_x_session()
    if not session.get("auth_token") or not session.get("ct0"):
        return {"ok": False, "error": "Not logged in"}
    url = f"https://x.com/i/api/graphql/{X_UNBOOKMARK_ID}/BookmarkDelete"
    body = {"variables": {"tweetId": tweet_id}, "queryId": X_UNBOOKMARK_ID}
    try:
        import requests
        resp = requests.post(url, headers=_x_headers(session, "https://x.com/i/bookmarks"), json=body, timeout=20)
    except Exception as exc:
        return {"ok": False, "error": str(exc)}
    if resp.status_code == 401:
        return {"ok": False, "error": "X rejected this session. Paste auth_token and ct0 again."}
    if resp.status_code != 200:
        return {"ok": False, "error": f"X returned {resp.status_code}"}
    try:
        payload = resp.json()
    except ValueError:
        return {"ok": False, "error": "X returned non-JSON"}
    if (payload.get("data") or {}).get("tweet_bookmark_delete") == "Done":
        return {"ok": True}
    messages = [
        str(item.get("message") or "")
        for item in (payload.get("errors") or [])
        if isinstance(item, dict)
    ]
    return {"ok": False, "error": (messages[0][:180] if messages else "Could not remove bookmark")}


def add_x_bookmark(tweet_id: str) -> dict:
    if not tweet_id.isdigit() or not 1 <= len(tweet_id) <= 25:
        return {"ok": False, "error": "Unknown post"}
    session = load_x_session()
    if not session.get("auth_token") or not session.get("ct0"):
        return {"ok": False, "error": "Not logged in"}
    url = f"https://x.com/i/api/graphql/{X_BOOKMARK_ID}/BookmarkAdd"
    body = {"variables": {"tweetId": tweet_id}, "queryId": X_BOOKMARK_ID}
    try:
        import requests
        resp = requests.post(url, headers=_x_headers(session, "https://x.com/home"), json=body, timeout=20)
    except Exception as exc:
        return {"ok": False, "error": str(exc)}
    if resp.status_code == 401:
        return {"ok": False, "error": "X rejected this session. Paste auth_token and ct0 again."}
    if resp.status_code != 200:
        return {"ok": False, "error": f"X returned {resp.status_code}"}
    try:
        payload = resp.json()
    except ValueError:
        return {"ok": False, "error": "X returned non-JSON"}
    if (payload.get("data") or {}).get("tweet_bookmark_put") == "Done":
        return {"ok": True}
    messages = [
        str(item.get("message") or "")
        for item in (payload.get("errors") or [])
        if isinstance(item, dict)
    ]
    return {"ok": False, "error": (messages[0][:180] if messages else "Could not bookmark")}


def _tweet_summary(result: dict) -> dict:
    if result.get("__typename") == "TweetWithVisibilityResults":
        result = result.get("tweet") or {}
    if not isinstance(result, dict):
        return {}
    legacy = result.get("legacy") or {}
    details = result.get("details") or {}
    text = legacy.get("full_text") or legacy.get("text") or details.get("full_text") or ""
    urls = []
    _walk_videos(result, urls)
    core_user = (((result.get("core") or {}).get("user_results") or {}).get("result") or {})
    user = core_user.get("legacy") or {}
    screen = user.get("screen_name") or (core_user.get("core") or {}).get("screen_name") or ""
    media_list = ((legacy.get("extended_entities") or {}).get("media") or result.get("media_entities2") or [])
    media = media_list[0] if isinstance(media_list, list) and media_list else {}
    thumb = ""
    if isinstance(media, dict):
        thumb = media.get("media_url_https") or media.get("media_url") or ""
    thumb = thumb or _card_image(result)
    return {
        "id": legacy.get("id_str") or result.get("rest_id") or "",
        "text": text,
        "user": screen,
        "thumb": thumb,
        "url": urls[0] if urls else "",
        "reply_to": str(legacy.get("in_reply_to_status_id_str") or ""),
        "reply_count": int(legacy.get("reply_count") or 0),
    }


def _content_tweet(content: dict) -> dict:
    item = content.get("itemContent") or content
    if not isinstance(item, dict):
        return {}
    return _tweet_summary(((item.get("tweet_results") or {}).get("result") or {}))


def _x_detail_payload(session: dict, tweet_id: str):
    variables = {
        "focalTweetId": tweet_id,
        "rankingMode": "Recency",
        "includePromotedContent": False,
        "withCommunity": True,
        "withQuickPromoteEligibilityTweetFields": True,
        "withBirdwatchNotes": True,
        "withVoice": True,
        "with_rux_injections": False,
    }
    url = f"https://x.com/i/api/graphql/{X_DETAIL_ID}/TweetDetail"
    body = {"variables": variables, "features": X_SEARCH_FEATURES, "fieldToggles": X_SEARCH_TOGGLES}
    import requests
    resp = requests.post(url, headers=_x_headers(session, "https://x.com/"), json=body, timeout=20)
    if resp.status_code == 401:
        return None, "X rejected this session. Paste auth_token and ct0 again."
    if resp.status_code != 200:
        return None, f"X returned {resp.status_code}"
    try:
        payload = resp.json()
    except ValueError:
        return None, "X returned non-JSON"
    messages = [
        str(item.get("message") or "")
        for item in (payload.get("errors") or [])
        if isinstance(item, dict)
    ]
    if any("Suspended" in message for message in messages):
        return None, "This X account is suspended, so this post is blocked."
    return payload, (messages[0][:180] if messages else "")


def _thread_nodes(payload: dict) -> list:
    instructions = (
        ((payload.get("data") or {}).get("threaded_conversation_with_injections_v2") or {}).get("instructions") or []
    )
    nodes = []
    for inst in instructions:
        for entry in inst.get("entries") or []:
            content = entry.get("content") or {}
            if not isinstance(content, dict):
                continue
            if content.get("cursorType") or content.get("__typename") == "TimelineTimelineCursor":
                continue
            wrapped_items = content.get("items") or [content]
            for wrapped in wrapped_items:
                if not isinstance(wrapped, dict):
                    continue
                summary = _content_tweet(wrapped.get("item") or wrapped)
                if summary.get("id") and (summary.get("text") or summary.get("url")):
                    nodes.append(summary)
    return nodes


def _nest_comments(nodes: list, parent_id: str, depth: int = 0) -> list:
    if depth > 4:
        return []
    children = []
    for node in nodes:
        if node.get("reply_to") != parent_id or node.get("id") == parent_id:
            continue
        children.append({
            "id": node["id"],
            "user": node["user"],
            "text": node["text"],
            "replies": _nest_comments(nodes, node["id"], depth + 1),
        })
    return children


def fetch_x_post(tweet_id: str) -> dict:
    if not tweet_id.isdigit() or not 1 <= len(tweet_id) <= 25:
        return {"ok": False, "error": "Unknown post"}
    session = load_x_session()
    if not session.get("auth_token") or not session.get("ct0"):
        return {"ok": False, "error": "Not logged in"}
    try:
        payload, message = _x_detail_payload(session, tweet_id)
    except Exception as exc:
        return {"ok": False, "error": str(exc)}
    if payload is None:
        return {"ok": False, "error": message or "This post is not available."}
    nodes = _thread_nodes(payload)
    focal = next((node for node in nodes if node.get("id") == tweet_id), None) or (nodes[0] if nodes else {})
    if not focal:
        return {"ok": False, "error": message or "This post is not available."}
    seen = {node["id"] for node in nodes}
    parents = [
        node["id"] for node in nodes
        if node.get("reply_to") == tweet_id and node.get("reply_count", 0) > 0 and node.get("id")
    ][:20]
    if parents:
        from concurrent.futures import ThreadPoolExecutor

        def load_branch(parent_id):
            try:
                branch, _error = _x_detail_payload(session, parent_id)
            except Exception:
                return []
            return _thread_nodes(branch) if branch else []

        with ThreadPoolExecutor(max_workers=6) as pool:
            for branch_nodes in pool.map(load_branch, parents):
                for node in branch_nodes:
                    if node.get("id") and node["id"] not in seen:
                        seen.add(node["id"])
                        nodes.append(node)
    comments = _nest_comments(nodes, tweet_id)[:40]
    return {
        "ok": True,
        "post": {key: focal[key] for key in ("id", "text", "user", "thumb", "url")},
        "comments": comments,
    }


def download_x_video(url: str, slug: str, destination: str = "") -> dict:
    import requests

    folder = resolve_save_dir(destination) if destination else DOWNLOAD_DIR / "x"
    safe = re.sub(r"[^A-Za-z0-9._-]+", "_", slug or "video")[:80] or "video"
    dest = folder / f"{safe}.mp4"
    key = f"x:{safe}"
    with DOWNLOAD_LOCK:
        if DOWNLOAD_JOBS.get(key, {}).get("status") == "running":
            return {"ok": False, "detail": "This video is already downloading"}
        job = _blank_job("x", safe, str(folder))
        job.update(status="running", phase="downloading", started=time.time())
        DOWNLOAD_JOBS[key] = job
        if key not in DOWNLOAD_ORDER:
            DOWNLOAD_ORDER.append(key)
    part = None
    error = ""
    try:
        folder.mkdir(parents=True, exist_ok=True)
        with requests.get(url, headers={"user-agent": UA, "referer": "https://x.com/"}, timeout=60, stream=True) as resp:
            if resp.status_code != 200:
                raise ValueError(f"Download failed (HTTP {resp.status_code})")
            size = resp.headers.get("Content-Length", "")
            total = int(size) if size.isdigit() and not resp.headers.get("Content-Encoding") else 0
            written = 0
            with tempfile.NamedTemporaryFile(dir=folder, suffix=".part", delete=False) as handle:
                part = Path(handle.name)
                for chunk in resp.iter_content(256 * 1024):
                    written += handle.write(chunk)
                    with DOWNLOAD_LOCK:
                        job.update(done=written, total=total)
            if not written or (total and written != total):
                raise ValueError("Incomplete X download")
            part.replace(dest)
            if folder != DOWNLOAD_DIR / "x":
                logs = DOWNLOAD_DIR / "x"
                logs.mkdir(parents=True, exist_ok=True)
                (logs / f"{safe}.log").write_text(f"Done! Output: {dest}\n", encoding="utf-8")
    except requests.RequestException as exc:
        error = f"X download failed ({type(exc).__name__})"
    except (OSError, ValueError) as exc:
        error = str(exc)
    finally:
        with DOWNLOAD_LOCK:
            status = "failed" if error else "done"
            job.update(status=status, phase=status, finished=time.time(), detail=error)
        if part is not None:
            part.unlink(missing_ok=True)
    return {"ok": False, "detail": error} if error else {"ok": True, "output": str(dest)}


def _surrit_host(url: str) -> bool:
    host = (urlparse(url).hostname or "").lower()
    return host == "surrit.com" or host.endswith(".surrit.com")


def _open_browser_stream(target: str, headers: dict):
    """Surrit rejects the plain HTTP client. A browser TLS fingerprint is accepted."""
    try:
        from curl_cffi import requests as browser_requests
    except ImportError:
        return None
    try:
        return browser_requests.get(
            target,
            headers=headers,
            impersonate="chrome",
            timeout=60,
            allow_redirects=True,
            stream=True,
        )
    except Exception:
        return None


def open_media_response(target: str, site: str, range_header: str = ""):
    headers = {
        "User-Agent": UA,
        "Accept": "*/*",
        "Accept-Language": "zh-CN,zh;q=0.9,en;q=0.8",
        "Origin": site,
        "Referer": site.rstrip("/") + "/",
    }
    cookie = _cookie_for_url(target)
    if cookie:
        headers["Cookie"] = cookie
    if range_header:
        headers["Range"] = range_header
    if _surrit_host(target):
        opened = _open_browser_stream(target, headers)
        if opened is not None:
            return opened
    import requests

    return requests.get(
        target,
        headers=headers,
        stream=True,
        timeout=(8, 60),
        allow_redirects=True,
    )


class Handler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, fmt, *args):
        msg = _TOKEN_LOG_RE.sub("token=***", fmt % args)
        sys.stderr.write("%s - %s\n" % (self.log_date_time_string(), msg))

    def do_GET(self):
        parsed = urlparse(self.path)
        if parsed.path == "/api/drives":
            self.send_json(200, {"drives": list_drives()})
            return
        if parsed.path == "/api/download-settings":
            self.send_bytes(200, json.dumps(download_settings()).encode(), "application/json", [])
            return
        if parsed.path == "/api/creator-favourites":
            with closing(sqlite3.connect(DATABASE_PATH)) as db:
                db.row_factory = sqlite3.Row
                profiles = [dict(row) for row in db.execute("SELECT platform, path, name FROM creator_favourites")]
            self.send_bytes(200, json.dumps(profiles).encode(), "application/json", [])
            return
        if parsed.path == "/folder-settings.js":
            self.send_bytes(200, (INDEX_PATH.parent / "folder-settings.js").read_bytes(), "application/javascript", [])
            return
        if parsed.path in ("/", "/index.html", "/downloads", "/settings"):
            self.serve_index()
            return
        if parsed.path.startswith("/view/"):
            site_id, slash, _ = parsed.path[len("/view/"):].partition("/")
            site = site_by_id(site_id)
            if not slash or not site or not site["enabled"]:
                self.send_bytes(404, error_page("Unknown viewer page"), "text/html; charset=utf-8", [])
            else:
                self.serve_index()
            return
        if parsed.path in ("/favicon.ico", "/favicon.svg"):
            self.serve_favicon()
            return
        if parsed.path == "/api/open":
            self.serve_open()
            return
        if parsed.path == "/api/download":
            self.serve_download(start=False)
            return
        if parsed.path == "/api/downloads":
            self.send_json(200, downloads_payload())
            return
        if parsed.path == "/api/folders":
            self.serve_folders()
            return
        if parsed.path == "/proxy":
            self.serve_proxy()
            return
        if parsed.path == "/api/x/status":
            self.send_json(200, {"ok": True, "logged_in": x_logged_in()})
            return
        if parsed.path == "/api/x/videos":
            qs = parse_qs(parsed.query)
            query = (qs.get("q") or ["filter:videos"])[0]
            cursor = (qs.get("cursor") or [""])[0]
            self.send_json(200, fetch_x_videos(query, cursor))
            return
        if parsed.path == "/api/x/history":
            qs = parse_qs(parsed.query)
            cursor = (qs.get("cursor") or [""])[0]
            self.send_json(200, fetch_x_history(cursor))
            return
        if parsed.path == "/api/x/home":
            qs = parse_qs(parsed.query)
            cursor = (qs.get("cursor") or [""])[0]
            self.send_json(200, fetch_x_home(cursor))
            return
        if parsed.path == "/api/x/post":
            qs = parse_qs(parsed.query)
            tweet_id = (qs.get("id") or [""])[0]
            self.send_json(200, fetch_x_post(tweet_id))
            return
        if parsed.path == "/api/x/media":
            qs = parse_qs(parsed.query)
            media = (qs.get("url") or [""])[0]
            media_host = urlparse(media)
            if media_host.scheme != "https" or media_host.netloc != "video.twimg.com":
                self.send_json(400, {"detail": "Unsupported media"})
                return
            self.stream_media(media, "https://x.com")
            return
        self.send_bytes(404, error_page("Not found"), "text/html; charset=utf-8", [])

    def do_POST(self):
        path = urlparse(self.path).path
        if path in ("/api/download-settings", "/api/creator-favourites"):
            if not token_ok(self.headers.get("X-Viewer-Token", "")):
                self.send_json(403, {"detail": "Refresh the viewer and try again"})
                return
            try:
                size = int(self.headers.get("Content-Length") or 0)
                if not 0 < size <= 64000:
                    raise ValueError("Invalid settings size")
                data = json.loads(self.rfile.read(size))
                result = save_download_settings(data) if path == "/api/download-settings" else creator_favourite(data)
                self.send_json(200, result)
            except (ValueError, KeyError, TypeError, FetchError, OSError, sqlite3.Error) as exc:
                self.send_json(400, {"detail": str(exc)})
            return
        if path == "/api/download":
            self.serve_download(start=True)
            return
        if path == "/api/home-more":
            self.serve_home_more()
            return
        if path == "/api/x/login":
            self.serve_x_login()
            return
        if path == "/api/91porn/login":
            self.serve_91porn_login()
            return
        if path == "/api/x/logout":
            save_x_session({})
            self.send_json(200, {"ok": True, "logged_in": False})
            return
        if path == "/api/x/download":
            self.serve_x_download()
            return
        if path == "/api/x/unbookmark":
            length = int(self.headers.get("Content-Length") or "0")
            if length > 2000:
                self.send_json(400, {"ok": False, "error": "Request is too large"})
                return
            form = parse_qs(self.rfile.read(length).decode("utf-8", errors="replace"), keep_blank_values=True)
            self.send_json(200, remove_x_bookmark((form.get("id") or [""])[0].strip()))
            return
        if path == "/api/x/bookmark":
            length = int(self.headers.get("Content-Length") or "0")
            if length > 2000:
                self.send_json(400, {"ok": False, "error": "Request is too large"})
                return
            form = parse_qs(self.rfile.read(length).decode("utf-8", errors="replace"), keep_blank_values=True)
            self.send_json(200, add_x_bookmark((form.get("id") or [""])[0].strip()))
            return
        self.send_bytes(404, error_page("Not found"), "text/html; charset=utf-8", [])

    def serve_x_login(self):
        length = int(self.headers.get("Content-Length") or "0")
        if length > 20000:
            self.send_json(400, {"ok": False, "detail": "Request is too large"})
            return
        body = self.rfile.read(length) if length else b""
        form = parse_qs(body.decode("utf-8", errors="replace"), keep_blank_values=True)
        auth = (form.get("auth_token") or [""])[0].strip()
        ct0 = (form.get("ct0") or [""])[0].strip()
        if not auth or not ct0:
            self.send_json(400, {"ok": False, "detail": "Need auth_token and ct0"})
            return
        save_x_session({"auth_token": auth, "ct0": ct0})
        self.send_json(200, {"ok": True, "logged_in": True})

    def serve_91porn_login(self):
        length = int(self.headers.get("Content-Length") or "0")
        if length < 0 or length > 20000:
            self.send_bytes(
                400,
                porn91_login_page("", "Request is too large").encode("utf-8"),
                "text/html; charset=utf-8",
                [],
            )
            return
        body = self.rfile.read(length) if length else b""
        form = parse_qs(body.decode("utf-8", errors="replace"), keep_blank_values=True)
        username = (form.get("username") or [""])[0]
        password = (form.get("password") or [""])[0]
        nxt = porn91_next_path((form.get("next") or [""])[0])
        ok, message = porn91_login(username, password)
        if ok:
            self.send_redirect(nxt or "/api/open?site=91porn&page=1")
            return
        self.send_bytes(
            200,
            porn91_login_page(nxt, message).encode("utf-8"),
            "text/html; charset=utf-8",
            [],
        )

    def send_redirect(self, location: str):
        try:
            self.send_response(303)
            self.send_header("Location", location)
            self.send_header("Content-Length", "0")
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
        except (BrokenPipeError, ConnectionAbortedError, ConnectionResetError):
            pass

    def serve_x_download(self):
        length = int(self.headers.get("Content-Length") or "0")
        if length > 20000:
            self.send_json(400, {"ok": False, "detail": "Request is too large"})
            return
        body = self.rfile.read(length) if length else b""
        form = parse_qs(body.decode("utf-8", errors="replace"), keep_blank_values=True)
        url = (form.get("url") or [""])[0].strip()
        slug = (form.get("slug") or ["video"])[0].strip()
        if not url.startswith("https://"):
            self.send_json(400, {"ok": False, "detail": "Bad video URL"})
            return
        try:
            self.send_json(200, download_x_video(url, slug, (form.get("folder") or [""])[0]))
        except FetchError as exc:
            self.send_json(400, {"ok": False, "detail": str(exc)})


    def do_OPTIONS(self):
        path = urlparse(self.path).path
        if path == "/proxy":
            self.send_response(204)
            self.send_header("Access-Control-Allow-Origin", "*")
            self.send_header("Access-Control-Allow-Methods", "GET, OPTIONS")
            self.send_header("Access-Control-Allow-Headers", "Range")
            self.send_header("Access-Control-Max-Age", "86400")
            self.send_header("Content-Length", "0")
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            return
        if path not in ("/api/download", "/api/downloads", "/api/folders", "/api/home-more"):
            self.send_bytes(404, b"", "text/plain", [])
            return
        self.send_response(204)
        self.send_header("Access-Control-Allow-Origin", "*")
        self.send_header("Access-Control-Allow-Methods", "GET, POST, OPTIONS")
        self.send_header("Access-Control-Allow-Headers", "Content-Type")
        self.send_header("Content-Length", "0")
        self.send_header("Cache-Control", "no-store")
        self.end_headers()

    def serve_download(self, start: bool):
        length = int(self.headers.get("Content-Length") or "0")
        if length > 10000:
            self.send_json(400, {"ok": False, "status": "failed", "detail": "Request is too large"})
            return
        body = self.rfile.read(length) if length else b""
        site_id, slug, folder = download_fields(self.path, body, self.headers.get("Content-Type", ""))
        site = site_by_id(site_id)
        if site is None or not site.get("enabled") or not site.get("domain"):
            self.send_json(404, {"ok": False, "status": "failed", "detail": "Unknown tab"})
            return
        if not SLUG_RE.fullmatch(slug):
            self.send_json(400, {"ok": False, "status": "failed", "detail": "Unknown video"})
            return
        if start:
            payload = enqueue_download(site, slug, folder)
        else:
            payload = job_snapshot(site_id, slug)
        self.send_json(200 if payload.get("ok") else 409, payload)

    def serve_home_more(self):
        length = int(self.headers.get("Content-Length") or "0")
        if length > 10000:
            self.send_json(400, {"ok": False, "detail": "Request is too large"})
            return
        body = self.rfile.read(length) if length else b""
        form = parse_qs(body.decode("utf-8", errors="replace"), keep_blank_values=True)
        site_id = (form.get("site") or [""])[0].strip()
        recomm = (form.get("recomm") or [""])[0].strip()
        locale = (form.get("locale") or ["cn"])[0].strip() or "cn"
        raw_count = (form.get("count") or ["8"])[0]
        count = int(raw_count) if str(raw_count).isdigit() else 8
        count = max(1, min(count, 24))
        site = site_by_id(site_id)
        if site is None or not site.get("enabled") or not site.get("domain"):
            self.send_json(404, {"ok": False, "detail": "Unknown tab"})
            return
        if not _RECOMM_ID_RE.fullmatch(recomm):
            self.send_json(400, {"ok": False, "detail": "Unknown list"})
            return
        if not re.fullmatch(r"[A-Za-z]{2,12}", locale):
            locale = "cn"
        client = recombee_for_site(site)
        if not client:
            self.send_json(200, {"ok": False, "html": "", "recomm": ""})
            return
        items, next_id = fetch_more_items(client, recomm, count, locale)
        cards = render_result_cards(items, request_origin(self), TOKEN, site["domain"])
        self.send_json(200, {"ok": bool(cards), "html": cards, "recomm": next_id if cards else ""})

    def serve_folders(self):
        folder = (parse_qs(urlparse(self.path).query).get("path") or [""])[0]
        if len(folder) > 1000:
            self.send_json(400, {"ok": False, "detail": "That path is too long"})
            return
        try:
            root = (parse_qs(urlparse(self.path).query).get("root") or [""])[0]
            if root:
                root = resolve_save_dir(root)
                if not resolve_save_dir(folder).is_relative_to(root):
                    raise FetchError("Choose a destination inside the main folder")
            payload = list_folders(folder, include_all=parse_qs(urlparse(self.path).query).get("all") == ["1"])
            if root:
                payload["dirs"] = [item for item in payload["dirs"] if Path(item["path"]).resolve().is_relative_to(root)]
        except FetchError as exc:
            self.send_json(400, {"ok": False, "detail": str(exc)})
            return
        self.send_json(200, payload)

    def send_json(self, status: int, payload: dict):
        data = json.dumps(payload).encode("utf-8")
        self.send_bytes(
            status,
            data,
            "application/json; charset=utf-8",
            [("Access-Control-Allow-Origin", "*")],
        )

    def serve_favicon(self):
        if not FAVICON_PATH.is_file():
            self.send_bytes(204, b"", "image/svg+xml", [])
            return
        self.send_bytes(
            200,
            FAVICON_PATH.read_bytes(),
            "image/svg+xml",
            [("Cache-Control", "public, max-age=86400")],
        )

    def serve_index(self):
        if not INDEX_PATH.is_file():
            body = error_page("Missing static/index.html")
            self.send_bytes(500, body, "text/html; charset=utf-8", [])
            return
        payload = json.dumps(public_sites(), ensure_ascii=False).replace("<", "\\u003c")
        page = INDEX_PATH.read_text(encoding="utf-8").replace("__VIEWER_TOKEN__", TOKEN).replace("__SITES_JSON__", payload)
        self.send_bytes(
            200,
            page.encode("utf-8"),
            "text/html; charset=utf-8",
            [("X-Frame-Options", "DENY")],
        )

    def serve_open(self):
        """Open a configured tab's home page, or its search URL."""
        parsed = urlparse(self.path)
        qs = parse_qs(parsed.query, keep_blank_values=True)
        site = site_by_id((qs.get("site") or [""])[0])
        if site is None:
            self.send_bytes(
                404,
                error_page("Unknown tab"),
                "text/html; charset=utf-8",
                [("X-Upstream-Status", "0"), ("X-Body-Kind", "html")],
            )
            return
        if not site["enabled"] or not site["domain"]:
            self.send_bytes(
                200,
                error_page(f"{site['name']} is not set up yet."),
                "text/html; charset=utf-8",
                [("X-Upstream-Status", "0"), ("X-Body-Kind", "html")],
            )
            return
        query = (qs.get("q") or [""])[0].strip()
        if len(query) > 200:
            query = query[:200]
        raw_page = (qs.get("page") or ["1"])[0]
        page = int(raw_page) if raw_page.isdigit() else 1
        page = min(max(page, 1), MAX_LIST_PAGES)
        try:
            target = site_page_url(site, query, page)
            self.deliver_upstream(target, site["domain"], is_document=True)
        except FetchError as exc:
            self.send_bytes(
                502,
                error_page(str(exc)),
                "text/html; charset=utf-8",
                [("X-Upstream-Status", "0"), ("X-Body-Kind", "html")],
            )

    def serve_proxy(self):
        parsed = urlparse(self.path)
        qs = parse_qs(parsed.query, keep_blank_values=True)
        if not token_ok((qs.get("token") or [""])[0]):
            self.send_bytes(
                403,
                error_page("This viewer rejected the request"),
                "text/html; charset=utf-8",
                [("X-Upstream-Status", "0"), ("X-Body-Kind", "html")],
            )
            return
        is_document = self.headers.get("X-Viewer") == "document"
        try:
            target = target_from_query(self.path)
            site = clean_site_origin((qs.get("origin") or [""])[0], target)
        except FetchError as exc:
            self.send_bytes(
                502,
                error_page(str(exc)),
                "text/html; charset=utf-8",
                [("X-Upstream-Status", "0"), ("X-Body-Kind", "html")],
            )
            return
        if _looks_like_media(target):
            self.stream_media(target, site)
            return
        self.deliver_upstream(target, site, is_document)

    def stream_media(self, target: str, site: str):
        """Stream a full video or playlist. Documents stay on the 20 MB cap."""
        try:
            resp = open_media_response(target, site, self.headers.get("Range") or "")
        except Exception:
            self.send_bytes(502, error_page("Could not load the video"), "text/html; charset=utf-8", [])
            return
        try:
            final_url = str(getattr(resp, "url", "") or target)
            content_type = safe_content_type(resp.headers.get("Content-Type", ""), "application/octet-stream")
            path = urlparse(final_url).path.lower()
            if "mpegurl" in content_type.lower() or path.endswith((".m3u8", ".m3u")):
                raw = b""
                for chunk in resp.iter_content(64 * 1024):
                    if not chunk:
                        continue
                    raw += chunk
                    if len(raw) > 2 * 1024 * 1024:
                        self.send_bytes(502, error_page("Playlist is too large"), "text/html; charset=utf-8", [])
                        return
                if b"#EXTM3U" not in raw[:500]:
                    self.send_bytes(502, error_page("Could not load the video"), "text/html; charset=utf-8", [])
                    return
                text = rewrite_m3u8(raw.decode("utf-8", "replace"), final_url, request_origin(self), TOKEN, site)
                self.send_bytes(
                    200,
                    text.encode("utf-8"),
                    "application/vnd.apple.mpegurl",
                    [
                        ("Access-Control-Allow-Origin", "*"),
                        ("Access-Control-Expose-Headers", "Content-Length, Content-Range, Accept-Ranges"),
                    ],
                )
                return
            status = resp.status_code if resp.status_code else 200
            length = str(resp.headers.get("Content-Length") or "")
            content_range = (resp.headers.get("Content-Range") or "").replace("\r", "").replace("\n", "")
            self.send_response(status)
            self.send_header("Content-Type", content_type)
            self.send_header("Cache-Control", "no-store")
            self.send_header("Accept-Ranges", "bytes")
            self.send_header("Access-Control-Allow-Origin", "*")
            self.send_header("Access-Control-Expose-Headers", "Content-Length, Content-Range, Accept-Ranges")
            self.send_header("X-Content-Type-Options", "nosniff")
            if length.isdigit():
                self.send_header("Content-Length", length)
            else:
                self.send_header("Transfer-Encoding", "chunked")
            if content_range:
                self.send_header("Content-Range", content_range)
            self.end_headers()
            if length.isdigit():
                for chunk in resp.iter_content(256 * 1024):
                    if chunk:
                        self.wfile.write(chunk)
            else:
                for chunk in resp.iter_content(256 * 1024):
                    if not chunk:
                        continue
                    self.wfile.write(f"{len(chunk):X}\r\n".encode("ascii") + chunk + b"\r\n")
                self.wfile.write(b"0\r\n\r\n")
        except (BrokenPipeError, ConnectionAbortedError, ConnectionResetError):
            pass
        finally:
            resp.close()

    def deliver_upstream(self, target: str, site: str, is_document: bool):
        """GET target with Origin and Referer set to the site root, then render it."""
        origin = request_origin(self)
        try:
            status, body, content_type, final_url = fetch_upstream(
                target,
                self.headers.get("Accept", "*/*"),
                site,
            )
            matched_site = site_for_domain(site)
            if (
                matched_site
                and matched_site.get("id") == "91porn"
                and looks_like_html(content_type, body)
            ):
                gate_html = decode_body(body, content_type)
                gate_url = age_gate_target(gate_html, final_url)
                if gate_url and gate_url.rstrip("/") != final_url.rstrip("/"):
                    status, body, content_type, final_url = fetch_upstream(
                        gate_url,
                        self.headers.get("Accept", "*/*"),
                        site,
                    )
        except FetchError as exc:
            watch_slug = video_slug(target) if _is_91porn_watch(target) else ""
            page = build_91porn_watch_page(watch_slug, "", True, site, origin, TOKEN) if watch_slug else ""
            if page:
                self.send_bytes(
                    200,
                    page.encode("utf-8"),
                    "text/html; charset=utf-8",
                    [
                        ("X-Upstream-Status", "0"),
                        ("X-Body-Kind", "video"),
                        ("Referrer-Policy", "no-referrer"),
                        (
                            "Content-Security-Policy",
                            "sandbox allow-scripts allow-forms allow-popups allow-downloads",
                        ),
                    ],
                )
                return
            self.send_bytes(
                502,
                error_page(str(exc)),
                "text/html; charset=utf-8",
                [("X-Upstream-Status", "0"), ("X-Body-Kind", "html")],
            )
            return

        kind = classify(content_type, final_url, body)
        headers = [
            ("X-Upstream-Status", str(status)),
            ("X-Body-Kind", kind),
            ("Referrer-Policy", "no-referrer"),
        ]
        if len(final_url) < 1500:
            headers.append(("X-Upstream-Url", quote(final_url, safe="")))

        # Document responses stay HTTP 200 so the page can render upstream
        # error HTML. The real status is in X-Upstream-Status.
        client_status = 200 if is_document else status

        if looks_like_html(content_type, body):
            text = decode_body(body, content_type)
            matched = site_for_domain(site)
            if matched and matched.get("id") == "91porn":
                text = strip_91porn_chrome(text)
            if matched and matched.get("id") == "hanime1":
                text = strip_hanime_nav(text)
                if root_domain(final_url) == site:
                    text = hanime_download_controls(text, final_url, origin)
            slug = video_slug(final_url)
            if matched and matched.get("id") == "91porn" and slug:
                challenged = is_cloudflare_challenge(status, {}, body) or status >= 400
                page = build_91porn_watch_page(slug, text, challenged, site, origin, TOKEN)
                if page:
                    headers = [(key, value) for key, value in headers if key != "X-Body-Kind"]
                    headers.append(("X-Body-Kind", "video"))
                    headers.append(
                        (
                            "Content-Security-Policy",
                            "sandbox allow-scripts allow-forms allow-popups allow-downloads",
                        )
                    )
                    self.send_bytes(
                        client_status,
                        page.encode("utf-8"),
                        "text/html; charset=utf-8",
                        headers,
                    )
                    return
            playlist = find_m3u8(text) if slug else ""
            if slug and not playlist and matched and matched.get("id") == "supjav":
                playlist = supjav_playlist(text, site)
            if slug and (playlist or (matched and matched.get("id") == "supjav")):
                if matched and matched.get("id") == "jable":
                    side, bottom = [], jable_related(text, site, slug)
                    facts = extract_jable_facts(text, site)
                elif matched and matched.get("id") == "supjav":
                    side, bottom = [], supjav_related(text, site, slug)
                    facts = extract_supjav_facts(text, site)
                else:
                    side, bottom = fetch_recommendations(
                        text, site, slug, page_locale(text, final_url)
                    )
                    facts = extract_video_facts(text)
                page = render_video_page(
                    slug,
                    page_title(text, slug),
                    page_image(text),
                    bool(playlist),
                    site_id_for_domain(site),
                    origin,
                    TOKEN,
                    site,
                    facts,
                    side,
                    bottom,
                    playlist,
                )
                headers = [(key, value) for key, value in headers if key != "X-Body-Kind"]
                headers.append(("X-Body-Kind", "video"))
                headers.append(
                    (
                        "Content-Security-Policy",
                        "sandbox allow-scripts allow-forms allow-popups allow-downloads",
                    )
                )
                self.send_bytes(
                    client_status,
                    page.encode("utf-8"),
                    "text/html; charset=utf-8",
                    headers,
                )
                return
            on_search = "/search" in urlparse(final_url).path.lower()
            people = []
            items = []
            sections = []
            home = (matched or {}).get("home") or ""
            path = urlparse(final_url).path.rstrip("/")
            is_home = (
                bool(home)
                and path == home.rstrip("/")
                and list_page_number(final_url, site) == 1
                and "/search" not in path.lower()
            )
            if matched and matched.get("id") == "91porn" and path in ("", "/index.php", "/index"):
                is_home = True
            if matched and matched.get("id") == "jable":
                if is_home:
                    sections = extract_jable_home(text, site)
                    if not sections and is_result_list(final_url, text, site):
                        items = cards_for_page(text, site)
                elif is_result_list(final_url, text, site):
                    items = cards_for_page(text, site)
            elif matched and matched.get("id") in ("supjav", "91porn"):
                if is_result_list(final_url, text, site) or is_home:
                    items = cards_for_page(text, site)
            else:
                people = extract_actresses(text) if on_search else []
                items = extract_cards(text) if is_result_list(final_url, text, site) else []
                if is_home:
                    sections = fetch_home_sections(text, site, page_locale(text, final_url))
            if items or people or sections:
                page = render_ordered_list(
                    items, final_url, text, origin, TOKEN, site, people, sections
                )
                headers = [(key, value) for key, value in headers if key != "X-Body-Kind"]
                headers.append(("X-Body-Kind", "list"))
                headers.append(
                    (
                        "Content-Security-Policy",
                        "sandbox allow-scripts allow-forms allow-popups allow-downloads",
                    )
                )
                if matched and matched.get("id") == "91porn" and any(label in (text or "") for label in AGE_GATE_LABELS):
                    page += AGE_GATE_SCRIPT
                self.send_bytes(
                    client_status,
                    page.encode("utf-8"),
                    "text/html; charset=utf-8",
                    headers,
                )
                return
            text = prepare_html(text, final_url, origin, TOKEN, site)
            headers.append(
                (
                    "Content-Security-Policy",
                    "sandbox allow-scripts allow-forms allow-popups allow-downloads",
                )
            )
            self.send_bytes(
                client_status,
                text.encode("utf-8"),
                "text/html; charset=utf-8",
                headers,
            )
            return
        if is_document:
            wrapped = wrap_document(kind, final_url, body, origin, TOKEN, site)
            headers.append(
                (
                    "Content-Security-Policy",
                    "sandbox allow-scripts allow-forms allow-popups allow-downloads",
                )
            )
            self.send_bytes(client_status, wrapped, "text/html; charset=utf-8", headers)
            return
        if looks_like_css(content_type, final_url):
            text = rewrite_css(decode_body(body, content_type), final_url, origin, TOKEN, site)
            self.send_bytes(client_status, text.encode("utf-8"), "text/css; charset=utf-8", headers)
            return
        self.send_bytes(client_status, body, content_type, headers)

    def send_bytes(self, status: int, data: bytes, content_type: str, extra):
        try:
            self.send_response(status)
            self.send_header("Content-Type", content_type)
            self.send_header("Content-Length", str(len(data)))
            self.send_header("Cache-Control", "no-store")
            self.send_header("X-Content-Type-Options", "nosniff")
            for key, value in extra:
                self.send_header(key, value)
            self.end_headers()
            if data:
                self.wfile.write(data)
        except (BrokenPipeError, ConnectionAbortedError, ConnectionResetError):
            pass


def main():
    initialize_database()
    try:
        import requests  # noqa: F401
    except ImportError:
        print("Please install requests: pip install requests")
        sys.exit(1)

    parser = argparse.ArgumentParser(description="Fetch a link and render the HTML")
    parser.add_argument("--host", default="127.0.0.1")
    parser.add_argument("--port", type=int, default=8765)
    args = parser.parse_args()

    if not INDEX_PATH.is_file():
        print(f"Missing {INDEX_PATH}")
        sys.exit(1)

    class Server(ThreadingHTTPServer):
        daemon_threads = True

    try:
        httpd = Server((args.host, args.port), Handler)
    except OSError as exc:
        print(f"Could not listen on {args.host}:{args.port}: {exc}")
        sys.exit(1)

    home = next((site for site in SITES if site["enabled"]), None)
    if home:
        print(f"Home {home['domain']}{home['home']}")
    load_download_history()
    threading.Thread(target=download_worker, name="downloads", daemon=True).start()
    print(f"Page viewer at http://{args.host}:{args.port}")
    try:
        httpd.serve_forever()
    except KeyboardInterrupt:
        print("\nStopped")
    finally:
        with DOWNLOAD_LOCK:
            for job in DOWNLOAD_JOBS.values():
                proc = job.get("proc")
                if proc is not None and proc.poll() is None:
                    proc.terminate()
        httpd.server_close()


if __name__ == "__main__":
    main()
