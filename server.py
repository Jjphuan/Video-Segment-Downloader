#!/usr/bin/env python3
"""
Local viewer for the configured sites.

    python server.py

Set MISSAV_DOMAIN (or put it in a .env file next to this script). The home
page loads {MISSAV_DOMAIN}/dm247/cn. Search loads {MISSAV_DOMAIN}/cn/search/{query}.
Every upstream GET sends that site's root as Origin and Referer.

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
import socket
import subprocess
import sys
import threading
import time
import uuid
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qs, quote, unquote, urlencode, urljoin, urlparse, urlunparse

INDEX_PATH = Path(__file__).with_name("static") / "index.html"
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
    return [
        {
            "id": "missav",
            "name": "MISSAV",
            "domain": missav,
            "home": "/dm247/cn",
            "search": "/cn/search/{query}",
            "enabled": bool(missav),
        },
        {
            "id": "example-2",
            "name": "Example 2",
            "domain": "",
            "home": "/",
            "search": "/search/{query}",
            "enabled": False,
        },
        {
            "id": "example-3",
            "name": "Example 3",
            "domain": "",
            "home": "/",
            "search": "/search/{query}",
            "enabled": False,
        },
        {
            "id": "example-4",
            "name": "Example 4",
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
    return [{"id": site["id"], "name": site["name"], "enabled": site["enabled"]} for site in SITES]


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
        return text[: head.end()] + base_tag + text[head.end() :]
    return base_tag + text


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


def max_result_page(url: str, text: str) -> int:
    numbers = [int(n) for n in re.findall(r"[?&](?:amp;)?page=(\d+)", text)]
    numbers.append(page_number(url))
    return max(numbers) if numbers else 1


def is_result_list(url: str, text: str) -> bool:
    """A listing page, including the home page. A single video URL is not one."""
    if video_slug(url):
        return False
    return len(extract_cards(text)) >= 2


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


_VIDEO_PATH_RE = re.compile(r"/(?:dm\d+/)?cn/([^/]+)/?$", re.I)
_PACKER_RE = re.compile(
    r"\}\(\s*'((?:\\'|[^'])*)'\s*,\s*(\d+)\s*,\s*(\d+)\s*,\s*'((?:\\'|[^'])*)'\.split\('\|'\)"
)
_M3U8_RE = re.compile(r"https?://[^\\'\"\s>]+\.m3u8[^\\'\"\s>]*", re.I)


def video_slug(url: str) -> str:
    """Slug from /cn/{title} or /dm{number}/cn/{title}."""
    match = _VIDEO_PATH_RE.search(unquote(urlparse(url).path))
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
        return ""
    return html.unescape(match.group(1)).strip()


def site_id_for_domain(domain: str) -> str:
    domain = (domain or "").rstrip("/")
    for site in SITES:
        if (site.get("domain") or "").rstrip("/") == domain:
            return site["id"]
    return ""


def render_result_cards(items, viewer_origin: str, token: str, site: str) -> str:
    rows = []
    for item in items:
        slug = item["slug"]
        selectable = bool(SLUG_RE.fullmatch(slug or ""))
        if selectable:
            watch = f"{site.rstrip('/')}/cn/{quote(slug, safe='-_.')}"
        else:
            watch = item.get("href") or ""
        href = to_proxy(watch, watch, viewer_origin, token, site) if watch else ""
        preview_url = f"https://d.surrit.com/{quote(slug, safe='-_.')}/preview.mp4"
        preview = to_proxy(preview_url, preview_url, viewer_origin, token, site)
        image = ""
        if item.get("img"):
            src = to_proxy(item["img"], item["img"], viewer_origin, token, site)
            image = f'<img alt="" src="{html.escape(src, quote=True)}">'
        title = html.escape(item.get("title") or slug)
        meta = f'<span class="meta">{html.escape(item["meta"])}</span>' if item.get("meta") else ""
        pick = '<button type="button" class="pick">Select</button>' if selectable else ""
        view = f'<a class="view" href="{html.escape(href, quote=True)}">View</a>' if href else ""
        rows.append(
            "<li class=\"card\" data-slug=\"{slug}\" data-preview=\"{preview}\">"
            "<span class=\"thumb\">{image}<video muted loop playsinline preload=\"none\"></video>"
            "<span class=\"badge\" hidden></span></span>"
            "<span class=\"title\">{title}</span>{meta}"
            "<span class=\"actions\">{view}{pick}</span></li>".format(
                slug=html.escape(slug, quote=True),
                preview=html.escape(preview, quote=True),
                image=image,
                title=title,
                meta=meta,
                view=view,
                pick=pick,
            )
        )
    return "".join(rows)


def render_ordered_list(items, page_url: str, source_html: str, viewer_origin: str, token: str, site: str, people=None, sections=None) -> str:
    people = people or []
    current = page_number(page_url)
    found = max_result_page(page_url, source_html)
    if found > current:
        last = min(found, MAX_LIST_PAGES)
    elif len(items) >= PAGE_SIZE and current < MAX_LIST_PAGES:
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
        target = with_page(page_url, number)
        href = to_proxy(target, target, viewer_origin, token, site)
        return f'<a class="page" href="{html.escape(href, quote=True)}">{html.escape(label)}</a>'

    nav = []
    if items:
        if current > 1:
            nav.append(page_anchor(current - 1, "Previous"))
        nav.append(f'<span class="here">Page {current}</span>')
        if last > current:
            nav.append(page_anchor(current + 1, "Next"))
        summary = f"Page {current} · {len(items)} results"
    else:
        summary = f"{len(people)} results"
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
        recomm = section.get("recomm") or ""
        if recomm and site_id and _RECOMM_ID_RE.fullmatch(recomm):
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
    return f"""<!DOCTYPE html>
<html><head><meta charset="utf-8"><style>
body {{ margin: 0; background: #f4f6f8; color: #1c2430; font: 12px/1.35 "Segoe UI", sans-serif; }}
header {{
  position: sticky; top: 0; z-index: 2; display: flex; gap: 12px; align-items: center;
  background: #fff; border-bottom: 1px solid #e3e6ec; padding: 10px 12px; font-weight: 650; font-size: 13px;
}}
nav {{ display: flex; gap: 8px; align-items: center; font-weight: 550; }}
a.page, .here {{
  border: 1px solid #d5dbe3; border-radius: 999px; padding: 3px 10px; text-decoration: none; color: inherit;
}}
a.page:hover {{ border-color: #4c7dff; color: #2450c8; }}
ol {{
  display: grid;
  grid-template-columns: repeat(2, minmax(0, 1fr));
  gap: 10px;
  list-style: none;
  margin: 0;
  padding: 10px;
}}
@media (min-width: 700px) {{
  ol {{ grid-template-columns: repeat(3, minmax(0, 1fr)); }}
}}
@media (min-width: 1100px) {{
  ol {{ grid-template-columns: repeat(4, minmax(0, 1fr)); }}
}}
ol .card {{
  display: flex;
  flex-direction: column;
  align-items: stretch;
  gap: 6px;
  min-width: 0;
  background: #fff;
  border: 2px solid #e3e6ec;
  border-radius: 10px;
  padding: 6px;
}}
ol .card.selected {{ border-color: #d97706; background: #fff7ed; }}
.thumb {{ position: relative; width: 100%; aspect-ratio: 16 / 9; }}
.thumb img, .thumb video {{ width: 100%; height: 100%; object-fit: cover; border-radius: 6px; background: #e8ebf0; display: block; }}
.thumb video {{ position: absolute; inset: 0; display: none; background: #000; }}
ol .card:hover video {{ display: block; }}
.thumb video {{ z-index: 1; }}
.badge {{
  position: absolute; z-index: 2; left: 6px; top: 6px;
  border-radius: 999px; padding: 2px 7px; background: #d97706; color: #fff;
  font-size: 11px; font-weight: 700;
}}
.badge.queued {{ background: #4c7dff; }}
.badge.done {{ background: #0f7a3d; }}
.badge.failed {{ background: #b42318; }}
.actions {{ display: flex; gap: 6px; }}
a.view, button.pick, #download-selected {{
  border: 0; border-radius: 999px; padding: 4px 10px; font: inherit; font-size: 12px; font-weight: 650;
  text-align: center; text-decoration: none; cursor: pointer;
}}
a.view {{ flex: 1; background: #4c7dff; color: #fff; }}
button.pick {{ flex: 1; background: #fff; color: #1c2430; border: 1px solid #d5dbe3; }}
ol .card.selected button.pick {{ border-color: #d97706; color: #9a3412; background: #fff7ed; }}
#download-selected {{ background: #d97706; color: #fff; }}
#download-selected:disabled {{ opacity: 0.6; cursor: default; }}
#batch-note {{ color: #3c4658; font-weight: 550; font-size: 12px; }}
.recs {{ margin: 4px 0 18px; }}
.recs h2 {{ margin: 18px 14px 0; font-size: 16px; }}
.recs ol {{ padding-top: 8px; }}
button.more {{
  display: block; margin: 0 auto 8px; border: 0; background: transparent;
  color: #2450c8; font: inherit; font-weight: 650; cursor: pointer;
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
.meta {{ display: block; margin-top: 2px; color: #6b7280; font-weight: 400; font-size: 11px; }}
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
ul.people .count {{ color: #6b7280; font-size: 11px; }}
</style></head>
<body data-site="{html.escape(site_id, quote=True)}">
<header><span>{html.escape(summary)}</span><nav>{"".join(nav)}{batch}</nav></header>
{people_html}
{"<ol>" + cards_html + "</ol>" if cards_html else ""}
{sections_html}
<script>
function bindCard(card) {{
  if (card.dataset.bound) return;
  card.dataset.bound = "1";
  const video = card.querySelector("video");
  card.addEventListener("mouseenter", () => {{
    if (!video.getAttribute("src")) video.src = card.dataset.preview;
    const play = video.play();
    if (play) play.catch(() => {{}});
  }});
  card.addEventListener("mouseleave", () => {{
    video.pause();
    try {{ video.currentTime = 0; }} catch (err) {{}}
  }});
  const pick = card.querySelector("button.pick");
  if (!pick) return;
  pick.addEventListener("click", () => {{
    const on = card.classList.toggle("selected");
    pick.textContent = on ? "Selected" : "Select";
    pick.setAttribute("aria-pressed", on ? "true" : "false");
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
        watch = f"{site.rstrip('/')}/cn/{quote(slug, safe='-_.')}"
        href = to_proxy(watch, watch, viewer_origin, token, site)
        preview_url = f"https://d.surrit.com/{quote(slug, safe='-_.')}/preview.mp4"
        preview = to_proxy(preview_url, preview_url, viewer_origin, token, site)
        image = ""
        if item.get("img"):
            src = to_proxy(item["img"], item["img"], viewer_origin, token, site)
            image = f'<img alt="" src="{html.escape(src, quote=True)}">'
        meta = f'<span class="meta">{html.escape(item["meta"])}</span>' if item.get("meta") else ""
        rows.append(
            "<li><a href=\"{href}\" data-preview=\"{preview}\">"
            "<span class=\"thumb\">{image}<video muted loop playsinline preload=\"none\"></video></span>"
            "<span><span class=\"title\">{title}</span>{meta}</span></a></li>".format(
                href=html.escape(href, quote=True),
                preview=html.escape(preview, quote=True),
                image=image,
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
) -> str:
    cover = ""
    if image:
        src = to_proxy(image, image, viewer_origin, token, site)
        cover = f'<img alt="" src="{html.escape(src, quote=True)}">'
    heading = html.escape(title or slug)
    if ready and site_id:
        action = (
            '<p class="ready">Download ready</p>'
            '<section id="picker">'
            '<p class="k">Save to</p>'
            '<p id="save-path"></p>'
            '<div id="drives"></div>'
            '<div id="crumb"></div>'
            '<ul id="dirs"></ul>'
            '<p id="picker-note"></p>'
            '</section>'
            f'<button type="button" id="download" data-site="{html.escape(site_id, quote=True)}" '
            f'data-slug="{html.escape(slug, quote=True)}">Download</button>'
            '<p id="job"></p>'
        )
    elif ready:
        action = '<p class="ready">Download ready</p><p id="job">This tab cannot start a download.</p>'
    else:
        action = '<p class="missing">No playlist link on this page</p>'
    side_html = ""
    if side:
        side_html = f'<ol class="side">{render_watch_items(side, viewer_origin, token, site)}</ol>'
    bottom_html = ""
    if bottom:
        bottom_html = f'<ol class="bottom">{render_watch_items(bottom, viewer_origin, token, site)}</ol>'
    hover = ""
    if side or bottom:
        hover = """
<script>
document.querySelectorAll("a[data-preview]").forEach((link) => {
  const video = link.querySelector("video");
  link.addEventListener("mouseenter", () => {
    if (!video.getAttribute("src")) video.src = link.dataset.preview;
    const play = video.play();
    if (play) play.catch(() => {});
  });
  link.addEventListener("mouseleave", () => {
    video.pause();
    try { video.currentTime = 0; } catch (err) {}
  });
});
</script>"""
    return f"""<!DOCTYPE html>
<html><head><meta charset="utf-8"><style>
body {{ margin: 0; background: #f4f6f8; color: #1c2430; font: 14px/1.4 "Segoe UI", sans-serif; }}
main {{ max-width: 1100px; margin: 0 auto; padding: 16px; }}
main > img {{ width: 100%; aspect-ratio: 16 / 9; object-fit: cover; border-radius: 10px; background: #e8ebf0; display: block; }}
h1 {{ font-size: 16px; line-height: 1.35; margin: 12px 0 8px; }}
.ready {{ color: #0f7a3d; font-weight: 650; margin: 0 0 10px; }}
.missing {{ color: #8a5a00; margin: 0; }}
button {{
  border: 0; border-radius: 999px; padding: 8px 16px; background: #4c7dff; color: #fff;
  font: inherit; font-weight: 650; cursor: pointer;
}}
button:disabled {{ opacity: 0.6; cursor: default; }}
#job {{ min-height: 1.2em; color: #3c4658; font-size: 13px; }}
#picker {{ margin: 0 0 12px; }}
#save-path {{ margin: 0 0 8px; font-weight: 650; word-break: break-all; }}
#drives, #crumb {{ display: flex; flex-wrap: wrap; gap: 6px; margin: 0 0 8px; }}
button.drive, button.crumb, #dirs button {{
  border: 1px solid #d5dbe3; border-radius: 8px; background: #fff; color: #1c2430;
  font-weight: 550; padding: 6px 10px;
}}
button.drive.here, button.crumb.here {{ border-color: #4c7dff; color: #2450c8; }}
#dirs {{
  list-style: none; margin: 0 0 8px; padding: 0; max-height: 240px; overflow: auto;
  border: 1px solid #e3e6ec; border-radius: 10px; background: #fff;
}}
#dirs button {{
  display: block; width: 100%; text-align: left; border: 0; border-radius: 0;
  border-bottom: 1px solid #eef1f5;
}}
#dirs button:hover {{ background: #f4f7ff; }}
#picker-note {{ margin: 0; min-height: 1.2em; color: #8a5a00; font-size: 13px; }}
.facts {{ display: grid; gap: 6px; margin: 12px 0; font-size: 13px; }}
.fact {{ display: grid; grid-template-columns: 4.5em minmax(0, 1fr); gap: 8px; }}
.k {{ color: #5c677a; }}
.v {{ min-width: 0; line-height: 1.45; }}
.v a {{ color: #2450c8; text-decoration: none; }}
.v a:hover {{ text-decoration: underline; }}
ol {{ list-style: none; margin: 18px 0 0; padding: 0; }}
ol a {{
  min-width: 0; text-decoration: none; color: inherit; background: #fff;
  border: 1px solid #e3e6ec; border-radius: 10px; padding: 6px;
}}
.thumb {{ position: relative; width: 100%; aspect-ratio: 16 / 9; }}
.thumb img, .thumb video {{ width: 100%; height: 100%; object-fit: cover; border-radius: 6px; background: #e8ebf0; display: block; }}
.thumb video {{ position: absolute; inset: 0; display: none; background: #000; }}
ol a:hover video {{ display: block; }}
ol .title {{
  display: -webkit-box; -webkit-line-clamp: 2; -webkit-box-orient: vertical;
  overflow: hidden; font-size: 12px; font-weight: 600; line-height: 1.35;
}}
ol .meta {{ display: block; margin-top: 2px; color: #6b7280; font-weight: 400; font-size: 11px; }}
ol.side {{ display: grid; gap: 12px; }}
ol.side a {{ display: grid; grid-template-columns: 165px minmax(0, 1fr); gap: 12px; align-items: center; }}
ol.bottom {{
  display: grid; grid-template-columns: repeat(2, minmax(0, 1fr)); gap: 10px;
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
{cover}
<h1>{heading}</h1>
{render_video_facts(facts or [], viewer_origin, token, site)}
{action}
{side_html}
{bottom_html}
</main>
{hover}
<script>
const button = document.getElementById("download");
const job = document.getElementById("job");
let savePath = "";
const pickerNote = document.getElementById("picker-note");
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
      return true;
    }}
    if (data.status === "running") {{
      if (data.phase === "combining") job.textContent = "Combining…" + retry;
      else if (data.total) job.textContent = "Downloading " + data.percent + "% · " + data.done + "/" + data.total + retry;
      else job.textContent = "Downloading…" + retry;
      button.disabled = true;
      return true;
    }}
    if (data.status === "done") {{
      job.textContent = "Saved to " + (data.output || "downloads");
      button.disabled = false;
      button.textContent = "Download";
      return false;
    }}
    if (data.status === "failed" || data.ok === false) {{
      job.textContent = data.detail || "Download failed";
      button.disabled = false;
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
    try {{
      const body = new URLSearchParams({{ site, slug, folder: savePath }});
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


def fetch_upstream(url: str, accept: str, site: str):
    import requests

    session = requests.Session()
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
        print(f"upstream {resp.status_code} {parts.hostname} origin={site}")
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
    if extra:
        raw += ("&" if urlparse(raw).query else "?") + urlencode(extra)
    return raw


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


def remember_save_dir(folder: Path):
    global SAVE_DIR
    with SAVE_LOCK:
        SAVE_DIR = folder


def current_save_dir() -> Path:
    with SAVE_LOCK:
        folder = SAVE_DIR
    try:
        folder.mkdir(parents=True, exist_ok=True)
    except OSError:
        pass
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


def list_folders(folder: str) -> dict:
    """Drives plus the folders inside the requested path."""
    resolved = resolve_save_dir(folder)
    names = []
    try:
        children = list(resolved.iterdir())
    except OSError:
        children = []
    for child in children:
        try:
            if child.name.startswith(".") or not child.is_dir():
                continue
        except OSError:
            continue
        names.append(child.name)
    names.sort(key=str.lower)
    parent = "" if resolved.parent == resolved else str(resolved.parent)
    remember_save_dir(resolved)
    return {
        "ok": True,
        "path": str(resolved),
        "parent": parent,
        "drives": list_drives(),
        "crumbs": path_crumbs(resolved),
        "dirs": [{"name": name, "path": str(resolved / name)} for name in names[:400]],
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
    page_url = site["domain"].rstrip("/") + "/cn/" + quote(slug, safe="-_.")
    try:
        status, body, content_type, _final_url = fetch_upstream(page_url, "text/html", site["domain"])
    except FetchError as exc:
        return str(exc)
    playlist = ""
    if looks_like_html(content_type, body):
        playlist = find_m3u8(decode_body(body, content_type))
    if not playlist:
        if status < 400:
            return "No playlist link on this page"
        return f"Video page returned {status}"
    output = Path(job["folder"]) / f"{slug}.mp4"
    try:
        output.parent.mkdir(parents=True, exist_ok=True)
        parts = DOWNLOAD_DIR / site["id"]
        parts.mkdir(parents=True, exist_ok=True)
        workdir = parts / f"{slug}-parts"
        workdir.mkdir(parents=True, exist_ok=True)
        log_path = parts / f"{slug}.log"
        log_file = open(log_path, "w", encoding="utf-8")
    except OSError as exc:
        return f"Could not prepare the download folder: {exc}"
    env = os.environ.copy()
    env["PYTHONUNBUFFERED"] = "1"
    try:
        proc = subprocess.Popen(
            [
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
            ],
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
        for log in site_dir.glob("*.log"):
            slug = log.stem
            if "-" not in slug or not SLUG_RE.fullmatch(slug):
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
    remember_save_dir(chosen)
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


def render_downloads_page() -> str:
    return """<!DOCTYPE html>
<html><head><meta charset="utf-8"><style>
body { margin: 0; background: #f4f6f8; color: #1c2430; font: 13px/1.4 "Segoe UI", sans-serif; }
header {
  position: sticky; top: 0; z-index: 2; background: #fff; border-bottom: 1px solid #e3e6ec;
  padding: 12px 14px; font-weight: 650;
}
main { max-width: 860px; margin: 0 auto; padding: 8px 14px 24px; }
h2 { margin: 16px 0 8px; font-size: 13px; }
ul { list-style: none; margin: 0; padding: 0; display: grid; gap: 8px; }
li { background: #fff; border: 1px solid #e3e6ec; border-radius: 10px; padding: 10px 12px; }
li.empty { color: #6b7280; background: transparent; border-style: dashed; }
.top { display: flex; justify-content: space-between; gap: 12px; align-items: baseline; }
strong { font-size: 13px; }
.top span { color: #3c4658; font-size: 12px; font-weight: 650; white-space: nowrap; }
.bar { height: 8px; margin-top: 8px; border-radius: 999px; background: #e8ebf0; overflow: hidden; }
.bar span { display: block; height: 100%; background: #d97706; width: 0; }
p { margin: 6px 0 0; color: #5c677a; font-size: 12px; word-break: break-all; }
</style></head>
<body>
<header id="summary">Downloads</header>
<main>
<p>Up to """ + str(MAX_DOWNLOADS) + """ at once. A failed download retries """ + str(MAX_RETRIES) + """ times.</p>
<section><h2>Downloading</h2><ul id="running"></ul></section>
<section><h2>Queued</h2><ul id="queued"></ul></section>
<section><h2>Completed</h2><ul id="done"></ul></section>
<section><h2>Failed</h2><ul id="failed"></ul></section>
</main>
<script>
const RETRIES = """ + str(MAX_RETRIES) + """;
function label(job) {
  const retry = job.retries ? " · retry " + job.retries + " of " + (job.retry_limit || RETRIES) : "";
  if (job.status === "running") {
    if (job.phase === "combining") return "Combining" + retry;
    if (job.total) return job.percent + "% · " + job.done + " / " + job.total + retry;
    return "Starting" + retry;
  }
  if (job.status === "queued") return "Waiting" + retry;
  if (job.status === "done") return "Saved";
  return "Failed";
}
function renderJob(job) {
  const item = document.createElement("li");
  const top = document.createElement("div");
  top.className = "top";
  const name = document.createElement("strong");
  name.textContent = job.slug;
  const state = document.createElement("span");
  state.textContent = label(job);
  top.append(name, state);
  item.appendChild(top);
  if (job.status === "running" || job.status === "done") {
    const bar = document.createElement("div");
    bar.className = "bar";
    const fill = document.createElement("span");
    fill.style.width = (job.percent || 0) + "%";
    bar.appendChild(fill);
    item.appendChild(bar);
  }
  const note = job.status === "done" ? (job.output || "") : (job.detail || "");
  if (note) {
    const line = document.createElement("p");
    line.textContent = note;
    item.appendChild(line);
  }
  return item;
}
function fillList(id, jobs, empty) {
  const list = document.getElementById(id);
  list.replaceChildren();
  if (!jobs.length) {
    const item = document.createElement("li");
    item.className = "empty";
    item.textContent = empty;
    list.appendChild(item);
    return;
  }
  jobs.forEach((job) => list.appendChild(renderJob(job)));
}
async function refresh() {
  try {
    const res = await fetch("/api/downloads");
    const data = await res.json();
    const jobs = data.jobs || [];
    document.getElementById("summary").textContent =
      "Downloading " + (data.running || 0) + " of " + (data.limit || 3) + " · Queued " + (data.queued || 0);
    fillList("running", jobs.filter((job) => job.status === "running"), "Nothing downloading");
    fillList("queued", jobs.filter((job) => job.status === "queued"), "Nothing queued");
    const done = jobs.filter((job) => job.status === "done").sort((a, b) => (b.finished || 0) - (a.finished || 0));
    fillList("done", done, "Nothing completed");
    fillList("failed", jobs.filter((job) => job.status === "failed"), "Nothing failed");
  } catch (err) {
    document.getElementById("summary").textContent = "Could not read downloads";
  }
  setTimeout(refresh, 1000);
}
refresh();
</script>
</body></html>"""


class Handler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, fmt, *args):
        msg = _TOKEN_LOG_RE.sub("token=***", fmt % args)
        sys.stderr.write("%s - %s\n" % (self.log_date_time_string(), msg))

    def do_GET(self):
        parsed = urlparse(self.path)
        if parsed.path in ("/", "/index.html"):
            self.serve_index()
            return
        if parsed.path == "/favicon.ico":
            self.send_bytes(204, b"", "image/x-icon", [])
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
        if parsed.path == "/downloads":
            self.serve_downloads_page()
            return
        if parsed.path == "/api/folders":
            self.serve_folders()
            return
        if parsed.path == "/proxy":
            self.serve_proxy()
            return
        self.send_bytes(404, error_page("Not found"), "text/html; charset=utf-8", [])

    def do_POST(self):
        if urlparse(self.path).path == "/api/download":
            self.serve_download(start=True)
            return
        if urlparse(self.path).path == "/api/home-more":
            self.serve_home_more()
            return
        self.send_bytes(404, error_page("Not found"), "text/html; charset=utf-8", [])

    def do_OPTIONS(self):
        if urlparse(self.path).path not in ("/api/download", "/api/downloads", "/api/folders", "/api/home-more"):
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

    def serve_downloads_page(self):
        self.send_bytes(
            200,
            render_downloads_page().encode("utf-8"),
            "text/html; charset=utf-8",
            [
                (
                    "Content-Security-Policy",
                    "sandbox allow-scripts allow-forms allow-popups allow-downloads",
                )
            ],
        )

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
            payload = list_folders(folder)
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

    def serve_index(self):
        if not INDEX_PATH.is_file():
            body = error_page("Missing static/index.html")
            self.send_bytes(500, body, "text/html; charset=utf-8", [])
            return
        payload = json.dumps(public_sites(), ensure_ascii=False).replace("<", "\\u003c")
        page = INDEX_PATH.read_text(encoding="utf-8").replace("__SITES_JSON__", payload)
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
        self.deliver_upstream(target, site, is_document)

    def deliver_upstream(self, target: str, site: str, is_document: bool):
        """GET target with Origin and Referer set to the site root, then render it."""
        origin = request_origin(self)
        try:
            status, body, content_type, final_url = fetch_upstream(
                target,
                self.headers.get("Accept", "*/*"),
                site,
            )
        except FetchError as exc:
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
            slug = video_slug(final_url)
            playlist = find_m3u8(text) if slug else ""
            if slug and playlist:
                side, bottom = fetch_recommendations(
                    text, site, slug, page_locale(text, final_url)
                )
                page = render_video_page(
                    slug,
                    page_title(text, slug),
                    page_image(text),
                    True,
                    site_id_for_domain(site),
                    origin,
                    TOKEN,
                    site,
                    extract_video_facts(text),
                    side,
                    bottom,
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
            people = extract_actresses(text) if on_search else []
            items = extract_cards(text) if is_result_list(final_url, text) else []
            if items or people:
                sections = []
                matched = next(
                    (
                        entry for entry in SITES
                        if (entry.get("domain") or "").rstrip("/") == (site or "").rstrip("/")
                    ),
                    None,
                )
                home = (matched or {}).get("home") or ""
                path = urlparse(final_url).path.rstrip("/")
                if (
                    home
                    and path == home.rstrip("/")
                    and page_number(final_url) == 1
                    and "/search" not in path.lower()
                ):
                    sections = fetch_home_sections(text, site, page_locale(text, final_url))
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
