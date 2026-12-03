#!/usr/bin/env python3
"""
Minimal HLS downloader example.
Shows how to call a link with a specific Origin / Referer, then download segments.

Usage:
    python download_hls.py "https://example.com/video.m3u8" --origin "https://example.com"
    python download_hls.py "https://missav.example/path/playlist.m3u8" --origin "https://missav.example" --output video.mp4
"""

import argparse
import os
import re
import shutil
import subprocess
import sys
from urllib.parse import urljoin, urlsplit

try:
    import requests
except ImportError:
    print("Please install requests: pip install requests")
    sys.exit(1)


def make_session(origin: str):
    """Create a session that sends a specific Origin and Referer."""
    session = requests.Session()
    host = urlsplit(origin).netloc
    session.headers.update({
        "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36",
        "Origin": origin.rstrip("/"),
        "Referer": origin.rstrip("/") + "/",
        "Accept": "*/*",
    })
    return session


def download_file(session, url: str, dest: str):
    print(f"Downloading: {url}")
    r = session.get(url, timeout=30)
    r.raise_for_status()
    with open(dest, "wb") as f:
        f.write(r.content)
    return dest


def parse_m3u8(text: str, base_url: str):
    """Very simple m3u8 parser – returns list of segment URLs."""
    segments = []
    for line in text.splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        segments.append(urljoin(base_url, line))
    return segments


def ffmpeg_path() -> str:
    """Prefer the ffmpeg.exe shipped in this project, then one on PATH."""
    local = os.path.join(os.path.dirname(os.path.abspath(__file__)), "ffmpeg", "ffmpeg.exe")
    if os.path.isfile(local):
        return local
    return shutil.which("ffmpeg") or ""


def main():
    parser = argparse.ArgumentParser(description="Simple HLS downloader with custom Origin")
    parser.add_argument("url", help="m3u8 playlist URL")
    parser.add_argument("--origin", required=True, help="Origin header value (e.g. https://missav.live)")
    parser.add_argument("--output", default="output.mp4", help="Output MP4 filename")
    parser.add_argument("--workdir", default="hls_temp", help="Temporary folder for segments")
    args = parser.parse_args()

    ffmpeg = ffmpeg_path()
    if not ffmpeg:
        print("ffmpeg was not found")
        sys.exit(1)

    os.makedirs(args.workdir, exist_ok=True)
    session = make_session(args.origin)

    # 1. Download the m3u8
    print(f"Fetching playlist with Origin: {args.origin}")
    r = session.get(args.url, timeout=30)
    r.raise_for_status()
    playlist_text = r.text

    if "#EXTM3U" not in playlist_text:
        print("Error: response is not a valid m3u8")
        sys.exit(1)

    # If it is a master playlist, take the first variant (simple example)
    if "#EXT-X-STREAM-INF" in playlist_text:
        for line in playlist_text.splitlines():
            line = line.strip()
            if line and not line.startswith("#"):
                args.url = urljoin(args.url, line)
                print(f"Following variant: {args.url}")
                r = session.get(args.url, timeout=30)
                r.raise_for_status()
                playlist_text = r.text
                break

    segments = parse_m3u8(playlist_text, args.url)
    if not segments:
        print("No segments found")
        sys.exit(1)

    print(f"Found {len(segments)} segments")

    # 2. Download all .ts segments
    ts_files = []
    for i, seg_url in enumerate(segments):
        ts_path = os.path.join(args.workdir, f"seg_{i:04d}.ts")
        download_file(session, seg_url, ts_path)
        ts_files.append(ts_path)

    # 3. Create concat list
    list_path = os.path.join(args.workdir, "list.txt")
    with open(list_path, "w", encoding="utf-8") as f:
        for ts in ts_files:
            # ffmpeg concat requires forward slashes or escaped paths
            f.write(f"file '{os.path.abspath(ts).replace(os.sep, '/')}'\n")

    # 4. Combine with ffmpeg
    print("Combining segments with ffmpeg...")
    cmd = [
        ffmpeg, "-y",
        "-f", "concat", "-safe", "0",
        "-i", list_path,
        "-c", "copy",
        "-bsf:a", "aac_adtstoasc",
        args.output,
    ]
    subprocess.run(cmd, check=True)

    print(f"Done! Output: {args.output}")


if __name__ == "__main__":
    main()
