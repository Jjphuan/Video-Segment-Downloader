#!/usr/bin/env python3
"""
Combine already-downloaded .ts segments into an MP4.
Assumes segments are in a folder (default: hls_temp) named seg_0000.ts, seg_0001.ts, ...

Usage:
    python combine_ts.py
    python combine_ts.py --folder hls_temp --output video.mp4
"""

import argparse
import glob
import os
import shutil
import subprocess
import sys


def ffmpeg_path() -> str:
    """Prefer the ffmpeg.exe shipped in this project, then one on PATH."""
    local = os.path.join(os.path.dirname(os.path.abspath(__file__)), "ffmpeg", "ffmpeg.exe")
    if os.path.isfile(local):
        return local
    return shutil.which("ffmpeg") or ""


def main():
    parser = argparse.ArgumentParser(description="Combine downloaded .ts segments into MP4")
    parser.add_argument("--folder", default="hls_temp", help="Folder containing seg_*.ts files")
    parser.add_argument("--output", default="output.mp4", help="Output MP4 filename")
    args = parser.parse_args()

    if not os.path.isdir(args.folder):
        print(f"Folder not found: {args.folder}")
        sys.exit(1)

    # Find all segment files, sorted by name
    pattern = os.path.join(args.folder, "seg_*.ts")
    ts_files = sorted(glob.glob(pattern))

    if not ts_files:
        print(f"No seg_*.ts files found in {args.folder}")
        sys.exit(1)

    print(f"Found {len(ts_files)} segments")

    # Create concat list
    list_path = os.path.join(args.folder, "list.txt")
    with open(list_path, "w", encoding="utf-8") as f:
        for ts in ts_files:
            # Use absolute path with forward slashes for ffmpeg
            abs_path = os.path.abspath(ts).replace("\\", "/")
            f.write(f"file '{abs_path}'\n")

    ffmpeg = ffmpeg_path()
    if not ffmpeg:
        print("ffmpeg was not found")
        sys.exit(1)

    print("Combining with ffmpeg...")
    cmd = [
        ffmpeg, "-y",
        "-f", "concat", "-safe", "0",
        "-i", list_path,
        "-c", "copy",
        "-bsf:a", "aac_adtstoasc",
        args.output,
    ]

    try:
        subprocess.run(cmd, check=True)
    except subprocess.CalledProcessError as e:
        print(f"\nffmpeg failed with exit code {e.returncode}")
        sys.exit(1)

    print(f"Done! Output: {os.path.abspath(args.output)}")


if __name__ == "__main__":
    main()
