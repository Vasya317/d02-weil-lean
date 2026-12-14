"""Reject Cyrillic in authored public text and companion source archives."""

import argparse
from pathlib import Path
import re
import subprocess
import unicodedata
from zipfile import ZipFile


UNICODE_ESCAPE = re.compile(r"\\(?:u([0-9a-fA-F]{4})|U([0-9a-fA-F]{8}))")
HTML_REFERENCE = re.compile(r"&#(?:(?:x|X)([0-9a-fA-F]{1,6})|([0-9]{1,7}));")
BINARY_MEDIA = {".avif", ".gif", ".ico", ".jpeg", ".jpg", ".pdf", ".png", ".webp"}


def is_cyrillic(character):
    return "CYRILLIC" in unicodedata.name(character, "")


def encoded_cyrillic(match):
    digits = match.group(1) or match.group(2)
    base = 10 if match.re is HTML_REFERENCE and match.group(2) else 16
    value = int(digits, base)
    return value <= 0x10FFFF and is_cyrillic(chr(value))


def check_text(text, location):
    for line_number, line in enumerate(text.splitlines(), 1):
        if (any(is_cyrillic(character) for character in line)
                or any(encoded_cyrillic(match) for match in UNICODE_ESCAPE.finditer(line))
                or any(encoded_cyrillic(match) for match in HTML_REFERENCE.finditer(line))):
            raise ValueError(f"{location}:{line_number}: Cyrillic is forbidden in public companion material")


def check_source_archive(path):
    with ZipFile(path) as archive:
        for member in archive.infolist():
            check_text(member.filename, f"{path} member name")
            if not member.is_dir() and Path(member.filename).suffix.lower() not in BINARY_MEDIA:
                check_text(archive.read(member).decode("utf-8-sig"), f"{path}!{member.filename}")


def check_checkout(root):
    tracked = subprocess.check_output(["git", "-C", str(root), "ls-files", "-z"])
    paths = tracked.decode("utf-8").split("\0")[:-1]
    if not paths:
        raise ValueError("No tracked companion sources found")
    for name in paths:
        check_text(name, "tracked file name")
        path = root / name
        if path.is_symlink() or not path.is_file():
            raise ValueError(f"{name}: expected a regular companion source file")
        if path.suffix.lower() not in BINARY_MEDIA:
            check_text(path.read_text(encoding="utf-8-sig"), name)
    return len(paths)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path.cwd())
    parser.add_argument("--source-archive", type=Path)
    parser.add_argument("--text-file", type=Path, action="append", default=[])
    args = parser.parse_args()
    try:
        count = check_checkout(args.root)
        if args.source_archive:
            check_source_archive(args.source_archive)
        for path in args.text_file:
            check_text(path.read_text(encoding="utf-8-sig"), path)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"{error}\n")
    print(f"PASS public language check for {count} tracked entries")


if __name__ == "__main__":
    main()
