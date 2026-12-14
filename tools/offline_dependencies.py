"""Pack exact Lake dependency Git objects and restore them with transports disabled."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import json
import os
from pathlib import Path
import re
import subprocess
import tarfile
import tempfile

from export_proofs import sha256


ARCHIVE = "dependency-git-snapshots.tar.gz"
SCHEMA = "lean-companion-locked-git-packs-v1"
REVISION = re.compile(r"[0-9a-f]{40}")
GIT_ENV = dict(os.environ, GIT_ALLOW_PROTOCOL="file", GIT_NO_LAZY_FETCH="1", GIT_TERMINAL_PROMPT="0",
               GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull)


def git(repo, *args, **kwargs):
    return subprocess.run(["git", "-c", "core.autocrlf=false", "-c", f"core.hooksPath={os.devnull}",
                           "-C", repo, *args], env=GIT_ENV, check=True, **kwargs)


def lock(root):
    path = root / "lake-manifest.json"
    data = json.loads(path.read_bytes())
    if data["packagesDir"] != ".lake/packages":
        raise ValueError("Unexpected Lake packages directory")
    pins = {}
    for package in data["packages"]:
        name, revision = package["name"], package["rev"]
        if (package["type"] != "git" or package.get("subDir") is not None
                or not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_-]*", name)
                or not REVISION.fullmatch(revision) or name in pins):
            raise ValueError(f"Unsupported dependency entry: {name}")
        pins[name] = {"commit": revision, "upstream": package["url"]}
    return sha256(path), pins


def make_pack(root, stage, name, pin):
    source = root / ".lake/packages" / name
    head = git(source, "rev-parse", "HEAD", capture_output=True, text=True).stdout.strip()
    if head != pin["commit"]:
        raise ValueError(f"{name}: expected {pin['commit']}, found {head}")
    shallow = (source / ".git/shallow")
    boundaries = sorted(shallow.read_text(encoding="ascii").splitlines()) if shallow.exists() else []
    if not all(REVISION.fullmatch(value) for value in boundaries):
        raise ValueError(f"{name}: invalid shallow boundary")
    path = stage / f"{name}.pack"
    with path.open("xb") as stream:
        git(source, "pack-objects", "--stdout", "--threads=1", "--revs",
            input=f"{pin['commit']}\n".encode("ascii"), stdout=stream)
    return {"file": path.name, "bytes": path.stat().st_size, "sha256": sha256(path),
            "shallow_boundaries": boundaries}


def pack(root, output):
    lock_sha, pins = lock(root)
    output.mkdir(parents=True, exist_ok=False)
    archive_path = output / ARCHIVE
    with tempfile.TemporaryDirectory(prefix="git-packs-", dir=output) as temp:
        stage = Path(temp)
        with ThreadPoolExecutor(max_workers=4) as pool:
            results = {name: pool.submit(make_pack, root, stage, name, pins[name]) for name in sorted(pins)}
            packs = {name: task.result() for name, task in results.items()}
        with archive_path.open("xb") as raw, gzip.GzipFile(
            fileobj=raw, filename="", mode="wb", mtime=0
        ) as zipped, tarfile.open(fileobj=zipped, mode="w|") as archive:
            for record in packs.values():
                info = tarfile.TarInfo(record["file"])
                info.size = record["bytes"]
                with (stage / info.name).open("rb") as stream:
                    archive.addfile(info, stream)
    manifest = {
        "schema": SCHEMA,
        "lake_manifest_sha256": lock_sha,
        "archive": {"file": ARCHIVE, "bytes": archive_path.stat().st_size, "sha256": sha256(archive_path)},
        "pins": pins,
        "packs": packs,
    }
    (output / "dependencies.json").write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n",
                                               encoding="utf-8", newline="\n")
    print(f"Packed {len(pins)} exact Git revisions in {archive_path.stat().st_size} bytes")


def restore(root, directory):
    lock_sha, pins = lock(root)
    manifest = json.loads((directory / "dependencies.json").read_bytes())
    if manifest["schema"] != SCHEMA or manifest["lake_manifest_sha256"] != lock_sha or manifest["pins"] != pins:
        raise ValueError("Snapshot manifest is not bound to this Lake lock")
    archive_path = directory / ARCHIVE
    archive_spec = manifest["archive"]
    if (archive_spec["file"] != ARCHIVE or archive_spec["bytes"] != archive_path.stat().st_size
            or archive_spec["sha256"] != sha256(archive_path)):
        raise ValueError("Dependency archive digest or size mismatch")
    packs = manifest["packs"]
    if set(packs) != set(pins):
        raise ValueError("Dependency pack membership differs from the lock")
    lake = root / ".lake"
    if lake.exists():
        raise FileExistsError("Use a fresh checkout with no .lake directory")
    with tempfile.TemporaryDirectory(prefix="git-restore-", dir=root) as temp:
        stage = Path(temp)
        packages = stage / "packages"
        packages.mkdir()
        with tarfile.open(archive_path, "r:gz") as archive:
            members = archive.getmembers()
            expected = {f"{name}.pack" for name in pins}
            if len(members) != len(expected) or {item.name for item in members} != expected:
                raise ValueError("Unexpected archive membership")
            for name in sorted(pins):
                record, pin = packs[name], pins[name]
                filename = f"{name}.pack"
                info = archive.getmember(filename)
                if not info.isfile() or record["file"] != filename or info.size != record["bytes"]:
                    raise ValueError(f"Unexpected pack entry: {name}")
                boundaries = record["shallow_boundaries"]
                if not all(REVISION.fullmatch(value) for value in boundaries):
                    raise ValueError(f"Invalid shallow boundary: {name}")
                pack_file = stage / filename
                with archive.extractfile(info) as source, pack_file.open("xb") as dest:
                    while chunk := source.read(1024 * 1024):
                        dest.write(chunk)
                if sha256(pack_file) != record["sha256"]:
                    raise ValueError(f"Pack hash mismatch: {name}")
                checkout = packages / name
                checkout.mkdir()
                git(checkout, "init", "-q", "--template=")
                if boundaries:
                    (checkout / ".git/shallow").write_text("\n".join(boundaries) + "\n", encoding="ascii")
                with pack_file.open("rb") as stream:
                    git(checkout, "index-pack", "--stdin", "--strict", stdin=stream, stdout=subprocess.DEVNULL)
                git(checkout, "checkout", "--quiet", "--detach", pin["commit"])
                git(checkout, "remote", "add", "origin", pin["upstream"])
                git(checkout, "fsck", "--full", "--no-reflogs")
        lake.mkdir()
        packages.rename(lake / "packages")
    print(f"Restored {len(pins)} exact Git revisions with transports disabled")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("pack", "restore"))
    parser.add_argument("project", type=Path, help="Checkout with the exact lake-manifest.json")
    parser.add_argument("directory", type=Path, help="Dependency bundle directory")
    args = parser.parse_args()
    operation = pack if args.mode == "pack" else restore
    operation(args.project.resolve(strict=True), args.directory.resolve())


if __name__ == "__main__":
    main()
