"""Verify the downloadable files for the exact tagged companion checkout."""

import argparse
import hashlib
import json
from pathlib import Path, PureWindowsPath
import re
import subprocess


ROOT = Path(__file__).resolve().parents[1]
DOI = "10.5281/zenodo.22075464"
PROOF = "d02-comparator-exports.zip"
GRAPH = "d02-proof-dependencies.zip"
SOURCE_PREFIX = "d02-weil-lean-source-"
PAPER = "exact_weil_rank_v0.2.0_public.zip"
PAPER_SHA256 = "ee8af9714544ffb6e2f289d68d50ac969d695c6cdb5456579090445218997dc9"
DEPENDENCIES = "dependency-git-snapshots.tar.gz"
REQUIRED = {PROOF, GRAPH, PAPER, DEPENDENCIES, "dependencies.json", "negative-control.json"}


def describe(path):
    with path.open("rb") as stream:
        return {"bytes": path.stat().st_size, "sha256": hashlib.file_digest(stream, "sha256").hexdigest()}


def file_pin(entry):
    return {"bytes": entry["bytes"], "sha256": entry["sha256"]}


def load_manifest(path, commit, draft):
    info = json.loads(path.read_bytes())
    schema = "lean-companion-combined-release-draft-v1" if draft else "lean-companion-release-assets-v1"
    commit_field = "draft_git_commit" if draft else "git_commit"
    if info["schema"] != schema or info[commit_field] != commit or info["paper_doi"] != DOI:
        raise ValueError("Asset manifest differs from the expected paper, commit or release kind")
    toolchain = (ROOT / "lean-toolchain").read_text(encoding="ascii").strip()
    if info["toolchain"] != toolchain:
        raise ValueError("Asset manifest has a different Lean toolchain")
    entries = {}
    seen = {path.name.casefold()}
    for row in info["assets"]:
        name, size, digest = row["name"], row["bytes"], row["sha256"]
        if (not re.fullmatch(r"[a-zA-Z0-9][a-zA-Z0-9_.-]*", name) or name.endswith(".")
                or PureWindowsPath(name).is_reserved()
                or name.casefold() in seen or type(size) is not int or size <= 0
                or not re.fullmatch(r"[a-f0-9]{64}", digest)):
            raise ValueError(f"Invalid or duplicate release asset: {name}")
        entries[name] = file_pin(row)
        seen.add(name.casefold())

    proof_pin = json.loads((ROOT / "docs/verification/proof-exports.json").read_bytes())
    windows_pin = json.loads((ROOT / "docs/verification/toolchain-windows.json").read_bytes())
    source_archives = [name for name in entries if name.startswith(SOURCE_PREFIX) and name.endswith(".zip")]
    required = REQUIRED | {windows_pin["file"]}
    if not draft:
        required.update({"cold-source-build-v1.json", "local-consumer-rehearsal-v1.json",
                         "source-files.json"})
        if len(entries.keys() & {"kernel-replay-v1.json", "native-kernel-replay-v1.json"}) != 1:
            raise ValueError("The release must include exactly one complete kernel replay receipt")
    if not required.issubset(entries) or len(source_archives) != 1:
        raise ValueError("Asset manifest is missing required release files or has multiple source snapshots")
    if entries[PROOF] != proof_pin["bundle"] or entries[windows_pin["file"]] != file_pin(windows_pin):
        raise ValueError("Asset manifest differs from the tagged proof or Windows toolchain pin")
    if entries[PAPER]["sha256"] != PAPER_SHA256:
        raise ValueError("Asset manifest differs from the published paper source archive")
    return entries


def verify(entries, folder, requested):
    names = requested or list(entries)
    if len(set(names)) != len(names) or not set(names).issubset(entries):
        raise ValueError("Requested files must be distinct and pinned by the release")
    for name in names:
        path = folder / name
        if path.is_symlink() or not path.is_file() or describe(path) != entries[name]:
            raise ValueError(f"Release asset size or SHA-256 mismatch: {name}")
        if name == "dependencies.json":
            dependencies = json.loads(path.read_bytes())
            if (dependencies["archive"]["file"] != DEPENDENCIES
                    or file_pin(dependencies["archive"]) != entries[DEPENDENCIES]
                    or dependencies["lake_manifest_sha256"] != describe(ROOT / "lake-manifest.json")["sha256"]):
                raise ValueError("Offline dependency receipt differs from the release archive or Lake lock")
        print(f"PASS {name} ({entries[name]['bytes']} bytes)", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("asset_directory", type=Path)
    parser.add_argument("--manifest", type=Path, help="Defaults to asset-pins.json in the download directory")
    parser.add_argument("--commit", help="Defaults to the exact Git HEAD of this checkout")
    parser.add_argument("--asset", action="append", default=[], help="Verify only this pinned file (repeatable)")
    parser.add_argument("--draft", action="store_true", help="Check a local draft, with the draft commit supplied")
    args = parser.parse_args()
    if args.draft and not args.commit:
        parser.error("--draft requires the exact draft --commit")
    commit = args.commit or subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    if not re.fullmatch(r"[a-f0-9]{40}", commit):
        parser.error("Expected a complete lower-case Git commit SHA")
    folder = args.asset_directory.resolve(strict=True)
    manifest = args.manifest or folder / "asset-pins.json"
    verify(load_manifest(manifest, commit, args.draft), folder, args.asset)
    print(f"Verified the {'draft' if args.draft else 'release'} downloads for {commit}")


if __name__ == "__main__":
    main()
