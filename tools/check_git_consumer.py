"""Import the D02 library from an exact Git commit in a separate Lake project."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from urllib.parse import urlsplit
from urllib.request import url2pathname


ROOT = Path(__file__).resolve().parents[1]


def revisions(lock):
    return {entry["name"]: entry.get("rev") for entry in json.loads(lock.read_bytes())["packages"]}


def verify_checkouts(directory, materialized, revision, env):
    companion_pins = revisions(materialized / "lake-manifest.json")
    if companion_pins != revisions(ROOT / "lake-manifest.json"):
        raise ValueError("The materialized companion uses a different lock from this verification checkout")
    pins = dict(companion_pins, d02_weil=revision)
    if revisions(directory / "lake-manifest.json") != pins:
        raise ValueError("Consumer dependencies differ from the companion lock")
    for package, expected in pins.items():
        checkout = materialized.parent / package
        head = subprocess.check_output(["git", "-C", checkout, "rev-parse", "HEAD"], text=True, env=env).strip()
        if head != expected:
            raise ValueError(f"{package} checkout {head} differs from the requested {expected}")
    return pins


def write_offline_consumer_lock(directory, source, revision, materialized, env):
    lock = json.loads((materialized / "lake-manifest.json").read_bytes())
    packages = materialized.parent
    for dependency in lock["packages"]:
        path = packages / dependency["name"]
        head = subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True, env=env).strip()
        if head != dependency["rev"]:
            raise ValueError(f"Seeded checkout {dependency['name']} differs from the companion lock")
        dependency["inherited"] = True
    lock["packages"].insert(0, {"name": "d02_weil", "type": "git", "url": source,
                               "scope": "", "rev": revision, "inputRev": revision, "subDir": None,
                               "inherited": False, "manifestFile": "lake-manifest.json", "configFile": "lakefile.toml"})
    lock["name"] = "d02_consumer"
    (directory / "lake-manifest.json").write_text(json.dumps(lock, indent=2) + "\n", encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="New Lake project directory")
    parser.add_argument("--source", required=True, help="Public Git URL or verification fixture file URL")
    parser.add_argument("--revision", required=True)
    parser.add_argument("--seed-packages", type=Path, help="Copy pre-materialized dependency checkouts")
    args = parser.parse_args()
    if not re.fullmatch(r"[0-9a-f]{40}", args.revision):
        parser.error("--revision must be a complete lowercase Git SHA")
    local = args.source.startswith("file://")
    if local and not args.seed_packages:
        parser.error("The offline fixture requires materialized dependency seeds (--seed-packages)")
    directory = args.directory.resolve()
    directory.mkdir(parents=True, exist_ok=False)
    shutil.copyfile(ROOT / "lean-toolchain", directory / "lean-toolchain")
    shutil.copyfile(ROOT / "examples/AnyRank.lean", directory / "Consumer.lean")
    lakefile = f'''name = "d02_consumer"
defaultTargets = ["Consumer"]
[leanOptions]
warningAsError = true
[[require]]
name = "d02_weil"
git = {json.dumps(args.source)}
rev = "{args.revision}"
[[lean_lib]]
name = "Consumer"
'''
    (directory / "lakefile.toml").write_text(lakefile, encoding="utf-8", newline="\n")
    if args.seed_packages:
        packages = directory / ".lake" / "packages"
        for package in revisions(ROOT / "lake-manifest.json"):
            shutil.copytree(args.seed_packages / package, packages / package)

    env = dict(os.environ, MATHLIB_NO_CACHE_ON_UPDATE="1", GIT_TERMINAL_PROMPT="0")
    materialized = directory / ".lake" / "packages" / "d02_weil"
    if local:
        env["GIT_ALLOW_PROTOCOL"] = "file"
        url = urlsplit(args.source)
        if url.netloc or url.query or url.fragment:
            parser.error("The verification fixture must be a plain local file URL")
        source = Path(url2pathname(url.path)).resolve(strict=True)
        # Stage the exact local Git objects without an upload-pack process.
        metadata = source / ".git"
        if not metadata.is_dir() or metadata.is_symlink():
            parser.error("The local verification fixture must have its own .git directory")
        materialized.mkdir(parents=True, exist_ok=False)
        shutil.copytree(metadata, materialized / ".git")
        subprocess.run(["git", "-C", materialized, "checkout", "--quiet", "--force", "--detach", args.revision],
                       env=env, check=True)
        write_offline_consumer_lock(directory, args.source, args.revision, materialized, env)
    else:
        subprocess.run(["lake", "--keep-toolchain", "update"], cwd=directory, env=env, check=True)
    pins = verify_checkouts(directory, materialized, args.revision, env)
    lock = directory / "lake-manifest.json"
    lock_digest = hashlib.sha256(lock.read_bytes()).hexdigest()
    build = ["lake", "--fail-fast", "build", "Consumer"]
    if local:
        build.insert(1, "--no-cache")
    subprocess.run(build, cwd=directory, env=env, check=True)
    if hashlib.sha256(lock.read_bytes()).hexdigest() != lock_digest:
        raise ValueError("The consumer lock changed during the build")
    verify_checkouts(directory, materialized, args.revision, env)
    if not (directory / ".lake/build/lib/lean/Consumer.olean").is_file():
        raise RuntimeError("The build did not produce the compiled downstream example")
    receipt = {
        "schema": "lean-companion-git-consumer-v1",
        "mode": "offline_fixture" if local else "git",
        "companion_commit": args.revision,
        "toolchain": (directory / "lean-toolchain").read_text(encoding="utf-8").strip(),
        "consumer_source_sha256": hashlib.sha256((directory / "Consumer.lean").read_bytes()).hexdigest(),
        "consumer_lock_sha256": lock_digest,
        "checkouts": pins,
        "result": "pass",
    }
    with (directory / "consumer-receipt.json").open("x", encoding="utf-8", newline="\n") as stream:
        json.dump(receipt, stream, sort_keys=True, indent=2)
        stream.write("\n")
    print(f"Git consumer PASS: applied D02Weil theorems from {args.revision}")


if __name__ == "__main__":
    main()
