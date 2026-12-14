"""Verify the fixed proof bundle or replay it in the Linux Comparator sandbox."""

import argparse
import hashlib
import json
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile
from zipfile import ZipFile


ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT / "docs" / "verification" / "proof-exports.json"
EXPORTS = ("challenge.ndjson", "solution.ndjson")


def describe(path):
    with path.open("rb") as stream:
        digest = hashlib.file_digest(stream, "sha256").hexdigest()
    return {"bytes": path.stat().st_size, "sha256": digest}


def verify_inputs(bundle, pins):
    if pins["schema"] != "lean-companion-fixed-proof-exports-v1":
        raise ValueError("Unexpected fixed proof manifest schema")
    for path in ("lean-toolchain", "lake-manifest.json", "Challenge.lean", "Solution.lean",
                 "comparator.json", "tools/audited-definitions.json"):
        if describe(ROOT / path)["sha256"] != pins["inputs_sha256"][path]:
            raise ValueError(f"Companion source digest mismatch: {path}")
    if describe(bundle) != pins["bundle"]:
        raise ValueError("Proof bundle size or SHA-256 mismatch")


def verify_members(bundle, pins, output=None):
    with ZipFile(bundle) as archive:
        if sorted(archive.namelist()) != sorted((*EXPORTS, "exports.json")):
            raise ValueError("Unexpected or duplicate proof bundle members")
        manifest_entry = archive.getinfo("exports.json")
        if manifest_entry.file_size > 8192:
            raise ValueError("Embedded export manifest exceeds its expected size")
        manifest = json.loads(archive.read(manifest_entry))
        if manifest != pins["manifest"]:
            raise ValueError("Embedded export manifest differs from the checked release pins")
        for kind, name in zip(("challenge", "solution"), EXPORTS, strict=True):
            entry = archive.getinfo(name)
            spec = manifest["exports"][kind]
            mode = (entry.external_attr >> 16) & 0xFFFF
            if (entry.is_dir() or stat.S_IFMT(mode) not in (0, stat.S_IFREG)
                    or spec["file"] != name or entry.file_size != spec["bytes"]):
                raise ValueError(f"Proof export name, size or archive entry type differs: {name}")
            with archive.open(entry) as stream:
                if output is None:
                    digest = hashlib.file_digest(stream, "sha256").hexdigest()
                else:
                    target = output / name
                    with target.open("xb") as dest:
                        shutil.copyfileobj(stream, dest, length=1024 * 1024)
                    digest = describe(target)["sha256"]
            if digest != spec["sha256"]:
                raise ValueError(f"Proof export digest mismatch: {name}")
            print(f"PASS {name} ({spec['bytes']} bytes, SHA-256 {digest})", flush=True)


def replay(bundle, pins):
    if sys.platform != "linux" or not shutil.which("bwrap"):
        raise RuntimeError("Sandboxed replay requires Linux with bubblewrap available on PATH")
    expected = pins["manifest"]["toolchain"].rsplit(":v", 1)[1]
    actual = subprocess.check_output(["lean", "--short-version"], cwd=ROOT, text=True).strip()
    if actual != expected:
        raise ValueError(f"Expected Lean {expected}, found {actual}")
    with tempfile.TemporaryDirectory(prefix="lean-companion-exports-") as directory:
        output = Path(directory)
        verify_members(bundle, pins, output)
        challenge, solution = (output / name for name in EXPORTS)
        subprocess.run(["lake", "comparator", "--config", "comparator.json", "--paranoid",
                        "--challenge-from-export", challenge, "--solution-from-export", solution],
                       cwd=ROOT, check=True)
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip())
        library = prefix / "lib" / "lean" / "libLake_shared.so"
        subprocess.run(["lean", f"--load-dynlib={library}", "--run", "tools/CompareProofExports.lean",
                        "comparator.json", "tools/audited-definitions.json", challenge, solution],
                       cwd=ROOT, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path)
    parser.add_argument("--replay", action="store_true", help="Run the sandboxed Comparator after checking bytes")
    args = parser.parse_args()
    pins = json.loads(PIN.read_bytes())
    bundle = args.bundle.resolve(strict=True)
    verify_inputs(bundle, pins)
    if args.replay:
        replay(bundle, pins)
    else:
        verify_members(bundle, pins)


if __name__ == "__main__":
    main()
