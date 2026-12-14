"""Export the statements and proof terms used by Lean 4's Comparator."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess


ROOT = Path(__file__).resolve().parents[1]
CONFIG = ROOT / "comparator.json"
DEFINITIONS = ROOT / "tools" / "audited-definitions.json"
# Lake.Check.builtinTargets and primitiveTargets in the pinned Lean v4.37.0-rc1.
PRIMITIVES = (
    "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.div", "Nat.mod",
    "Nat.beq", "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight",
    "String.ofList", "Char.ofNat", "List", "eagerReduce", "Nat", "String", "String.mk",
    "Char", "optParam", "autoParam", "semiOutParam", "outParam",
)


def sha256(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def export_targets(config, definitions):
    allowed = config["permitted_axioms"]
    quotient = ("Quot", "Quot.mk", "Quot.lift", "Quot.ind") if "Quot.sound" in allowed else ()
    return (*quotient, *config["theorem_names"], *allowed, *PRIMITIVES, *definitions)


def write_export(executable, module, targets, path, *, env=None):
    with path.open("xb") as stream:
        subprocess.run([executable, module, "--", *targets], cwd=ROOT, env=env, stdout=stream, check=True)
    if not path.stat().st_size:
        raise RuntimeError(f"Empty export: {path}")
    return {"file": path.name, "bytes": path.stat().st_size, "sha256": sha256(path)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="New output directory")
    parser.add_argument("--leanexport", default="leanexport")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=False)
    config = json.loads(CONFIG.read_bytes())
    definitions = json.loads(DEFINITIONS.read_bytes())
    targets = export_targets(config, definitions)
    exports = {kind: write_export(args.leanexport, config[f"{kind}_module"], targets,
                                  args.output / f"{kind}.ndjson")
               for kind in ("challenge", "solution")}
    receipt = {
        "schema": "lean-companion-proof-exports-v1",
        "toolchain": (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip(),
        "lock_sha256": sha256(ROOT / "lake-manifest.json"),
        "comparator_sha256": sha256(CONFIG),
        "audited_definitions_sha256": sha256(DEFINITIONS),
        "exports": exports,
    }
    data = json.dumps(receipt, indent=2, sort_keys=True) + "\n"
    (args.output / "exports.json").write_text(data, encoding="utf-8", newline="\n")
    print(data, end="")


if __name__ == "__main__":
    main()
