"""Check that statement comparison rejects the configured mathematical mutation."""

import argparse
import json
import os
from pathlib import Path
import subprocess

from export_proofs import CONFIG, DEFINITIONS, ROOT, export_targets, sha256, write_export


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("solution", type=Path, help="Trusted solution.ndjson")
    parser.add_argument("output", type=Path, help="New directory for the mutated challenge")
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--leanexport", default="leanexport")
    args = parser.parse_args()
    solution = args.solution.resolve(strict=True)
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)

    config = json.loads(CONFIG.read_bytes())
    definitions = json.loads(DEFINITIONS.read_bytes())
    control = json.loads((ROOT / "tools/negative-control.json").read_bytes())
    source = (ROOT / "Challenge.lean").read_text(encoding="utf-8")
    old, new, theorem = (control[k] for k in ("original", "mutated", "theorem"))
    if source.count(old) != 1:
        raise ValueError("The negative control must match exactly one part of the challenge")
    if theorem not in config["theorem_names"] or old == new:
        raise ValueError("The mutation must change a configured theorem")
    mutated_source = output / "Challenge.lean"
    mutated_source.write_text(source.replace(old, new), encoding="utf-8", newline="\n")

    env = dict(os.environ)
    paths = [str(output)]
    if env.get("LEAN_PATH"):
        paths.append(env["LEAN_PATH"])
    env["LEAN_PATH"] = os.pathsep.join(paths)
    subprocess.run([args.lean, f"--root={output}", "--trust=0", "-j", "1",
                    "-o", output / "Challenge.olean", mutated_source], cwd=ROOT, env=env, check=True)
    mutated_export = output / "challenge.ndjson"
    record = write_export(args.leanexport, config["challenge_module"], export_targets(config, definitions),
                          mutated_export, env=env)

    prefix = Path(subprocess.check_output([args.lean, "--print-prefix"], cwd=ROOT, text=True).strip())
    if os.name == "nt":
        lib = prefix / "bin" / "libLake_shared.dll"
    else:
        lib = prefix / "lib" / "lean" / "libLake_shared.so"
    command = [args.lean, "-j", "1", f"--load-dynlib={lib}", "--run", ROOT / "tools/CompareProofExports.lean",
               CONFIG, DEFINITIONS, mutated_export, solution]
    result = subprocess.run(command, cwd=ROOT, env=env, capture_output=True, text=True, encoding="utf-8")
    message = f"Challenge and solution theorem statement do not match: '{theorem}'"
    log = result.stdout + result.stderr
    (output / "comparison.log").write_text(log, encoding="utf-8")
    if result.returncode != 1 or message not in log:
        raise RuntimeError(f"Mutation did not reach the expected theorem mismatch:\n{log}")
    receipt = {"status": "EXPECTED_STATEMENT_MISMATCH", "theorem": theorem,
               "challenge": record, "solution_sha256": sha256(solution), "diagnostic": message}
    data = json.dumps(receipt, indent=2, sort_keys=True) + "\n"
    (output / "negative-control.json").write_text(data, encoding="utf-8", newline="\n")
    print(data, end="")


if __name__ == "__main__":
    main()
