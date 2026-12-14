"""Prepare smaller Comparator inputs and match them against the fixed exports."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from export_proofs import export_targets, sha256, write_export
from replay_bundle import PIN, verify_inputs, verify_members


ROOT = Path(__file__).resolve().parents[1]


def write_json(path, data):
    with path.open("x", encoding="utf-8", newline="\n") as stream:
        json.dump(data, stream, sort_keys=True, indent=2)
        stream.write("\n")


def prepare(bundle, output, requested):
    pins = json.loads(PIN.read_bytes())
    verify_inputs(bundle, pins)
    comparator = ROOT / "comparator.json"
    config = json.loads(comparator.read_bytes())
    targets = config["theorem_names"]
    if len(set(requested)) != len(requested) or not set(requested).issubset(targets):
        raise ValueError("Choose distinct exact theorem names from comparator.json")
    selected = [target for target in targets if not requested or target in requested]
    output.mkdir(exist_ok=False, parents=True)
    parts = []
    for target in selected:
        folder = output / f"theorem-{targets.index(target) + 1:02}"
        folder.mkdir()
        group_config = dict(config, theorem_names=[target])
        config_path = folder / "comparator.json"
        write_json(config_path, group_config)
        names = export_targets(group_config, ())
        entries = {
            side: write_export("leanexport", config[f"{side}_module"], names, folder / f"{side}.ndjson")
            for side in ("challenge", "solution")
        }
        parts.append({"theorem": target, "directory": folder.name, "config_sha256": sha256(config_path),
                      "exports": entries})

    with tempfile.TemporaryDirectory(prefix="fixed-exports-", dir=output) as temp:
        full = Path(temp)
        verify_members(bundle, pins, full)
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip())
        library = (prefix / "bin" / "libLake_shared.dll" if os.name == "nt" else
                   prefix / "lib" / "lean" / "libLake_shared.so")
        for side in ("challenge", "solution"):
            side_name = f"{side}.ndjson"
            arguments = []
            for part in parts:
                arguments.extend((part["theorem"], str(output / part["directory"] / side_name)))
            subprocess.run(
                ["lean", "-j", "1", f"--load-dynlib={library}", "--run", "tools/CompareExportSubset.lean",
                 full / side_name, *arguments],
                cwd=ROOT, check=True,
            )
    manifest = {
        "schema": "lean-companion-replay-batches-v1",
        "toolchain": pins["manifest"]["toolchain"],
        "fixed_bundle_sha256": pins["bundle"]["sha256"],
        "comparator_sha256": pins["inputs_sha256"]["comparator.json"],
        "coverage": "complete" if selected == targets else "selected",
        "batches": parts,
    }
    write_json(output / "batches.json", manifest)
    return manifest


def replay(output, manifest, mode):
    results = []
    if mode == "nanoda":
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip())
        nanoda = prefix / "bin" / ("nanoda_bin.exe" if os.name == "nt" else "nanoda_bin")
    for batch in manifest["batches"]:
        folder = output / batch["directory"]
        challenge = folder / "challenge.ndjson"
        solution = folder / "solution.ndjson"
        if mode == "lean":
            command = ["leanchecker", "--from-export", solution]
        elif mode == "nanoda":
            config = json.loads((folder / "comparator.json").read_bytes())
            settings = folder / "nanoda.json"
            write_json(settings, {"use_stdin": False, "export_file_path": str(solution),
                                  "permitted_axioms": config["permitted_axioms"],
                                  "unpermitted_axiom_hard_error": True, "num_threads": 1,
                                  "nat_extension": True, "string_extension": True})
            command = [nanoda, settings]
        else:
            command = ["lake", "comparator", "--config", folder / "comparator.json", "--paranoid",
                       "--challenge-from-export", challenge, "--solution-from-export", solution]
        log = folder / "replay.log"
        with log.open("xb") as stream:
            result = subprocess.run(command, cwd=ROOT, stdout=stream, stderr=subprocess.STDOUT)
        results.append({"theorem": batch["theorem"], "exit_code": result.returncode,
                        "log_sha256": sha256(log)})
        print(f"{batch['theorem']}: {mode} exited {result.returncode}", flush=True)
    write_json(output / "replay.json", {
        "schema": "lean-companion-replay-batch-results-v1",
        "batch_manifest_sha256": sha256(output / "batches.json"),
        "mode": mode,
        "results": results,
    })
    if any(entry["exit_code"] for entry in results):
        raise RuntimeError(f"One or more proof batches failed; see {output / 'replay.json'}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixed_bundle", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--target", action="append", default=[], help="Prepare one exact Comparator theorem name")
    parser.add_argument("--replay", choices=("lean", "nanoda", "sandbox"),
                        help="Replay the verified batches one at a time")
    args = parser.parse_args()
    if args.replay == "sandbox" and (sys.platform != "linux" or not shutil.which("bwrap")):
        parser.error("Sandboxed replay requires Linux with bubblewrap available on PATH")
    output = args.output.resolve()
    manifest = prepare(args.fixed_bundle.resolve(strict=True), output, args.target)
    if args.replay:
        replay(output, manifest, args.replay)


if __name__ == "__main__":
    main()
