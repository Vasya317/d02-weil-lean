"""Reproduce the twelve local D02 kernel verdicts on the frozen exports."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path

from bounded_replay_audit import check_parts, matches_success_output, require
from bounded_replay_inputs import digest, prepare
from bounded_replay_worker import run_one


ROOT = Path(__file__).resolve().parents[1]
EVIDENCE = ROOT / "docs" / "verification"
PARTS = ("prefix", "cut-proof", "full-with-cut")


def reproduce(row, args, hidden):
    source = (args.exports / row["directory"] / row["solution"]["file"]).resolve(strict=True)
    require(source.stat().st_size == row["solution"]["bytes"], "Wrong source export size")
    output = args.output / row["directory"]
    output.mkdir()
    cut = row["local_replay"]
    inputs = {}
    for keep, hashes in cut["variants"].items():
        split = output / f"split-{keep}"
        prepare(source, row["solution"]["sha256"], cut["cut_theorem"], hidden, split, int(keep))
        made = json.loads((split / "split.json").read_bytes())
        require(made["cut_line"] == cut["cut_line"] and made["inputs_sha256"] == hashes,
                "The regenerated split differs from the recorded replay")
        check_parts(source, split, made)
        for name, fingerprint in hashes.items():
            inputs[fingerprint] = split / name
    print(f"PASS exact replay input hashes for {row['theorem']}", flush=True)
    if args.prepare_only:
        return
    cases = []
    for checker, proof in row["checkers"].items():
        if proof["origin"] != "local-windows":
            continue
        binary = (args.runtime / "bin" / f"{checker}.exe").resolve(strict=True)
        require(digest(binary) == proof["binary_sha256"], f"Wrong hashed executable for {checker}")
        for part in PARTS:
            path = inputs[proof["parts"][part]["input_sha256"]]
            require(path.name == f"{part}.ndjson", f"Wrong input part for {checker}")
            cases.append((binary, path, proof))
    require(len(cases) == 9, "Incomplete three-checker replay for a theorem")
    with ThreadPoolExecutor(max_workers=3) as pool:
        pending = [pool.submit(run_one, binary, path, output, 420) for binary, path, _ in cases]
        for (binary, path, proof), future in zip(cases, pending):
            part = proof["parts"][path.stem]
            log = output / f"{binary.stem}-{path.stem}.log"
            status = future.result()
            receipt = json.loads(log.with_suffix(".json").read_bytes())
            captured = log.read_bytes()
            require(
                status == receipt["exit_code"] == part["exit_code"] == 0
                and receipt["checker"] == binary.stem
                and receipt["checker_sha256"] == proof["binary_sha256"]
                and receipt["input_sha256"] == part["input_sha256"]
                and receipt["log_sha256"] == sha256(captured).hexdigest()
                and matches_success_output(captured, part["success_output"]),
                f"{binary.stem} replay differed from the receipt for {row['theorem']} {path.name}",
            )
    print(f"PASS all three checkers for {row['theorem']}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("runtime", type=Path, help="Extracted pinned Windows Lean distribution")
    parser.add_argument("exports", type=Path, help="Output of prepare_replay_batches.py")
    parser.add_argument("output", type=Path, help="Fresh output directory")
    parser.add_argument("--prepare-only", action="store_true", help="Check all input digests and stop")
    args = parser.parse_args()
    data = json.loads((EVIDENCE / "independent-replay.json").read_bytes())
    visibility = EVIDENCE / "d02-replay-visibility.txt"
    visibility_text = visibility.read_text(encoding="utf-8")
    require(sha256(visibility_text.encode("utf-8")).hexdigest() == data["visibility_list_sha256"],
            "Wrong visibility list digest")
    hidden = set(visibility_text.splitlines())
    rows = [row for row in data["matrix"] if "local_replay" in row]
    require(len(rows) == 4, "Expected four frozen local replay inputs")
    args.output.mkdir(parents=True)
    for row in rows:
        reproduce(row, args, hidden)
    print("PASS all recorded replay inputs" if args.prepare_only
          else "PASS all 12 local D02 checker replays")


if __name__ == "__main__":
    main()
