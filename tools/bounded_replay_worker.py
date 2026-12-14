"""Run hash-bound replay parts inside the caller's shared Windows resource job."""

from hashlib import file_digest
import json
from pathlib import Path
import subprocess
from time import monotonic


FLAGS = {
    "leanchecker": "--from-export",
    "leanchecker-paranoid": "--from-export",
    "lean4lean": "--import",
}


def digest(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def run_one(binary, source, result_dir, limit):
    name = binary.stem
    log = result_dir / f"{name}-{source.stem}.log"
    print(f"START {name} {source.name}", flush=True)
    elapsed = monotonic()
    with log.open("xb") as output:
        try:
            result = subprocess.run(
                [str(binary), FLAGS[name], str(source)],
                stdin=subprocess.DEVNULL,
                stdout=output,
                stderr=subprocess.STDOUT,
                timeout=limit,
                check=False,
            )
            status = result.returncode
        except subprocess.TimeoutExpired:
            status = "TIMEOUT"
    detail = {
        "checker": name,
        "checker_sha256": digest(binary),
        "input_sha256": digest(source),
        "log_sha256": digest(log),
        "elapsed_seconds": round(monotonic() - elapsed, 2),
        "exit_code": status,
    }
    (log.with_suffix(".json")).write_text(json.dumps(detail, indent=2) + "\n",
                                          encoding="utf-8")
    print(f"END {name} {source.name} {status} {detail['elapsed_seconds']}s", flush=True)
    return status
