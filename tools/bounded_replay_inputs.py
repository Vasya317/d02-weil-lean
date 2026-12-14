"""Split an exact D02 export at one theorem while retaining its original term."""

from hashlib import file_digest, sha256
import json


ORIGINAL_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def digest(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def declaration_as_assumption(info):
    return (json.dumps({"axiom": {
        "name": info["name"],
        "levelParams": info["levelParams"],
        "type": info["type"],
        "isUnsafe": False,
    }}, separators=(",", ":")) + "\n").encode()


def prepare(source, expected_digest, cut, hidden, output, keep_before):
    output.mkdir()
    before_path, proof_path, after_path = [
        output / name for name in (
            "prefix.ndjson", "cut-proof.ndjson", "full-with-cut.ndjson"
        )
    ]
    name_index = {0: ""}
    original_digest = sha256()
    cut_line = None
    premise_counts = {"prior_theorems": 0, "hidden_definitions": 0}
    original_axioms = set()
    with (
        source.open("rb") as incoming,
        before_path.open("xb") as before,
        proof_path.open("xb") as proof,
        after_path.open("xb") as after,
    ):
        for line_number, line in enumerate(incoming, 1):
            original_digest.update(line)
            if line.startswith(b'{"in":'):
                data = json.loads(line)
                part = data.get("str") or data["num"]
                component = str(part.get("str", part.get("i")))
                parent = name_index[part["pre"]]
                name_index[data["in"]] = f"{parent}.{component}" if parent else component
            assumption = line
            if line.startswith((b'{"thm":', b'{"def":', b'{"opaque":', b'{"axiom":')):
                (kind, info), = json.loads(line).items()
                name = name_index[info["name"]]
                if kind == "axiom":
                    if name not in ORIGINAL_AXIOMS or name in original_axioms:
                        raise ValueError(f"Unexpected original axiom {name!r}")
                    original_axioms.add(name)
                if name == cut:
                    if kind != "thm" or cut_line is not None:
                        raise ValueError(f"Invalid cut theorem {cut!r}")
                    cut_line = line_number
                    proof.write(line)
                    after.write(declaration_as_assumption(info))
                    continue
                if cut_line is None and line_number >= keep_before:
                    if kind == "thm":
                        premise_counts["prior_theorems"] += 1
                        assumption = declaration_as_assumption(info)
                    if kind in {"def", "opaque"} and name in hidden:
                        premise_counts["hidden_definitions"] += 1
                        assumption = declaration_as_assumption(info)
            if cut_line is None:
                before.write(line)
                proof.write(assumption)
            after.write(line)
    if original_digest.hexdigest() != expected_digest:
        raise ValueError("Source bytes differ from the frozen export")
    if cut_line is None or original_axioms != ORIGINAL_AXIOMS:
        raise ValueError("Did not find the cut and the exact original axiom set")
    result = {
        "source_sha256": expected_digest,
        "cut": cut,
        "cut_line": cut_line,
        "kept_original_lines_before": keep_before,
        "original_axioms": sorted(original_axioms),
        "cut_premise_counts": premise_counts,
        "inputs_sha256": {
            path.name: digest(path) for path in (before_path, proof_path, after_path)
        },
    }
    (output / "split.json").write_text(json.dumps(result, indent=2) + "\n",
                                      encoding="utf-8")
    print(json.dumps(result), flush=True)
