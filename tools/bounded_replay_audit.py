"""Verify that each accepted replay uses the whole original proof with no open cuts."""

import json
import re


ORIGINAL_AXIOMS = {"Classical.choice", "propext", "Quot.sound"}


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def same_signature(original, replacement):
    (tag, old), = json.loads(original).items()
    require(tag in {"thm", "def", "opaque"}, "Non-definition assumption")
    require(old.get("safety", "safe") == "safe" and not old.get("isUnsafe"),
            "Unsafe assumption")
    require(json.loads(replacement) == {"axiom": {
        "name": old["name"], "type": old["type"],
        "levelParams": old["levelParams"], "isUnsafe": False,
    }}, "Assumption differs from its original signature")


def check_safety(record):
    if isinstance(record, dict):
        require(not record.get("isUnsafe") and record.get("safety", "safe") == "safe",
                "The original proof contains an unsafe or partial declaration")
        for value in record.values():
            check_safety(value)
    if isinstance(record, list):
        for value in record:
            check_safety(value)


def check_parts(source_path, folder, split):
    names = {0: ""}
    axioms = set()
    cut_line = split["cut_line"]
    with (
        source_path.open("rb") as source,
        (folder / "prefix.ndjson").open("rb") as earlier,
        (folder / "cut-proof.ndjson").open("rb") as isolated,
        (folder / "full-with-cut.ndjson").open("rb") as complete,
    ):
        for index, line in enumerate(source, 1):
            if line.startswith(b'{"in":'):
                data = json.loads(line)
                item = data.get("str") or data["num"]
                parent = names[item["pre"]]
                segment = str(item.get("str", item.get("i")))
                names[data["in"]] = f"{parent}.{segment}" if parent else segment
            if line.startswith(b'{"axiom":'):
                info = json.loads(line)["axiom"]
                check_safety(info)
                name = names[info["name"]]
                require(name in ORIGINAL_AXIOMS and name not in axioms,
                        f"Unexpected original axiom {name!r}")
                axioms.add(name)
            if line.startswith((b'{"def":', b'{"opaque":', b'{"inductive":')):
                check_safety(json.loads(line))
            actual = complete.readline()
            if index < cut_line:
                require(earlier.readline() == line, f"Original prefix differs at {index}")
                conditional = isolated.readline()
                if conditional != line:
                    same_signature(line, conditional)
            if index == cut_line:
                require(names[json.loads(line)["thm"]["name"]] == split["cut"],
                        "Incorrect provenance for the cut theorem")
                require(isolated.readline() == line, "Original proof of the cut differs")
                same_signature(line, actual)
            else:
                require(actual == line, f"Full replay differs outside the cut at {index}")
        require(index >= cut_line, "The original proof is missing")
        require(not (earlier.read(1) or isolated.read(1) or complete.read(1)),
                "Undeclared replay input content")
    require(axioms == ORIGINAL_AXIOMS, "Original axiom set differs")


def positive_log(checker, log):
    if checker == "lean4lean":
        return re.search(rb"(?m)^checked [1-9][0-9]* declarations\r?$", log) is not None
    return b"Lean default kernel accepts the solution" in log
