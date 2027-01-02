"""Check or recover earlier mathematical TeX files from saved source edits.

Use Python 3.10+ without external packages. All outputs are optional and go
to a new directory. The archived manuscripts are never modified.
"""
import argparse
import hashlib
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
HEADER = re.compile(r"@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def undo(current, patch):
    """Reverse in descending line order, checking full context and ranges."""
    groups = []
    for line in patch:
        h = HEADER.fullmatch(line)
        if h:
            a, b, c, d = h.groups()
            groups.append((int(a), int(b or 1), int(c), int(d or 1), [], []))
            continue
        require(groups and line and line[0] in " +-", "Unexpected edit line")
        if line[0] != "+":
            groups[-1][4].append(line[1:])
        if line[0] != "-":
            groups[-1][5].append(line[1:])
    require(groups, "Empty edit")
    data = current.decode("utf-8").split("\n")
    upper = len(data)
    delta = 0
    for a, b, c, d, old, new in groups:
        require(b == len(old) and d == len(new), "Bad hunk counts")
        require(c - int(d > 0) == a - int(b > 0) + delta, "Bad hunk positions")
        delta += d - b
    for a, b, c, d, old, new in reversed(groups):
        offset = c - int(d > 0)
        require(0 <= offset and offset + d <= upper, "Overlapping or invalid hunks")
        require(data[offset:offset+d] == new, f"Context mismatch at line {c}")
        data[offset:offset+d] = old
        upper = offset
    return "\n".join(data).encode("utf-8")


def recover(where, files):
    versions = {}
    for name, changes in files.items():
        require(Path(name).name == name and name.endswith(".tex"), "Invalid name")
        current = (where.parent / "orderable-images" / name).read_bytes()
        for depth, patch in enumerate(changes, 1):
            before = digest(current)
            current = undo(current, patch)
            key = f"{Path(name).stem}/back-{depth:02}.tex"
            versions[key] = ({
                "base": name,
                "steps_back": depth,
                "input_sha256": before,
                "reconstructed_sha256": digest(current),
                "bytes": len(current),
                "end_document": current.rstrip().endswith(b"\\end{document}"),
            }, current)
    return versions


def check(directory=HERE):
    ledger = json.loads((directory / "revisions.json").read_text(encoding="utf-8"))
    changes = (directory / "tex-edits.json").read_bytes()
    require(digest(changes) == ledger["edits_sha256"], "Change file digest mismatch")
    versions = recover(directory, json.loads(changes))
    require({k: v[0] for k, v in versions.items()} == ledger["versions"], "Revision digest mismatch")
    sample = versions["generalized-autonomous-substitution/back-05.tex"][1]
    require(sample == (directory / "substitution-16pp.tex").read_bytes(), "Substitution file differs")
    note = (directory.parent / "orderable-images/development/gas-notes-1.md").read_text(encoding="utf-8")
    require(digest(sample).upper() in note, "Contemporaneous digest missing")
    try:
        undo(b"changed\n", ["@@ -1 +1 @@", "-first", "+second"])
    except ValueError:
        pass
    else:
        raise ValueError("Wrong context accepted")
    return versions


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", nargs="?", type=Path, help="Optional new directory")
    args = parser.parse_args()
    versions = check()
    if args.output:
        args.output.mkdir(parents=True, exist_ok=False)
        for name, (_, data) in versions.items():
            dest = args.output / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            with dest.open("xb") as f:
                f.write(data)
    print(f"Verified {len(versions)} earlier TeX states, including the recorded substitution digest.")


if __name__ == "__main__":
    main()
