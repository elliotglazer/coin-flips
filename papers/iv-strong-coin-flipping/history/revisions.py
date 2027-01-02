"""Replay the source inventory and identify review inputs at this tag.

This is an identity check on documents. It does not validate the mathematics.
Run with Python 3.10+ inside a complete checkout. No files are written.
"""
import csv
import hashlib
import re
from pathlib import Path, PurePosixPath
from collections import defaultdict

paper = Path(__file__).resolve().parents[1]
repo = paper.parents[1]


def rows(name):
    with (paper / name).open(encoding="utf-8", newline="") as f:
        return list(csv.reader(f, delimiter="\t"))[1:]


def checked(root, path, wanted):
    name = PurePosixPath(path)
    f = (root / name).resolve()
    if (name.is_absolute() or ".." in name.parts or str(name) != path
            or "\\" in path or ":" in path or root not in f.parents):
        raise ValueError(f"unsafe input {path}")
    if hashlib.sha256(f.read_bytes()).hexdigest() != wanted:
        raise ValueError(f"changed input {path}")
    return f


def main():
    groups = defaultdict(dict)
    for name in ("history/V1-SOURCES.tsv", "history/V2-SOURCES.tsv", "history/V21-SOURCES.tsv"):
        for edition, original, path, want in rows(name):
            if original in groups[edition]:
                raise ValueError(f"duplicate input {edition}/{original}")
            groups[edition][original] = checked(paper, path, want)
    for edition, files in groups.items():
        todo = ["main.tex"]
        seen = set()
        while todo:
            t = todo.pop()
            if t in seen:
                continue
            seen.add(t)
            for stem in re.findall(r"\\input\{([a-z0-9-]+)\}", files[t].read_text(encoding="utf-8")):
                todo.append(stem + ".tex")
        if not seen.issubset(files):
            raise ValueError(edition)
        print(edition, len(files), "files,", len(seen), "in the input graph")
    last = groups["assembly-I"]
    if last != {p.name: p for p in paper.glob("*.tex")}:
        raise ValueError("last assembly differs from active TeX")
    sources = rows("review/INPUTS.tsv")
    reported = {(p.name, h.lower()) for p in (paper / "review").glob("v*/*.md")
                for h in re.findall(r"(?<![0-9a-fA-F])[0-9a-fA-F]{64}(?![0-9a-fA-F])",
                                    p.read_text(encoding="utf-8"))}
    if {(note, digest) for note, digest, path in sources} != reported:
        raise ValueError("unmapped or extraneous review identifier")
    for note, digest, path in sources:
        checked(repo, path, digest)
    print(len(sources), "review inputs matched.")


if __name__ == "__main__":
    main()
