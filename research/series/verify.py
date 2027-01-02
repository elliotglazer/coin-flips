"""Verify the files and historical source maps for the public series.

Python 3.10 or newer. Run from a complete release checkout.
No network access or TeX installation is needed. This tests documentary
identity and coverage and does not check the mathematical arguments.
"""
import csv
import hashlib
import re
import subprocess
import sys
from pathlib import Path, PurePosixPath

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PAPERS = (
    ROOT / "papers/ii-full-domain",
    ROOT / "papers/iii-autonomous-completeness",
    ROOT / "papers/iv-strong-coin-flipping",
)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def checked(root, name):
    relative = PurePosixPath(name)
    path = (root / relative).resolve()
    if (not name or relative.is_absolute() or ".." in relative.parts
            or "\\" in name or ":" in name or relative.as_posix() != name
            or root not in path.parents or not path.is_file()):
        raise ValueError(f"Invalid path {name!r}")
    return path


def verify(root, manifest):
    entries = set()
    for line in manifest.read_text(encoding="utf-8").splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        if not match:
            raise ValueError(f"Invalid record in {manifest.name}")
        h, name = match.groups()
        path = checked(root, name)
        if name in entries or sha(path) != h:
            raise ValueError(f"Repeated or changed file {name}")
        entries.add(name)
    if not entries:
        raise ValueError(f"No entries in {manifest.name}")
    print(f"{manifest.relative_to(ROOT)} matches {len(entries)} files.", flush=True)
    return entries


def tsv(path):
    with path.open("r", newline="", encoding="utf-8") as inp:
        table = csv.reader(inp, delimiter="\t")
        next(table)
        yield from table


def run():
    all_names = verify(ROOT, ROOT / "SHA256SUMS")
    selected = verify(ROOT, HERE / "SHA256SUMS")
    if not selected <= all_names:
        raise ValueError("Incomplete repository manifest")
    seen = set()
    for name, kind, original, published, treatment in tsv(HERE / "ORIGINS.tsv"):
        if (not re.fullmatch(r"[0-9a-f]{64}", original) or name in seen
                or name not in all_names or not kind or not treatment
                or (original == published) != (treatment == "byte copy")
                or published != sha(checked(ROOT, name))):
            raise ValueError(f"Bad provenance record for {name}")
        seen.add(name)
    print(f"{len(seen)} entries in the source inventory.", flush=True)
    for paper in PAPERS:
        subprocess.run([sys.executable, "-B", "verify.py"], cwd=paper, check=True)
        subprocess.run([sys.executable, "-B", "history/revisions.py"], cwd=paper, check=True)
    for manifest in sorted(PAPERS[2].rglob("HISTORY-SOURCES.sha256")):
        verify(ROOT, manifest)
    paper = PAPERS[0]
    editions = set()
    for draft, filename, name, digest in tsv(paper / "history/VERSIONS.tsv"):
        if (draft, filename) in editions or sha(checked(paper, name)) != digest:
            raise ValueError(f"Bad historical file {draft}/{filename}")
        editions.add((draft, filename))
    if {d for d, _ in editions} != {f"D{i}" for i in range(3, 14)}:
        raise ValueError("Incomplete Paper II draft list")
    print(f"Paper II historical map matches {len(editions)} entries, D3 through D13.")


if __name__ == "__main__":
    run()
