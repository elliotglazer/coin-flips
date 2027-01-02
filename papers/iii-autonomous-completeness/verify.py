"""Check tagged files and optionally recompile the paper.

Requires Python 3.10+. This is not a mathematical proof checker.
"""
from pathlib import Path, PurePosixPath
import argparse
import hashlib
import os
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inventory():
    entries = {}
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        if not match:
            raise ValueError(f"Malformed entry {line!r}")
        expected, name = match.groups()
        rel = PurePosixPath(name)
        if (rel.is_absolute() or ".." in rel.parts or "\\" in name
                or ":" in name or str(rel) != name or name in entries):
            raise ValueError(f"Invalid or repeated path {name!r}")
        item = ROOT / rel
        if ROOT not in item.resolve().parents or not item.is_file():
            raise ValueError(f"Missing or unexpected file {name!r}")
        if digest(item) != expected:
            raise ValueError(f"Digest mismatch for {name}")
        entries[name] = expected
    for name in ("main.tex", "main.pdf", "PROJECT.md", "INVENTORY.md",
                 "FINDINGS.md", "RESEARCH.md", "RELEASE.md", "verify.py"):
        if name not in entries:
            raise ValueError(f"Missing release item {name}")
    print(f"Matched {len(entries)} files against SHA256SUMS.")
    return entries


def build(where, entries):
    version = subprocess.check_output(
        ["pdflatex", "--version"], encoding="utf-8", errors="replace"
    ).splitlines()[0]
    print(version)
    flags = ["-disable-installer"] if "miktex" in version.lower() else []
    for name in entries:
        if name.endswith(".tex") and "/" not in name:
            shutil.copyfile(ROOT / name, where / name)
    job = (r"\ifdefined\pdfinfoomitdate\pdfinfoomitdate=1\fi"
           r"\ifdefined\pdftrailerid\pdftrailerid{}\fi\input{main.tex}")
    command = ["pdflatex", *flags, "-no-shell-escape", "-halt-on-error",
               "-file-line-error", "-interaction=nonstopmode", "-jobname=main", job]
    env = dict(os.environ, TZ="UTC", SOURCE_DATE_EPOCH="1798761600",
               FORCE_SOURCE_DATE="1", TEXMFOUTPUT=str(where))
    previous = None
    for count in range(1, 7):
        result = subprocess.run(command, env=env, cwd=where,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode:
            raise RuntimeError(result.stdout.decode(errors="replace")[-1600:])
        state = [(p.name, digest(p)) for p in sorted(where.glob("main.*"))
                 if p.suffix in {".aux", ".toc", ".out"}]
        if previous == state and count >= 3:
            break
        previous = state
    else:
        raise RuntimeError("Unstable auxiliary files after six passes.")
    log = (where / "main.log").read_text(encoding="utf-8", errors="replace")
    for issue in ("undefined references", "multiply defined", "has been referenced but",
                  "Rerun to get", "There were undefined citations", "duplicate ignored"):
        if issue in log:
            raise RuntimeError(f"Unresolved TeX issue {issue!r}")
    print(f"Stable cross-references after {count} passes.")
    return where / "main.pdf"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", action="store_true", help="compile TeX in a temporary folder")
    parser.add_argument("--exact", action="store_true", help="also require byte-identical PDF")
    options = parser.parse_args()
    entries = inventory()
    if options.build or options.exact:
        with tempfile.TemporaryDirectory(prefix="series-") as scratch:
            rebuilt = digest(build(Path(scratch), entries))
        print("Rebuilt PDF SHA-256", rebuilt)
        if rebuilt == entries["main.pdf"]:
            print("The rebuilt PDF matches the release exactly.")
        elif options.exact:
            raise SystemExit("Different PDF bytes. Check the engine, packages and fonts.")
        else:
            print("The PDF bytes differ. Compare toolchains and rendered output.")
