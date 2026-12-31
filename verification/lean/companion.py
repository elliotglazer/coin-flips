#!/usr/bin/env python3
"""Optional, isolated check of the 27 companion modules from the research handoff."""
from __future__ import annotations

import argparse
import csv
import graphlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import reproduce as check

HISTORY = check.ROOT / "research" / "lean"
LIB = check.PKG / ".lake" / "build" / "lib" / "lean"
ORIGINS = "64df7245194531fffa2b8576280d73f12066b21fe7bd320d7e5b26891b025f01"


def sources(lib, original):
    table = HISTORY / "ORIGINS.tsv"
    check.require(check.digest(table.read_bytes()) == ORIGINS, "research module inventory")
    files, edges, imports = {}, {}, set()
    with table.open(encoding="utf-8", newline="") as inp:
        for row in csv.DictReader(inp, delimiter="\t"):
            if row["role"] != "companion":
                continue
            src = check.ROOT / row["path"]
            rel = src.resolve().relative_to(HISTORY)
            check.require(rel.parts[:2] == ("Prognostics", "Borel") and src.suffix == ".lean"
                          and check.digest(src.read_bytes()) == row["sha256"], "original " + str(rel))
            mod = ".".join(rel.with_suffix("").parts)
            check.require(mod not in files and mod not in lib, "module collision " + mod)
            files[mod] = src
            names = set(re.findall(r"^import (\S+)", check.read(src), re.M))
            math = {s for s in names if s.startswith("Mathlib.")}
            imports.update(math)
            edges[mod] = names - math - lib
    order = list(graphlib.TopologicalSorter(edges).static_order())
    check.require(len(order) == len(files) == 27 and set(order) == set(files), "companion imports")
    supplement = sorted(imports - set(original))
    check.require(len(supplement) == 7, "new direct Mathlib imports")
    return files, order, supplement


def overlay(folder, lib):
    # Keep both the source and the compiled distribution untouched. Lean looks
    # up an entire top-level namespace under a single search path entry.
    for m in sorted(lib):
        dest = folder / (m.replace(".", "/") + ".olean")
        obj = LIB / dest.relative_to(folder)
        check.require(obj.is_file(), "build the original library first")
        dest.parent.mkdir(parents=True, exist_ok=True)
        for part in [obj, *obj.parent.glob(obj.name + ".*")]:
            if part.suffix not in {".olean", ".private", ".server"}:
                continue
            p = dest.with_name(part.name)
            try:
                os.link(part, p)
            except OSError:
                shutil.copyfile(part, p)


def compile_all(lib, files, order):
    with tempfile.TemporaryDirectory(prefix="borel-companion-") as scratch:
        tmp = Path(scratch)
        overlay(tmp, lib)
        env = dict(os.environ)
        env["LEAN_PATH"] = str(tmp) + os.pathsep + env["LEAN_PATH"]
        for i, name in enumerate(order, 1):
            out = tmp / (name.replace(".", "/") + ".olean")
            check.require(not out.exists(), "unexpected pre-existing target")
            cmd = ["lean", "-R", str(HISTORY), "-o", str(out), str(files[name])]
            response = check.run(cmd, env=env, quiet=True)
            if response.strip():
                print(response.rstrip())
            check.require(out.is_file() and out.stat().st_size > 0, "missing build output")
            print(f"Built {i:02d} {name}", flush=True)
        # Apply the same aggregate axiom test to the extended namespace.
        diagnostic = check.read(check.HERE / "LibraryCheck.lean")
        extra = "".join("import " + name + "\n" for name in order)
        diagnostic = extra + diagnostic.replace("modules == 95", "modules == 122")
        out = check.run(["lean", "--stdin"], input_text=diagnostic, env=env, quiet=True)
        rows = re.findall(r"^MODULE (\S+) (\d+) (\d+)$", out, re.M)
        check.require({name for name, _, _ in rows} == set(files) | lib and len(rows) == 122,
                      "companion audit coverage")
        check.require("\nPASS 122 " in out and len(out.strip().splitlines()) == 123,
                      "companion audit summary")
        print("Companion module audit SHA-256", check.digest(out.encode()))
        for name, count, thms in rows:
            if name in files:
                print(f"MODULE {name} {count} {thms}")
        print(out.strip().splitlines()[-1])


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--cache", action="store_true", help="get the extra dependency closure")
    ap.add_argument("--build", action="store_true", help="compile the extra modules in isolation")
    ap.add_argument("--inside-lake", action="store_true", help=argparse.SUPPRESS)
    args = ap.parse_args()
    metadata, lib, original = check.static()
    files, order, extra = sources(lib, original)
    print("27 modules in the companion, extra direct imports", *extra, sep="\n", flush=True)
    if args.cache:
        subprocess.run(["lake", "exe", "cache", "get", *extra], cwd=check.PKG, check=True)
    if args.build:
        if args.inside_lake:
            check.pins(metadata)
            compile_all(lib, files, order)
        else:
            subprocess.run(["lake", "env", sys.executable, "-B", str(Path(__file__).resolve()),
                            "--inside-lake", "--build"], cwd=check.PKG, check=True)


if __name__ == "__main__":
    main()
