#!/usr/bin/env python3
"""Read-only checks for the private release. The optional rebuild uses a temporary directory."""
from __future__ import annotations

import argparse
import csv
from fractions import Fraction as Q
import hashlib
import itertools
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import tempfile
import urllib.parse
import unicodedata

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
BUILD = "a9b42622f21b6ccb00446179cdd136a8cc57532e2dcbd6a0588e1c8230ca861c"


def require(ok, why):
    if not ok:
        raise ValueError(why)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git_id(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()


def exact(path, digest):
    require(path.is_file() and not path.is_symlink(), f"missing or linked {path.name}")
    data = path.read_bytes()
    require(sha(data) == digest, f"SHA-256 mismatch for {path.name}")
    return data


def safe(name):
    p = PurePosixPath(name)
    require(p.as_posix() == name and not p.is_absolute() and p.parts and ".." not in p.parts
            and not any(k in name for k in ("\\", ":", "\0")), f"unsafe path {name}")
    path = ROOT.joinpath(*p.parts)
    require(path.resolve().is_relative_to(ROOT), f"outside root {name}")
    return path


def manifest():
    names = set()
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        h, name = line.split("  ", 1)
        require(re.fullmatch("[0-9a-f]{64}", h) and name not in names and name != "SHA256SUMS",
                "malformed manifest row")
        exact(safe(name), h)
        names.add(name)
    if (ROOT / ".git").exists():
        listing = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT)
        committed = set(listing.decode().split("\0")) - {"", "SHA256SUMS"}
        require(names == committed, "manifest vs Git " + str(names ^ committed))
    else:
        files = set()
        for folder, dirs, entries in os.walk(ROOT):
            dirs[:] = [d for d in dirs if d not in {".git", ".lake", "__pycache__"}]
            for name in entries:
                files.add((Path(folder) / name).relative_to(ROOT).as_posix())
        require(files == names | {"SHA256SUMS"}, "check an unmodified release directory")
    print("Release manifest:", len(names), "files, excluding itself.")
    return names


def origins(relative, count, historical):
    inv = ROOT / relative
    with inv.open(encoding="utf-8", newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    require(len(rows) == len({r["path"].casefold() for r in rows}) == count, "historical count")
    for row in rows:
        data = exact(safe(row["path"]), row["sha256"])
        require(re.fullmatch("[0-9a-f]{40}", row["source_blob"]), "source Git object ID")
        if historical:
            require(re.fullmatch("[0-9a-f]{40}", row["source_commit"]) and
                    re.fullmatch("[0-9a-f]{64}", row["source_sha256"]) and row["treatment"],
                    "missing provenance")
        if not historical or row["sha256"] == row["source_sha256"]:
            require(git_id(data) == row["source_blob"], f'Git ID {row["path"]}')
    return {r["path"] for r in rows}


def links(names):
    n = 0
    for name in sorted(names):
        if not name.endswith(".md"):
            continue
        doc = ROOT / name
        body = doc.read_text(encoding="utf-8-sig")
        for raw in re.findall(r"!?\[[^\]\n]*\]\(([^)\n]*)\)", body):
            u = urllib.parse.urlparse(raw.strip("<>"))
            if u.scheme:
                require(u.scheme == "https", "unexpected link scheme in " + name)
                continue
            if not u.path:
                continue
            rel = (doc.parent / urllib.parse.unquote(u.path)).resolve()
            require(rel.is_relative_to(ROOT) and rel.exists(), f"broken link from {name}: {raw}")
            require(rel.is_dir() or rel.relative_to(ROOT).as_posix() in names | {"SHA256SUMS"},
                    f"untracked link from {name}: {raw}")
            if u.fragment and u.fragment.startswith("L"):
                frag = re.fullmatch(r"L(\d+)(?:-L(\d+))?", u.fragment)
                require(frag and rel.is_file(), f"bad local line link from {name}")
                begin, end = int(frag[1]), int(frag[2] or frag[1])
                require(1 <= begin <= end <= len(rel.read_bytes().splitlines()),
                        f"line range outside target in {name}: {raw}")
            if u.fragment and u.path.endswith(("ARGUMENT.md", "FINDINGS.md")):
                require(f'<a name="{u.fragment}"></a>' in rel.read_text(encoding="utf-8"),
                        f"unresolved proof anchor from {name}: {raw}")
            n += 1
    print("Local Markdown file references:", n)


def manuscript(meta):
    pdf = exact(ROOT / meta["attached"], meta["attached_sha256"])
    require(len(pdf) == meta["attached_size"] and pdf.startswith(b"%PDF-"), "attachment length")
    tex = exact(ROOT / meta["input"], meta["input_sha256"]).decode("utf-8")
    require(sha(tex.encode("utf-8") + b"\n") ==
            "a6fc90717e37e943010079c1edfd1e75fc9d8378e163a1064c6569d6052efaec",
            "alternate delivery with an additional newline")
    labels = re.findall(r"\\label\{([^}]+)\}", tex)
    cites = re.findall(r"\\bibitem\{([^}]+)\}", tex)
    uses = set(re.findall(r"\\(?:eqref|ref|pageref)\{([^}]+)\}", tex))
    cited = {k.strip() for x in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", tex)
             for k in x.split(",")}
    require(len(set(labels)) == len(labels) == 57 and uses <= set(labels), "TeX labels")
    require(len(cites) == len(set(cites)) == 17 and cited == set(cites), "TeX citations")
    print(f"TeX {len(labels)} labels, {len(cites)} bibliography keys. Attachment digest matches.")


def index_check(meta, text=None):
    contents = (HERE / "INDEX.md").read_text(encoding="utf-8")
    pattern = (r"(?m)^\| \[((?:Definition|Lemma|Proposition|Theorem|Corollary) [0-9]+\.[0-9]+)"
               r"\]\(\.\./borel-prognostics\.tex#L(\d+)-L(\d+)\) \| (\d+) \|")
    entries = re.findall(pattern, contents)
    require(len(entries) == len({k for k, _, _, _ in entries}) == 38, "statement index")
    lines = (ROOT / meta["input"]).read_text(encoding="utf-8").splitlines()
    pages = unicodedata.normalize("NFKC", text).split("\f") if text is not None else None
    for label, first, last, page in entries:
        kind = "{" + label.split()[0].lower() + "}"
        require(lines[int(first)-1].startswith("\\begin" + kind)
                and lines[int(last)-1] == "\\end" + kind, "TeX statement " + label)
        if pages is not None:
            require(label in pages[int(page)-1], "PDF statement " + label)
    print("Index verified for 38 numbered statements" +
          (" and PDF pages." if pages is not None else "."))


def observations(names):
    """Cross-check the recorded coverage. The separate Lean commands redo the actual proofs."""
    out = (HERE / "lean" / "checks.txt").read_text(encoding="utf-8")
    entries = re.findall(r"^MODULE (\S+) (\d+) (\d+)$", out, re.M)
    counts = {m: (int(k), int(v)) for m, k, v in entries}
    def modules(prefix):
        return {q[len(prefix):-5].replace("/", ".") for q in names
                if q.startswith(prefix + "Prognostics") and q.endswith(".lean")}
    main, other = modules("BorelPrognostics/"), modules("research/lean/")
    require(len(main) == 95 and len(other) == 27 and main.isdisjoint(other),
            "Lean source distribution")
    require(len(entries) == len(counts) == 122 and set(counts) == main | other,
            "observation coverage")
    for group in (main, main | other):
        decls = sum(counts[m][0] for m in group)
        thms = sum(counts[m][1] for m in group)
        summary = f"PASS {len(group)} {decls} {thms} propext Classical.choice Quot.sound"
        require(summary in out.splitlines(), "module totals")
    require("PASS 95 1583 1238 " in out and "Replaying 1576 constants" in out,
            "prior release totals")
    rows = re.findall(r"^((?:Prognostics\.\S+|base_check|six_check))  (.+)$", out, re.M)
    require(len(rows) == len(set(n for n, _ in rows)) == 59, "extended declaration count")
    for n, axioms in rows:
        require(axioms == "(none)" or
                set(axioms.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"},
                "unrecorded assumption " + n)
    print("Recorded output covers 59 axiom queries, 95 original modules and 27 companions.")


def track_check(k, m):
    atoms = [s for i in range(3) for s in itertools.combinations(range(k), i)]
    right = [s for s in atoms if 0 in s]
    left = [s for s in atoms if 0 not in s]
    for d in (1, 2):
        need = sum(len(s) == d for s in right)
        available = sum(len(s) == d for s in left)
        require(m * need <= available, "insufficient track patterns")
    return len(left), len(right)


def split_check(h):
    # Compare contributions to each output with half the whole cell-orbit mass.
    for a,b,c,d in itertools.product((0,1), repeat=4):
        for x,y in ((a,c),(b,d)):
            require(x*h + y*(1-h) == y*h + x*(1-h) == Q(x+y,2), "bisection")


def arithmetic():
    require(track_check(6, 2) == (16, 6), "Lemma 5.2")
    try:
        track_check(5, 2)
    except ValueError as error:
        require(str(error) == "insufficient track patterns", "unexpected negative control")
    else:
        raise ValueError("five-track two-copy control failed")
    require(Q(3, 4)**20 <= Q(1, 256) < Q(3, 4)**19, "spectral exponent")
    require(Q(1, 16) + Q(1, 256) == Q(17, 256) < Q(1, 8), "small threshold")
    require(Q(1,16) / (Q(1,16) + Q(15,16)/256) == Q(256,271) > Q(15,16),
            "large threshold")
    require(Q(1,4)**2 + Q(3,4)**2 == Q(5,8), "mixture")
    split_check(Q(1,2))
    try:
        split_check(Q(1,3))
    except ValueError as error:
        require(str(error) == "bisection", "unexpected split control")
    else:
        raise ValueError("asymmetric split unexpectedly accepted")
    print("Track counts, threshold fractions, 16 cells and mixture checked. "
          "Five tracks, exponent 19 for the stated bound, and a 1/3 split rejected.")


def run(*args, **kw):
    result = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, **kw)
    output = result.stdout.decode("utf-8", "replace")
    require(result.returncode == 0, f"command {args[0]} failed\n{output[-1600:]}")
    return output


def rebuild(meta, strict):
    with tempfile.TemporaryDirectory(prefix="borel-") as folder:
        work = Path(folder)
        env = dict(os.environ, SOURCE_DATE_EPOCH=str(meta["source_date_epoch"]))
        original = ROOT / meta["attached"]
        new = work / original.name
        version = run("tectonic", "--version").strip()
        print(version)
        run("tectonic", "-X", "compile", "--untrusted", "--keep-logs", "-k", "-o", work,
            ROOT / meta["input"], cwd=work, env=env)
        log = new.with_suffix(".log").read_text(encoding="utf-8", errors="replace")
        require(not re.search(r"undefined (?:references|citations)|(?:Reference|Citation) .+ undefined"
                              r"|multiply defined|Overfull \\[hv]box|^! ", log, re.M | re.I),
                "TeX diagnostics")
        build_hash = sha(new.read_bytes())
        print("Rebuilt PDF SHA-256", build_hash)
        eq = build_hash == meta["author_build_sha256"]
        print("Matches archived compiler output:", eq)
        outputs = []
        for label, pdf in [("a", original), ("b", new)]:
            stats = run("pdfinfo", pdf)
            count = int(re.search(r"^Pages:\s+(\d+)", stats, re.M)[1])
            require(count == meta["attached_pages"], "wrong page count")
            text_path = work / (label + ".txt")
            run("pdftotext", "-layout", pdf, text_path)
            data = text_path.read_bytes().replace(b"\r\n", b"\n")
            if label == "a" and (HERE / "INDEX.md").exists():
                index_check(meta, data.decode("utf-8"))
            run("pdftoppm", "-png", "-scale-to", str(meta["render_long_side"]), pdf, work / label)
            pages = sorted(work.glob(label + "-*.png"))
            require(len(pages) == count, "missing page image")
            outputs.append((sha(data), [sha(p.read_bytes()) for p in pages]))
        require(outputs[0] == outputs[1], "text or render differs between PDFs")
        print(f"Equal extracted text and all {count} PNGs at {meta['render_long_side']} px.")
        if strict:
            require(eq and outputs[0] == (meta["pdftotext_layout_lf"], meta["paired_png_sha256"]),
                    "historical fingerprint differs, check versions")
            print("Historical document and rendering fingerprints match.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--rebuild", action="store_true", help="compare a new build to the attachment")
    p.add_argument("--strict", action="store_true", help="also require historical fingerprints")
    p.add_argument("--documents-only", action="store_true", help="limited PDF/TeX comparison only")
    args = p.parse_args()
    meta = json.loads(exact(HERE / "build.json", BUILD))
    manuscript(meta)
    if args.documents_only:
        print("Document-only run, no package verdict.")
    else:
        names = manifest()
        old = origins("research/SOURCES.tsv", 31, True)
        lean = origins("research/lean/ORIGINS.tsv", 37, False)
        require(old | lean <= names, "untracked research items")
        require(all(name in (ROOT / "RESEARCH.md").read_text(encoding="utf-8") for name in old),
                "original absent from research guide")
        print("Historical material: 31 sources and 37 Lean working files.")
        links(names)
        index_check(meta)
        observations(names)
        subprocess.run([sys.executable, "-B", str(HERE / "lean" / "reproduce.py")], check=True)
    arithmetic()
    if args.rebuild or args.strict:
        rebuild(meta, args.strict)


if __name__ == "__main__":
    main()
