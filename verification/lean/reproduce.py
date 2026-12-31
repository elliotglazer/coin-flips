#!/usr/bin/env python3
"""Check the released Borel Lean package and run exact type and composition probes."""
from __future__ import annotations

import argparse
from collections import Counter
import csv
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import zipfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
PKG = ROOT / "BorelPrognostics"
PIN = "767dce887378022f7df8ec749bf95843177dcf00ab6d6177247108eb67aea369"
ARCHIVE = "6f17a2e14812b73ed70be08f1ebe326885d6b0c18630e65849363de7627a6683"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
SUITE = r"""import Prognostics
open Prognostics.Borel MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section

-- Reconstruct the statement on ordinary Borel events.
example : Board = (ℕ → Bool) := rfl
example : Event = Set (ℕ → Bool) := rfl
example : Bias = Set.Icc (0 : ℝ) 1 := rfl
example : Ranking = (Event → Event → Prop) := rfl
example : (inferInstance : MeasurableSpace (ℕ → Bool)) = borel (ℕ → Bool) :=
  board_measurableSpace_eq_borel
example (p : Bias) : coin p =
    ENNReal.ofReal p.val • Measure.dirac true +
      ENNReal.ofReal (1 - p.val) • Measure.dirac false := rfl
example (p : Bias) : IsProbabilityMeasure (coin p) := coin_isProbabilityMeasure p
example (p : Bias) : bern p = Measure.infinitePi (fun _ : ℕ => coin p) := rfl
example (p : Bias) : IsProbabilityMeasure (bern p) := bern_isProbabilityMeasure p
example (x : Board) (n : ℕ) : even x n = x (2*n) := rfl
example (x : Board) (n : ℕ) : odd x n = x (2*n+1) := rfl
example (t : ℕ → ℕ) (x : Board) : rho t x = x ∘ t := rfl
example (x y : Board) (n : ℕ) : interleave x y n =
    if n % 2 = 0 then x (n/2) else y (n/2) := rfl
example (E : Event) (y : Board) : sect E y = {x | interleave x y ∈ E} := rfl
example (s : Set ℕ) (E : Event) : Supported s E ↔
    ∀ ⦃x y : Board⦄, Set.EqOn x y s → (x ∈ E ↔ y ∈ E) := Iff.rfl
example (r : Ranking) (E F : Event) : Tied r E F ↔ r E F ∧ r F E := Iff.rfl
example (r : Ranking) (E : Event) : Null r E ↔ r E ∅ := Iff.rfl
example (r : Ranking) (h : SectionOrder r) (E : Event) (hE : MeasurableSet E) :
    Null r E ↔ Tied r E ∅ :=
  ⟨fun he => ⟨he, h.pos hE⟩, fun ht => ht.1⟩

def SixCheckBase (r : Ranking) : Prop :=
  (∀ {E : Event}, MeasurableSet E → r E E) ∧
  (∀ {E F G : Event}, MeasurableSet E → MeasurableSet F → MeasurableSet G →
    r E F → r F G → r E G) ∧
  (∀ {E : Event}, MeasurableSet E → r ∅ E) ∧
  (∀ {D E F : Event}, MeasurableSet D → MeasurableSet E → MeasurableSet F →
    Disjoint D E → Disjoint D F → (r E F ↔ r (D ∪ E) (D ∪ F))) ∧
  (∀ (σ : Equiv.Perm ℕ) {E : Event}, MeasurableSet E →
    r E (rho σ ⁻¹' E) ∧ r (rho σ ⁻¹' E) E) ∧
  (∀ {E F : Event}, MeasurableSet E → MeasurableSet F →
    (∀ y : Board, r (sect E y) (sect F y)) → r E F)

def SixCheckWI (r : Ranking) : Prop :=
  ∀ {E F : Event}, MeasurableSet E → MeasurableSet F →
    Supported (Set.range fun n : ℕ => 2*n) E →
    Supported (Set.range fun n : ℕ => 2*n+1) F →
    r (E ∩ F) ∅ → r E ∅ ∨ r F ∅

theorem base_check (r : Ranking) : SixCheckBase r ↔ SectionOrder r := by
  constructor
  · rintro ⟨a,b,c,d,e,f⟩
    exact ⟨a,b,c,d,e,f⟩
  · intro h
    exact ⟨h.refl,h.trans,h.pos,h.cancel,h.perm,h.cong⟩
example (r : Ranking) : WeakIndependence r ↔ SixCheckWI r :=
  weakIndependence_iff_supported r
theorem six_check (r : Ranking) :
    (SixCheckBase r ∧ ¬ r Set.univ ∅ ∧ SixCheckWI r) ↔ Prognostic r := by
  constructor
  · rintro ⟨hb,hn,hw⟩
    exact ⟨(base_check r).mp hb,hn,(weakIndependence_iff_supported r).mpr hw⟩
  · intro h
    exact ⟨(base_check r).mpr h.toSectionOrder,h.nontrivial,
      (weakIndependence_iff_supported r).mp h.wi⟩

example (r : Ranking) : SectionOrder r ↔
    ∃! P : Set Bias, ∀ {E F : Event}, MeasurableSet E → MeasurableSet F →
      (r E F ↔ ∀ p ∈ P, bern p E ≤ bern p F) := sectionOrder_iff r
example (r : Ranking) : Prognostic r ↔
    ∃! p : Bias, ∀ {E F : Event}, MeasurableSet E → MeasurableSet F →
      (r E F ↔ bern p E ≤ bern p F) := prognostic_iff r
example (r : Ranking) : (SixCheckBase r ∧ ¬ r Set.univ ∅ ∧ SixCheckWI r) ↔
    ∃! p : Bias, ∀ {E F : Event}, MeasurableSet E → MeasurableSet F →
      (r E F ↔ bern p E ≤ bern p F) := (six_check r).trans (prognostic_iff r)
example (r : Ranking) : SixCheckBase r ↔
    ∃! P : Set Bias, ∀ {E F : Event}, MeasurableSet E → MeasurableSet F →
      (r E F ↔ ∀ p ∈ P, bern p E ≤ bern p F) :=
  (base_check r).trans (sectionOrder_iff r)
example {r : Ranking} : SectionOrder r ↔
    ∃! P : Set Bias, ∀ {E F : Event}, MeasurableSet E → MeasurableSet F →
      (r E F ↔ ∀ p ∈ P, bern p E ≤ bern p F) :=
  ViaExchangeability.sectionOrder_iff
example {r : Ranking} : Prognostic r ↔
    ∃! p : Bias, ∀ {E F : Event}, MeasurableSet E → MeasurableSet F →
      (r E F ↔ bern p E ≤ bern p F) := ViaExchangeability.prognostic_iff
example {r : Ranking} (hr : SectionOrder r) :
    ∀ {E F : Event}, MeasurableSet E → MeasurableSet F →
    (∀ p : Bias, bern p E ≤ bern p F) → r E F := bernoulli_dominance hr
example {r : Ranking} (hr : SectionOrder r) :
    ∀ {E : Event}, MeasurableSet E → (∀ p : Bias, bern p E = 0) → r E ∅ :=
  hr.universalNullity
example {r : Ranking} (hr : SectionOrder r) :
    ∃! P : Set Bias, Represents r P :=
  hr.existsUnique_represents (hr.universalComparison hr.universalNullity)
example {r : Ranking} (hr : Prognostic r) :
    ∃! p : Bias, ∀ {E F : Event}, MeasurableSet E → MeasurableSet F →
      (r E F ↔ bern p E ≤ bern p F) :=
  hr.bernoulli_characterization (bernoulli_dominance hr.toSectionOrder)
example {r : Ranking} (hr : SectionOrder r) (E F : Event)
    (hE : MeasurableSet E) (hF : MeasurableSet F) :
    r E F ↔ Null r (biasEvent {p : Bias | bern p F < bern p E}) :=
  hr.compare_iff_null_biasEvent (bernoulli_dominance hr) hE hF

example (x : Board) (n : ℕ) :
    frequency x n = (∑ i ∈ Finset.range n, if x i then (1 : ℝ) else 0) / n := rfl
example (p : Bias) :
    frequencySet p = {x | Tendsto (frequency x) atTop (𝓝 (p : ℝ))} := rfl
example (D : Set Bias) :
    biasEvent D = {x | ∃ p ∈ D, x ∈ frequencySet p} := rfl
example {r : Ranking} (hr : SectionOrder r) :
    Represents r {p : Bias | ¬ r (frequencySet p) ∅} :=
  hr.represents_frequency (bernoulli_dominance hr)
example (P : Set Bias) : recoverBiases (profileSection P) = P :=
  recoverBiases_profileSection P
example (P : Set Bias) (E F : BorelEvent) :
    (profileSection P).val E F ↔ ∀ p ∈ P, bern p E.val ≤ bern p F.val := Iff.rfl
example (P : Set Bias) :
    sectionPreorders (OrderDual.toDual P) = profileSection P := rfl
example (R : BorelSectionOrder) :
    OrderDual.ofDual (sectionPreorders.symm R) = recoverBiases R := rfl
example (P Q : Set Bias) : profileSection P ≤ profileSection Q ↔ Q ⊆ P :=
  profileSection_le_iff
example : Function.Bijective bernoulliPrognostic := bernoulli_bijective
example : Bias ≃ BorelPrognostic := bernoulliEquiv
example (p : Bias) (E F : BorelEvent) :
    (bernoulliEquiv p).val E F ↔ bern p E.val ≤ bern p F.val :=
  bernoulliEquiv_apply p E F
example (r : BorelPrognostic) (E F : BorelEvent) :
    r.val E F ↔ bern (bernoulliEquiv.symm r) E.val ≤ bern (bernoulliEquiv.symm r) F.val :=
  bernoulliEquiv_inverse r E F
example {r : Ranking} (hr : SectionOrder r) :
    WeakIndependence r ↔ (∀ {E F : Event}, MeasurableSet E → MeasurableSet F → r E F) ∨
      (∃! p : Bias, Represents r {p}) := without_nontriviality hr
example {r : Ranking} (hr : Prognostic r) :
    ∃ p : Bias, Represents r {p} ∧
      (∀ q : Bias, ¬ r (frequencySet q) ∅ ↔ q = p) ∧
      r (frequencySet p)ᶜ ∅ ∧
      ∀ {E : Event}, MeasurableSet E → (r E ∅ ↔ bern p E = 0) :=
  empirical_identification hr
"""

def digest(data):
    return hashlib.sha256(data).hexdigest()


def require(ok, why):
    if not ok:
        raise ValueError(why)


def read(p):
    return p.read_text(encoding="utf-8-sig")


def check_anchor(record, data):
    raw = data.splitlines(keepends=True)
    i, j = record["lines"]
    require(1 <= i <= j <= len(raw), "bad range")
    block = b"".join(raw[i-1:j])
    require(digest(block) == record["sha256"], "declaration digest " + record["id"])
    header = block.decode("utf-8").split()
    require(header[:2] == [record["kind"], record["export"].split(".")[-1]],
            "header " + record["id"])


def test_rejections(rows):
    """The seal detects drift. It does not evaluate mathematical meaning."""
    by_id = {r["id"]: r for r in rows}
    trial = " ".join(f"(h{i} : True)" for i in range(65))
    for ident, extra in [
        ("L41", trial),
        ("L41", "(extra : " + " ∧ ".join(["True"] * 65) + ")"),
        ("L34", ":= ∅"),
        ("L48", " /- characterization deferred -/"),
    ]:
        row = by_id[ident]
        lines = (ROOT / row["file"]).read_bytes().splitlines(keepends=True)
        i, j = row["lines"]
        if ident == "L34":
            lines[j-1] = b"  " + extra.removeprefix(":= ").encode() + b"\n"
        elif ident == "L41":
            before, after = lines[i-1].split(b" (r : Ranking)", 1)
            lines[i-1] = before + b" " + extra.encode() + b" (r : Ranking)" + after
        else:
            lines[j-1] = lines[j-1].rstrip() + extra.encode() + b"\n"
        try:
            check_anchor(row, b"".join(lines))
        except ValueError as e:
            require("declaration digest" in str(e), "unexpected negative result")
        else:
            raise ValueError("mutation accepted for " + ident)


def static():
    manifest = (HERE / "anchors.json").read_bytes()
    require(digest(manifest) == PIN, "anchor list changed")
    obj = json.loads(manifest)
    require(digest((ROOT / obj["target"]).read_bytes()) == obj["source_sha256"], "TeX changed")
    archive = ROOT / obj["source_archive"]
    # These two verification programs were distributed separately from the Borel ZIP.
    for name, h in [
        ("AuditAll.lean", "a3faa6e7029494ed01a81b1575f05f357414c795f5f9047ffc33ea26e821a7c9"),
        ("ReplayLibrary.lean", "32ef58220daeeda1e01c6ab332c3d712f40dfd173c82f216f78f38316fec182b")
    ]:
        require(digest((HERE / "original" / name).read_bytes()) == h, "historical checker " + name)
    passage = read(HERE / "original" / "README.md").split("\n---\n\n")[-1]
    passage = passage.replace("../../../BorelPrognostics.zip", "BorelPrognostics.zip")
    require(digest(passage.encode()) == "b281d14f67d272ee49e034243e4a499fbd1a321d4a2a210e99f8925605deb950",
            "historical Borel audit extract")
    data = archive.read_bytes()
    require(ARCHIVE == digest(data) == obj["archive_sha256"], "wrong ZIP")
    git_blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    require(git_blob == obj["source_git_blob"], "source Git object mismatch")
    package_manifest = (PKG / "SHA256SUMS").read_bytes()
    require(digest(package_manifest) == obj["archive_manifest_sha256"], "wrong member list")
    members = {}
    for row in package_manifest.decode().splitlines():
        h, name = row.split("  ", 1)
        require(name not in members, "duplicate inner row")
        members[name] = h
    members["SHA256SUMS"] = digest(package_manifest)
    with zipfile.ZipFile(archive) as z:
        require(len(set(x.casefold() for x in z.namelist())) == len(z.namelist()) == 103,
                "member count or duplicate")
        require(set(z.namelist()) == {"BorelPrognostics/" + n for n in members},
                "unlisted or missing ZIP entry")
        for name, h in members.items():
            require(not PurePosixPath(name).is_absolute() and ".." not in name.split("/")
                    and "\\" not in name and ":" not in name, "unsafe path")
            file = PKG / name
            require(not file.is_symlink() and file.read_bytes() == z.read("BorelPrognostics/" + name)
                    and digest(file.read_bytes()) == h, name)
    lean_files = {n for n in members if n.endswith(".lean")}
    require(len(lean_files) == 97, "Lean file count")
    listed = set()
    for folder, dirs, files in os.walk(PKG):
        dirs[:] = [d for d in dirs if d != ".lake"]
        for f in files:
            if f.endswith(".lean"):
                listed.add((Path(folder) / f).relative_to(PKG).as_posix())
    require(listed == lean_files, "unlisted Lean member")
    lib = {p[:-5].replace("/", ".") for p in lean_files if p.startswith("Prognostics")}
    pending, visited, external = ["Prognostics"], set(), set()
    while pending:
        mod = pending.pop()
        if mod in visited:
            continue
        require(mod in lib, "unexpected import " + mod)
        visited.add(mod)
        source = read(PKG / (mod.replace(".", "/") + ".lean"))
        for dep in re.findall(r"^import (\S+)", source, re.M):
            if dep.startswith("Mathlib."):
                external.add(dep)
            else:
                pending.append(dep)
    require(visited == lib and len(visited) == 95 and len(external) == 34, "import graph")
    for n in lean_files:
        text = re.sub(r"/-.*?-/|--[^\n]*", "", read(PKG / n), flags=re.S)
        require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|run_tac|run_cmd|"
                              r"implemented_by|extern|sorryAx|ofReduceBool|unsafeCast|"
                              r"skipKernelTC)\b", text), n + " contains a review marker")
    require(read(PKG / "lean-toolchain").strip() == obj["toolchain"], "toolchain pin")
    packages = json.loads(read(PKG / "lake-manifest.json"))["packages"]
    require({p["name"]: p["rev"] for p in packages} == obj["packages"], "package pins")
    rows = obj["entries"]
    require(len(rows) == len({r["export"] for r in rows}) == len({r["id"] for r in rows}) == 54,
            "anchor count")
    for row in rows:
        check_anchor(row, (ROOT / row["file"]).read_bytes())
    # The binder inventory is a human classification. This verifies that its
    # cross-references and reported totals still describe the checked sources.
    bfile = HERE / "binders.tsv"
    require(digest(bfile.read_bytes()) ==
            "f6792f206f55b71e44ddacb4b794940ade4d541312542e907c4895e43688e9fc", "binder ledger")
    binders = list(csv.DictReader(read(bfile).splitlines(), delimiter="\t"))
    require(Counter(b["bin"] for b in binders) == {"SOURCE": 89, "TYPING": 76},
            "binder totals")
    closed = {"L01", "L02", "L03", "L04", "L38", "L44", "L48"}
    require({b["anchor"].split(".")[0] for b in binders} ==
            {a["id"] for a in rows} - closed - {"L37"}, "binder coverage")
    nlines = len(read(ROOT / obj["target"]).splitlines())
    for b in binders:
        r = b["tex_lines"].split("-")
        require(1 <= int(r[0]) <= int(r[-1]) <= nlines, "binder line reference")
    for a in rows:
        start, end = a["tex_lines"]
        require(1 <= start <= end <= nlines, "anchor line reference")
    test_rejections(rows)
    print("ZIP 103/103. Lean 97 files. Import closure 95 modules. Direct Mathlib imports 34.")
    print("54 source anchors checked. Rejected all four in-memory statement mutations.")
    return obj, lib, sorted(external)


def run(command, input_text=None, cwd=PKG, env=None, quiet=False):
    proc = subprocess.run(command, cwd=cwd, env=env,
                          input=None if input_text is None else input_text.encode("utf-8"),
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    text = proc.stdout.decode("utf-8", "replace").replace("\r\n", "\n")
    if proc.returncode or not quiet:
        print(text.rstrip(), flush=True)
    require(proc.returncode == 0, f"{command[0]} exited {proc.returncode}")
    return text


def pins(metadata):
    version = run(["lean", "--version"], quiet=True).strip()
    print(version, flush=True)
    require(metadata["lean_commit"] in version, "Lean commit")
    for name, rev in metadata["packages"].items():
        path = PKG / ".lake" / "packages" / name
        if (path / ".git").exists():
            real = run(["git", "-C", str(path), "rev-parse", "HEAD"], quiet=True).strip()
            require(rev == real, "working tree revision " + name)
        else:
            raise ValueError("Need a checkout of " + name + " at " + rev)
    print("All dependency revisions matched.", flush=True)


def audit_outputs(text, wanted):
    matches = re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", text)
    seen = dict(matches)
    for n in re.findall(r"'([^']+)' does not depend on any axioms", text):
        seen[n] = ""
    require(set(seen) == set(wanted), f"missing or additional outputs {set(seen) ^ set(wanted)}")
    for name, atoms in seen.items():
        unexpected = {x.strip() for x in atoms.split(",") if x.strip()} - ALLOWED
        require(not unexpected, "unexpected axioms " + name + str(unexpected))
    require("sorryAx" not in text and "warning:" not in text and "error:" not in text,
            "unresolved Lean diagnostic")
    return seen


def audit(metadata, lib):
    pins(metadata)
    for mod in lib:
        obj = PKG / ".lake/build/lib/lean" / (mod.replace(".", "/") + ".olean")
        require(obj.is_file() and obj.stat().st_size > 0, "missing compiled module " + mod)
    print("Found all 95 build products.", flush=True)
    sample = run(["lean", "Example.lean"], quiet=True)
    require(not sample.strip(), "Example.lean diagnostics " + sample)
    print("Example.lean passed.", flush=True)
    source_names = ["Prognostics.Borel." + n for n in
                    re.findall(r"^#print axioms (\S+)", read(PKG / "AuditBorel.lean"), re.M)]
    require(len(source_names) == 15, "audit command count")
    out = run(["lean", "AuditBorel.lean"], quiet=True)
    audited = audit_outputs(out, source_names)
    require(all({a.strip() for a in s.split(",")} == ALLOWED for s in audited.values()),
            "axiom sets differ from historic release")
    print("AuditBorel.lean 15/15 printed exactly the three standard axioms.", flush=True)
    print("AuditBorel.lean output with LF endings", digest(out.encode()), flush=True)
    require(out.strip() in read(PKG / "Verification.txt"), "historical audit transcript changed")
    print("Original record contains the same normalized output.", flush=True)
    names = [r["export"] for r in metadata["entries"] if r["kind"] != "structure"]
    # Structures are tested above through their constructors and projections.
    names.extend(["Prognostics.Borel.SectionOrder.universalNullity",
                  "Prognostics.Borel.SectionOrder.universalComparison",
                  "Prognostics.Borel.SectionOrder.represents_frequency",
                  "Prognostics.Borel.Prognostic.bernoulli_characterization",
                  "Prognostics.Borel.nadkarni_hyperfinite", "base_check", "six_check"])
    probes = SUITE + "".join("#print axioms " + n + "\n" for n in names)
    res = run(["lean", "--stdin"], input_text=probes, quiet=True)
    reviewed = audit_outputs(res, names)
    print(f"{SUITE.count('example ')} examples plus base_check and six_check compiled.")
    print("Extended axiom check", len(reviewed), "declarations. Output", digest(res.encode()))
    print("Probe input", digest(probes.encode()), flush=True)
    for name in sorted(reviewed):
        print(name + "  " + (reviewed[name] or "(none)"))
    diagnostic = (HERE / "LibraryCheck.lean").read_text(encoding="utf-8")
    scan = run(["lean", "--stdin"], input_text=diagnostic, quiet=True)
    modules = re.findall(r"^MODULE (\S+) (\d+) (\d+)$", scan, re.M)
    require(len(modules) == 95 and {k for k, _, _ in modules} == lib, "module audit coverage")
    decls = sum(int(n) for _, n, _ in modules)
    thms = sum(int(n) for _, _, n in modules)
    expected = f"PASS 95 {decls} {thms} propext Classical.choice Quot.sound"
    require(scan.strip().endswith(expected) and len(scan.strip().splitlines()) == 96,
            "unexpected module diagnostics")
    print("Library audit output", digest(scan.encode()), flush=True)
    print(scan.rstrip(), flush=True)


def history():
    source = HERE / "original"
    original = read(source / "README.md")
    audit_result = run(["lake", "env", "lean", str(source / "AuditAll.lean")])
    checked = re.search(r"Checked (\d+) declarations in (\d+) project modules. Axioms used \[(.*?)\]",
                        audit_result)
    require(checked and (checked[1], checked[2]) == ("1583", "95") and
            {a.strip() for a in checked[3].split(",")} == ALLOWED, "original library audit")
    replayed = run(["lake", "env", "lean", "--run", str(source / "ReplayLibrary.lean")])
    recorded = [line for line in original.splitlines()
                if line.startswith(("Replaying ", "Kernel replay passed."))]
    require(len(recorded) == 2 and all(line in replayed.splitlines() for line in recorded),
            "kernel summary differs from the original record")
    print("Original declaration and kernel counts reproduced.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--imports", action="store_true", help="list direct Mathlib dependencies")
    parser.add_argument("--cache", action="store_true", help="get these dependencies from Mathlib")
    parser.add_argument("--build", action="store_true", help="build the original Lake package")
    parser.add_argument("--audit", action="store_true", help="run the original and expanded checks")
    parser.add_argument("--history", action="store_true", help="replay the original library checks")
    parser.add_argument("--kernel", action="store_true", help="fresh kernel replay of the full import")
    parser.add_argument("--inside-lake", action="store_true", help=argparse.SUPPRESS)
    args = parser.parse_args()
    metadata, lib, imports = static()
    if args.imports:
        print("\n".join(imports))
    if args.cache:
        subprocess.run(["lake", "exe", "cache", "get", *imports], cwd=PKG, check=True)
    if args.build:
        subprocess.run(["lake", "build"], cwd=PKG, check=True)
    if args.audit:
        if args.inside_lake:
            audit(metadata, lib)
        else:
            subprocess.run(["lake", "env", sys.executable, "-B", str(Path(__file__).resolve()),
                            "--inside-lake", "--audit"], cwd=PKG, check=True)
    if args.history:
        history()
    if args.kernel:
        subprocess.run(["lake", "env", "leanchecker", "--fresh", "--verbose", "Prognostics"],
                       cwd=PKG, check=True)
        print("Fresh replay completed for Prognostics and its imports.")


if __name__ == "__main__":
    main()
