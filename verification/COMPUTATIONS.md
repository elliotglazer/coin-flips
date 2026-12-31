# Reproducing the checks

[Release](../RELEASE.md) · [Proof ledger](ARGUMENT.md) · [Lean statement audit](lean/README.md) · [Full manifest](../SHA256SUMS)

The mathematical arguments establish the assertions of the [paper](../borel-prognostics.pdf). No computational oracle is a premise. The tests below check the specific files, special finite calculations and formal statements identified here. They do not infer any general theorem from sampled events or biases.

## V1. Release integrity

Run the following commands in a checkout of the tagged revision, at the repository root. Use Python 3.10 or later. The first command needs only the standard library and Git when in a Git checkout. It can also check a pristine release archive without Git.

~~~sh
python -B verification/verify.py
python -B verification/verify.py --rebuild
python -B verification/verify.py --strict
~~~

The [program](verify.py) checks every SHA-256 in the manifest and compares its path set to the index, excluding the manifest itself. The tag binds the manifest. The [manuscript history](../research/SOURCES.tsv) has 31 entries and the [formal research inventory](../research/lean/ORIGINS.tsv) has 37. I checked all 31 historical source hashes against their pinned revisions. Nineteen files preserve the original bytes. The other twelve record their edits in the inventory. All 37 formal research files match their original Git objects. Each entry has a delivered digest and a source object ID. Unedited originals are also checked as Git blobs. An extract's delivered bytes and the original object's identity have distinct fields. The software does not recreate omitted material. Relative Markdown file links in the tracked guides and notes must resolve to the release. The test does not certify remote websites or line anchors.

The release was prepared with CPython 3.14.7, Git 2.50.1.windows.1 and a 64-bit Windows toolchain. The [document fingerprints](build.json), [statement anchors](lean/anchors.json), [ZIP](../BorelPrognostics.zip) and [inner checksums](../BorelPrognostics/SHA256SUMS) pin the verification inputs. Use a fresh checkout to distinguish committed bytes from local edits. The build directory under `BorelPrognostics/.lake` is not part of the release.

## V2. The supplied PDF and the source

The source label scan found 57 distinct labels and 17 distinct bibliography keys. The reference targets are defined and all keys are cited. The optional rebuild uses a new temporary directory. The commands it runs on the TeX file with `SOURCE_DATE_EPOCH=1798716441`, and on **each** PDF, are equivalent to

~~~sh
tectonic -X compile --untrusted --keep-logs -k -o "$out" "$src/borel-prognostics.tex"
pdfinfo "$pdf"
pdftotext -layout "$pdf" "$text"
pdftoppm -png -scale-to 1040 "$pdf" "$prefix"
~~~

The [fingerprints](build.json) include the original, the compiler output, the Tectonic bundle, the layout text with both line-ending conventions, and the 21 corresponding PNG digests in page order. The tools used were Tectonic 0.17.0+20260731 with its default v33 bundle, Poppler 24.04.0 for text and Poppler 26.11.0 for inspection and rendering. Tectonic may need to fetch its bundle. Supply a writable cache and temporary directory. The historical run used the recorded tool versions and cached bundle.

| Test | Observed result |
|---|---|
| Supplied PDF | 277,872 bytes, 21 pages. Exact digest from [PROJECT.md](../PROJECT.md). |
| Fresh TeX build | 198,323 bytes, 21 pages. SHA-256 `276eb1b2e92a8975bcf22d88f3298c1f1fd854a4fda11c637d06b99a88bb949e`, identical to the original compiler output. |
| Final build log | No undefined references or citations, multiply defined labels or overfull boxes detected. |
| Layout comparison | Identical text after line-ending normalization. SHA-256 `0e9959f84e5e6a04cd22500df001950c5c75af111c7962794e708a2874e0256f`. |
| Image comparison | 21 of 21 pairs identical as PNG bytes at a 1,040-pixel long side. Pages 1, 9, 16 and 21 also inspected visually. |

`--rebuild` compares like with like in the local environment. `--strict` additionally checks the archived compilation and rendering fingerprints. Differences in tool versions may affect the latter. The supplied PDF is preserved unchanged. This comparison concerns the layout and rendered content and makes no inference about invisible PDF objects.

The [statement index](INDEX.md) links the 38 numbered statements to their pages, TeX blocks and corresponding argument steps. The program tests the beginning and end of every block against the indicated environment. For the page comparisons it normalizes the extracted text to NFKC to cover ligatures in labels such as “Definition”. This extra normalization is **not** used to decide whether the two PDFs have the same extracted text.

## V3. Exact numerical checks

The [program](verify.py) uses integer counts and rational arithmetic. The domain of each loop is finite. The cited proof steps establish why these particular bounds and coefficients suffice.

| Claim | Finite calculation | Negative test or scope |
|---|---|---|
| N2, Lemma 5.2 | Enumerate the subsets of six labels of sizes 0, 1 and 2. Six patterns contain label 0. Of the 16 that omit it, five singletons and ten pairs accommodate two disjoint copies of the one singleton and five pairs. | Five tracks have only six available pairs for a required eight. This rejects that particular packing. |
| M2, Lemma 7.3 | $(3/4)^{20}\le 1/256$. The small-set denominator is bounded by $17/256<1/8$. The other bound is $256/271>15/16$. | $(3/4)^{19}>1/256$. This concerns the displayed sufficient estimate only. |
| M3, Lemma 7.4 | For all 16 bit patterns $(a,b,c,d)$, test both pairs $(x,y)=(a,c),(b,d)$. The coefficients $xh+y(1-h)$ and $yh+x(1-h)$ both equal $(x+y)/2$ at $h=1/2$. | Setting $h=1/3$ fails the same test. C3 supplies the actual simultaneous selector. |
| X2, §9.3 | $(1/4)^2+(3/4)^2=5/8$. Both atoms of the bias distribution give this same agreement probability. | The sections have probability $1/2$ in the mixture. See X2 for the exact events. |

## V4. Lean inputs and checks

The [original project](../BorelPrognostics/README.md) records its own earlier build in [Verification.txt](../BorelPrognostics/Verification.txt). This is evidence about the original project. The [new audit](lean/README.md) records the definitions and statement comparisons for this edition. Its [script](lean/reproduce.py) checks every one of the 103 original archive members, the library import graph, 54 statement anchors, toolchain and dependency pins. All four mutated-source controls were rejected.

The exact commands for the fresh build and extended checks are given in the [Lean guide](lean/README.md). Use Lean 4.30.0 at `d024af099ca4bf2c86f649261ebf59565dc8c622` and Mathlib at `c5ea00351c28e24afc9f0f84379aa41082b1188f`. All nine required revisions are listed in [the original manifest](../BorelPrognostics/lake-manifest.json). The new build starts from **uncompiled project sources**. Only the pinned dependencies use the upstream Mathlib cache. The 37 research files are outside this import graph.

### Recorded results

The [recorded observations](lean/checks.txt) include the two historical summaries, probe digests, per-declaration axiom lists, and module counts. They are a selection of reproducible mathematical output. Local paths, build times and repeated headings are omitted. The SHA-256 values of the compiled probe inputs and of their printed diagnostics in that record use UTF-8 with LF line endings.

| Check | Observed result |
|---|---|
| Pins and cache | Lake 5.0.0-src+d024af0 with Lean 4.30.0 on x86_64 Windows. Nine revisions matched. The 34 direct Mathlib imports requested 2,667 dependency files. |
| Clean library build | All 93 proof modules and two entry points built, 2,778 Lake jobs including dependencies. Zero errors and zero warnings in the fresh run. |
| Supplied example and audit | Example passed. All 15 named results used precisely `propext`, `Classical.choice` and `Quot.sound`. The normalized audit output, SHA-256 `94b53c4b36ac5adefc87c9d84b80f0e2c216851cbcd6122942926848860ba1e5`, agrees with the archived output. |
| Statement probes | 45 examples and two equivalences between the expanded and bundled hypotheses compiled. All 59 extended transitive axiom checks passed. See the [binder table](lean/binders.tsv) and [correspondence guide](lean/README.md). |
| Library-wide audit | The new diagnostic counted 1,583 constant entries across the 95 project modules, including 1,238 theorem entries. Its set of axiom dependencies was exactly the three above. The original diagnostic returned the same module and entry counts. |
| Project kernel replay | The original replay produced 1,576 distinct names after merging seven repeated statements, with no extra proof terms. Its counts agree with the [original Borel record](lean/original/README.md). |
| Fresh kernel replay | `lake env leanchecker --fresh --verbose Prognostics` completed successfully with the transitive imports, starting in a fresh environment. |

The count of entries includes generated declarations. Seven repeated theorem entries account for the difference $1583-1576$. The kernel's standard replay does not import unsafe or partial implementations as mathematical proofs. The two skipped entries were generated recursive implementations, `Prognostics.Borel.Matching.Partial.before._unsafe_rec` and `Prognostics.Borel.OrbitQuota.chain._unsafe_rec`. The safe recursive definitions and the proofs using them are checked. Neither the library-wide axiom traversal nor the proof statements introduce an axiom for these implementations.

## V5. Separate check of the mathematical working modules

From the same checkout, after the library build, use

~~~sh
python -B verification/lean/companion.py
python -B verification/lean/companion.py --cache
python -B verification/lean/companion.py --build
~~~

The [companion script](lean/companion.py) takes the 27 files marked `companion` in the [originals table](../research/lean/ORIGINS.tsv), verifies the hashes, checks that they do not shadow the distributed modules and orders their imports topologically. It requests seven further direct Mathlib imports. Six additional cache files were needed on the recorded run. For compilation the script constructs a temporary directory holding links or copies of the original compiled library and prepends that directory to the module search path. The new objects are confined to that directory. The combined diagnostic imports the 27 modules together with the released library and expects exactly 122 modules.

All 27 mathematical companions compiled. They add 388 constant entries, including 349 theorem entries. The extended traversal counted 1,971 entries including 1,587 theorem entries in 122 modules and found no additional axioms. The [per-module figures](lean/checks.txt) distinguish the two sets. The ten [exploratory probes](../research/lean/README.md) are historical experiments outside this build. The separate kernel replays in V4 concern the original project.

## Trust boundary

Python and Git perform byte, path, provenance and arithmetic checks. Tectonic and Poppler perform the typesetting and layout checks. Lean, its kernel implementation, the compiler and the pinned dependencies form the software environment for the formal companion. The repeated kernel checks use the same implementation. The mathematical proof ledger covers the ZF argument, including the simultaneous claims and constructions involving Borel codes. No assertion about the correctness of a historical working draft, a general Fubini principle, or forcing follows from these checks.
