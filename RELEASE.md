# Release v1.0.0

**Protocol_A tracked author verification** · 31 December 2026 · [Private tagged edition](https://github.com/elliotglazer/coin-flips/tree/v1.0.0)

The author-side review covers the representation and uniqueness theorems, the supporting lemmas, the qualifications for the corollaries and the boundary examples. No required premise is left open for the statements with their stated hypotheses. The proof of the choice-free result is mathematical. The separate machine checks concern the classical Borel setting. Here v1.0.0 identifies this assembled release. The original Lake package retains its own internal version.

The [target](PROJECT.md) fixes the events, relations, quantifiers, endpoints and extra hypotheses. The [supplied 21-page manuscript](borel-prognostics.pdf) and its [source](borel-prognostics.tex) are unchanged from [the paper intake](https://github.com/elliotglazer/coin-flips/commit/8faeca0b3530a35453f73f23ec92445ce989d1d9). The [original project ZIP](BorelPrognostics.zip) and [unpacked sources](BorelPrognostics/README.md) are unchanged from [the formalization intake](https://github.com/elliotglazer/coin-flips/commit/dec6eabc6c0957007829085147e3ecc49484bb9e).

The archived TeX is the upstream source used by the compiler. One other delivery of the TeX has one additional final newline, SHA-256 `a6fc90717e37e943010079c1edfd1e75fc9d8378e163a1064c6569d6052efaec`. Appending a single LF to this source reproduces that digest. The [release inventory](SHA256SUMS) binds the exact files included here.

## Verification inventory

| Record | Purpose |
|---|---|
| [Statement index](verification/INDEX.md) | Page numbers, TeX ranges and checking notes for all 38 numbered items. |
| [C1–X4](verification/ARGUMENT.md) | Title, abstract, definitions, both characterization theorems, corollaries, examples and internal dependencies. |
| [S1–S4](verification/SOURCES.md) | Published inputs, exact applications, conventions, comparisons and checks on external references. |
| [Orbit compression](verification/ORBIT.md) | A separate ZF proof for the precise use of compression in Theorem 5.3, with coded open covers and two disjoint images per point. |
| [H01–H05, P01–P07, L01–L04, D01](FINDINGS.md) | Earlier objections, changes of scope, source issues, checks on the supplied text and dispositions. |
| [V1–V5](verification/COMPUTATIONS.md) | File checks, PDF rebuild, exact finite arithmetic, negative tests and formal verification commands. |
| [Lean definitions and statements](verification/lean/README.md) | Binders, representations, maps, assumptions and how the two routes to the Borel theorem discharge the comparison premise. |
| [Cumulative handoff](RESEARCH.md) | Actual working arguments, counterexamples, earlier drafts, archived findings, formal work, provenance and gaps. |
| [File hashes](SHA256SUMS) | Delivered SHA-256 values for all other tracked files. |

## Review scope

This is an author-side check under [Protocol A, edition 2 with the 16 December 2026 amendment](https://github.com/elliotglazer/protocols/blob/ed51f74964c5fcddeb6ce0c517c1c1c4937b332a/Protocol_A.md). No independent referee certification is claimed. The historical review of a conditional selection theorem belongs to that earlier result. The new argument checks the representation step as well.

The manuscript uses codable events. The ZF argument only performs countable operations on given or explicitly constructed sequences of codes. The additional choice hypothesis of Corollary 8.8, the free ultrafilter in two counterexamples and the ordered-field hypothesis in the last example stay attached to those claims. The original Lean project uses the ordinary Mathlib measurable space and classical choice. Its coverage is specified in the statement audit.

Use the [P06 qualifications](FINDINGS.md#p06) when reading the explanatory text. Luce and Narens use the joint-order hypotheses in their Theorem 5. Total comparison selects exactly one bias when the order is nontrivial. In the invariant quotient the zero-one comparisons are for biases in the recovered set. The reconstruction of earlier drafts and the missing historical files are identified in the handoff. Earlier working claims carry their original status. The separate model-theoretic work on Fubini measures is outside the project.

## Final check

The attached PDF and the TeX rebuild agree in layout text and on every page rendering. The proof ledger includes the uniform matching, the transfer of codes and the distinction between a sequence of codes and a sequence of codable sets. The special case of orbit compression also has the direct proof linked above.

The original library built from source with 95 modules. Both the project replay over its dependencies and Lean’s fresh replay including the dependency closure succeeded. The statement tests and the [recorded outputs](verification/lean/checks.txt) identify the axiom dependencies. The 27 working modules also compiled in isolation. The archived exploratory queries were excluded from the release build. See [V4–V5](verification/COMPUTATIONS.md) for the scope of these checks, including the two compiler-generated implementations skipped by kernel replay.
