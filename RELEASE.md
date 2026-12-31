# Private release preparation

31 December 2026. The paper and original formal project are available. The new Lean build is in progress. This is an interim inventory.

The [target](PROJECT.md) fixes the events, relations, quantifiers, endpoints and extra hypotheses. The [supplied 21-page manuscript](borel-prognostics.pdf) and its [source](borel-prognostics.tex) are unchanged from [the paper intake](https://github.com/elliotglazer/coin-flips/commit/8faeca0b3530a35453f73f23ec92445ce989d1d9). The [original project ZIP](BorelPrognostics.zip) and [unpacked sources](BorelPrognostics/README.md) are unchanged from [the formalization intake](https://github.com/elliotglazer/coin-flips/commit/dec6eabc6c0957007829085147e3ecc49484bb9e).

## Verification inventory

| Record | Purpose |
|---|---|
| [C1–X4](verification/ARGUMENT.md) | Title, abstract, definitions, both characterization theorems, corollaries, examples and internal dependencies. |
| [S1–S4](verification/SOURCES.md) | Published inputs, exact applications, conventions, comparisons and checks on external references. |
| [Orbit compression](verification/ORBIT.md) | A separate ZF proof for the precise use of compression in Theorem 5.3, with coded open covers and two disjoint images per point. |
| [H01–H05, P01–P07, L01–L03, D01](FINDINGS.md) | Earlier objections, changes of scope, source issues, checks on the supplied text and dispositions. |
| [V1–V4](verification/COMPUTATIONS.md) | File checks, PDF rebuild, exact finite arithmetic, negative tests and formal verification commands. |
| [Lean definitions and statements](verification/lean/README.md) | Binders, representations, maps, assumptions and how the two routes to the Borel theorem discharge the comparison premise. |
| [Cumulative handoff](RESEARCH.md) | Actual working arguments, counterexamples, earlier drafts, archived findings, formal work, provenance and gaps. |
| [File hashes](SHA256SUMS) | Delivered SHA-256 values for all other tracked files. |

## Review scope

This is an author-side check under [Protocol A, edition 2 with the 16 December 2026 amendment](https://github.com/elliotglazer/protocols/blob/ed51f74964c5fcddeb6ce0c517c1c1c4937b332a/Protocol_A.md). No independent referee certification is claimed. The historical review of a conditional selection theorem belongs to that earlier result. The new argument checks the representation step as well.

The manuscript uses codable events. The ZF argument only performs countable operations on given or explicitly constructed sequences of codes. The additional choice hypothesis of Corollary 8.8, the free ultrafilter in two counterexamples and the ordered-field hypothesis in the last example stay attached to those claims. The original Lean project uses the ordinary Mathlib measurable space and classical choice. Its coverage is specified in the statement audit.

The note on P06 records three reading qualifications for the discussion of earlier work, selection by total comparison, and the quotient restricted to the recovered set of biases. The reconstruction of earlier drafts and the missing historical files are identified in the handoff. Earlier working claims carry their original status. The separate model-theoretic work on Fubini measures is outside the project.
