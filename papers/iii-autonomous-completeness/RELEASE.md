# Part III · Strong axioms for coin flipping

Part III · 2 January 2027 · 69 pages · Public version 2.1.0 · `prognostics-iii-v2.1.0`

[Manuscript](main.pdf) · [TeX](main.tex) · [Scope](PROJECT.md) · [Verification](INVENTORY.md) · [Findings](FINDINGS.md) · [Research](RESEARCH.md) · [Source history](WORK.md) · [Release](RELEASE.md)

**Protocol_A tracked author verification**, under [edition 2 with the research handoff amendment](https://github.com/elliotglazer/protocols/blob/ed51f74964c5fcddeb6ce0c517c1c1c4937b332a/Protocol_A.md). **Public edition.** [`elliotglazer/coin-flips`](https://github.com/elliotglazer/coin-flips/tree/prognostics-iii-v2.1.0/papers/iii-autonomous-completeness) at tag `prognostics-iii-v2.1.0`.

The new axiom comparison precedes substitution. The final chapters now compare unequal laws and prove internal results about sets of streams.

## Scope of verification

The mathematical checks concern the results and hypotheses specified in [the project](PROJECT.md) and [the inventory](INVENTORY.md), including the abstract, applications and inter-paper dependencies. [The findings](FINDINGS.md) preserve objections, resolutions and boundaries. Additional agent checks concern only the parts they identify. This is author verification. No claim of formal verification or independent human review is made. No unresolved premise is used silently. Subsequent open problems in the handoff are outside the claims.

## Reproduction

Use a byte-preserving checkout of the tag. From this paper's directory run

```text
python -B verify.py
python -B history/revisions.py
python -B verify.py --exact
```

The first command checks [the file inventory](SHA256SUMS), excluding the inventory itself. The second resolves the sources identified by the new reviews from the complete repository and verifies the recorded working assemblies. The last rebuilds in a temporary directory. Python 3.14.7 and MiKTeX 25.3 with pdfTeX 1.40.27, shell escape and package installation disabled, produced stable cross-references after three passes. The [build script](verify.py) specifies the epoch, omission of PDF dates and trailer IDs, and checks for unresolved references. Other toolchains can use `--build` to compare bytes without requiring identical PDF metadata. No mathematical assertion relies on a software check.

Use the [shared guide](../../research/series/README.md) to check the additional working sources and historical edits. The files for all three papers are released together. A complete checkout is necessary for the cross-paper references.

The added [CFA analysis](main.pdf#page=2) proves a type upper bound. See [III-C1–C4](INVENTORY.md).

| Artifact | SHA-256 |
| --- | --- |
| [main.tex](main.tex) | `2edeb715b8c4140645af0ee5033459c81880a8ff107476b1fdd7eda15fc8ad99` |
| [main.pdf](main.pdf) | `b402a5462b4e16f0b2c469601702d79e808cb2a75644040bf1bbe6288f81f840` |
| [history/V1-SOURCES.tsv](history/V1-SOURCES.tsv) | `5531b373bd74fcfc4dbeb9b7919c4aa43d3fea2938afe84e91226cfcf1c5d6a0` |
| [history/V2-SOURCES.tsv](history/V2-SOURCES.tsv) | `18a7cc860702f576eacc68faea606f357b188ab8577da4b39edbd0f0803fa300` |
| [history/V21-SOURCES.tsv](history/V21-SOURCES.tsv) | `0beec45977b37ea711b515df4818e9e3e2f50b85126ae07a9f4de5225eb5797a` |
| [review/INPUTS.tsv](review/INPUTS.tsv) | `60ffe5606c102bb1f860ae6e4b71d3d9d1cf41c28b24d760c241dca8a73a88b5` |

The final build contains 69 pages. Text extraction and page bounds disclosed no blank pages, unresolved reference markers or clipping. See the [research guide](RESEARCH.md) for original notes, recovered versions and missing material.
