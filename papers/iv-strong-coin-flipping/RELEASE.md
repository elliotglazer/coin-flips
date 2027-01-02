# Part IV · Strong coin flipping and its consistency

Part IV · 2 January 2027 · 216 pages · Public version 2.1.0 · `prognostics-iv-v2.1.0`

[Manuscript](main.pdf) · [TeX](main.tex) · [Scope](PROJECT.md) · [Verification](INVENTORY.md) · [Findings](FINDINGS.md) · [Research](RESEARCH.md) · [Source history](WORK.md) · [Release](RELEASE.md)

**Protocol_A tracked author verification**, under [edition 2 with the research handoff amendment](https://github.com/elliotglazer/protocols/blob/ed51f74964c5fcddeb6ce0c517c1c1c4937b332a/Protocol_A.md). **Public edition.** [`elliotglazer/coin-flips`](https://github.com/elliotglazer/coin-flips/tree/prognostics-iv-v2.1.0/papers/iv-strong-coin-flipping) at tag `prognostics-iv-v2.1.0`.

This edition verifies the transfer over Zermelo grounds with Choice. The uniqueness construction enlarges the support filter and the prescription fails there. See [IV-Z1–Z7](INVENTORY.md).

## Scope of verification

The mathematical checks concern the results and hypotheses specified in [the project](PROJECT.md) and [the inventory](INVENTORY.md), including the abstract, applications and inter-paper dependencies. [The findings](FINDINGS.md) preserve objections, resolutions and boundaries. Additional agent checks concern only the parts they identify. This is author verification. No claim of formal verification or independent human review is made. No unresolved premise is used silently. Subsequent open problems in the handoff are outside the claims.

## Reproduction

Use a byte-preserving checkout of the tag. From this paper's directory run

```text
python -B verify.py
python -B history/revisions.py
python -B verify.py --exact
```

The first command checks [the file inventory](SHA256SUMS), excluding the inventory itself. The second resolves the sources identified by the new reviews from the complete repository and verifies the recorded working assemblies. The last rebuilds in a temporary directory. Python 3.14.7 and MiKTeX 25.3 with pdfTeX 1.40.27, shell escape and package installation disabled, produced stable cross-references after three passes. The [build script](verify.py) specifies the epoch, omission of PDF dates and trailer IDs, and checks for unresolved references. Other toolchains can use `--build` to compare bytes without requiring identical PDF metadata. No mathematical assertion relies on a software check. See also [the two earlier replay tests](BUILD.md).

Use the [shared guide](../../research/series/README.md) to check the additional working sources and historical edits. The files for all three papers are released together. A complete checkout is necessary for the cross-paper references.

| Artifact | SHA-256 |
| --- | --- |
| [main.tex](main.tex) | `deab2d64ae4137ba873b3219e0655e7ee4c23dfa105bfceaf1f011a8dd190089` |
| [main.pdf](main.pdf) | `32acbcf0d9383325c2394e643f1546bd2858f74dd31d330642dc50101fd33841` |
| [history/V1-SOURCES.tsv](history/V1-SOURCES.tsv) | `2b510bbb42431752324edbcdfbdc139a7e2658034bd1a19abd8124609f4d8ea9` |
| [history/V2-SOURCES.tsv](history/V2-SOURCES.tsv) | `88205a5fe970fa1fcc3b91ee8657ff9f13ae1577fd8df8ab2698aefbefe6dccf` |
| [history/V21-SOURCES.tsv](history/V21-SOURCES.tsv) | `01b971fb7b7d5872f8de24ed11af210527de7ffa4fdeb7cd3c046ebd1bdcbc6d` |
| [review/INPUTS.tsv](review/INPUTS.tsv) | `d292088a95bd8fca3a0beb83ebbba05e74aa6e05ced1eb753468287cf31b9f85` |

The final build contains 216 pages. Text extraction and page bounds disclosed no blank pages, unresolved reference markers or clipping. See the [research guide](RESEARCH.md) for original notes, recovered versions and missing material.
