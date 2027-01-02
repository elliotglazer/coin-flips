# Part II · Prognostics, Fubini measures and coin-flipping theory

Part II · 2 January 2027 · 75 pages · Public version 2.0.0 · `prognostics-ii-v2.0.0`

[Manuscript](main.pdf) · [TeX](main.tex) · [Scope](PROJECT.md) · [Verification](INVENTORY.md) · [Findings](FINDINGS.md) · [Research](RESEARCH.md) · [Source history](WORK.md) · [Release](RELEASE.md)

**Protocol_A tracked author verification**, under [edition 2 with the research handoff amendment](https://github.com/elliotglazer/protocols/blob/ed51f74964c5fcddeb6ce0c517c1c1c4937b332a/Protocol_A.md). **Public edition.** [`elliotglazer/coin-flips`](https://github.com/elliotglazer/coin-flips/tree/prognostics-ii-v2.0.0/papers/ii-full-domain) at tag `prognostics-ii-v2.0.0`.

The random model, games, size bound, three internal presentations, coherent systems and simulation theorems make this a new edition. The application chapters and appendices follow them.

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

| Artifact | SHA-256 |
| --- | --- |
| [main.tex](main.tex) | `6da30d3e08c9d677d2c4fab859b034c14af4eb472217451f9ef05c658a61e8be` |
| [main.pdf](main.pdf) | `0067bdb3762b615a0c7354acf00ec174675657b93eb95f9375a649b7ee3ee187` |
| [history/V1-SOURCES.tsv](history/V1-SOURCES.tsv) | `47334fd327840bf417a646f9a204fba24756d0aa3205c8f91e4198a323fa165a` |
| [history/V2-SOURCES.tsv](history/V2-SOURCES.tsv) | `321233b9b7acbf7de8ea93d9c4cfc40f5cec34f30bf6457ab4a402638b7022bd` |
| [review/INPUTS.tsv](review/INPUTS.tsv) | `1477c9a446e2cade4f9d21c43b2f6ec3ab2d9170066c9eb8a384aa7dfbe9adc0` |

The final build contains 75 pages. Text extraction and page bounds disclosed no blank pages, unresolved reference markers or clipping. See the [research guide](RESEARCH.md) for original notes, recovered versions and missing material.

The earlier [1.4.0 release](https://github.com/elliotglazer/coin-flips/tree/prognostics-ii-v1.4.0/papers/ii-full-domain) and preceding tags remain unchanged.
