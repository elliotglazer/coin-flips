# Full-domain prognostics and Fubini measures

Part II · 1 January 2027 · Tag `prognostics-ii-v1.3.0` · 48 pages

[Manuscript](main.pdf) · [TeX](main.tex) · [Part I](https://github.com/elliotglazer/coin-flips/tree/v1.0.0)

**Protocol_A tracked author verification.** The standard used is [edition 2, with the 16 December research handoff amendment](https://github.com/elliotglazer/protocols/blob/ed51f74964c5fcddeb6ce0c517c1c1c4937b332a/Protocol_A.md). See the [project](PROJECT.md), [inventory](INVENTORY.md), [findings](FINDINGS.md) and [cumulative handoff](RESEARCH.md).

## Scope of the check

Version 1.3.0 adds [Theorem 12.4 on pages 36–37](main.pdf#page=36) and its statement in the abstract. Assuming a Fubini measure on the well-ordered cardinal κ and no surjection from the reals onto its power set, the range of the sampled sequence has full Lebesgue outer measure. More generally the range almost surely meets all sets of any fixed real-indexed family of positive one-coordinate probability.

The author checked the assembled paper, including the two section calculations, the scope of the nonsurjection assumption, and the passage to outer measure without countable choice. See [OZ1–OZ5](INVENTORY.md) and [F26–F28](FINDINGS.md). The [working proof](research/outer-measure/range.md) and [first TeX text](research/outer-measure/first-proof.tex) accompany this edition. This addition has author verification only. The earlier reviews below concern their specified versions.

The [first public edition](https://github.com/elliotglazer/coin-flips/tree/prognostics-ii-v1.2.1/papers/ii-full-domain) remains available. The [source history](history/README.md) covers the development from the first draft through D12. Both earlier public tags are preserved. [VERSIONS.tsv](history/VERSIONS.tsv) locates each TeX input for drafts D3–D12. The [cumulative guide](RESEARCH.md) links the working proofs and reviews.

In D11, the author checked the new local proof of the comparison with Part III and all changes against D10. See [P1–P3](INVENTORY.md) and [F24–F25](FINDINGS.md). The Lean package at the repository root concerns Part I only.

The author check of [D10](history/D10/SOURCES.sha256) covers the strengthened Lemma 4.1 and all its uses, the formula for recovering a board law from its null ideal, Proposition 5.6, Lemmas 15.1–15.2, Theorem 15.3 and their statements in the introduction and abstract. See [CH1–CH2, LM1–LM4 and SP0–SP4](INVENTORY.md) and [F19–F23](FINDINGS.md). The D5 checks remain in force for unchanged proofs. Additional agent checks covered the [stationary proof](research/patterns/PATTERNS-D6-CHECK.md), [chain and LM proofs](research/patterns/LEBESGUE-D8-CHECK.md), [D9 revisions](research/patterns/LEBESGUE-D9-CHECK.md) and the [D10 quotient argument](research/patterns/PATTERNS-D10-CHECK.md). The stationary reviewer contributed the finite translation argument.

The implications are proved in ZF. The countable example assumes LM. The separate finite support construction is cited for context and its model properties are specified in LM4. The array theorem assumes a Fubini measure for each quotient as in Corollary 12.3 and one family giving injections of all ordinals below the Hartogs number into the reals. Only the comparison with Part III uses autonomous completeness. No unresolved input remains for the stated implications.

The mathematical checks are by the writing team, with the additional reviews identified in the records. This release carries no claim of formal verification, independent human refereeing or freedom from error. No sampled computation supplies a premise of the proof.

## Reproduction

Check out the tag above and run these commands in `papers/ii-full-domain/` with Python 3.10 or later. The first command needs only the standard library. The second also needs a working pdfLaTeX installation and the packages in the preamble.

```text
python -B verify.py
python -B verify.py --exact
```

[verify.py](verify.py) checks the entries in [SHA256SUMS](SHA256SUMS), copies only the top-level TeX to a temporary directory and runs pdfLaTeX with shell escape disabled. It omits PDF dates and trailer IDs, fixes the source date, and checks auxiliary-file stability and reference diagnostics. Use `--build` instead of `--exact` to report a different PDF digest without requiring identical bytes across installations. The verifier is unchanged from v1.0.0. Earlier manifest tests with a wrong digest, a repeated entry, a malformed line, a drive path and a parent-directory path were all rejected.

Two clean builds with Python 3.14 and MiKTeX-pdfTeX 4.21 (MiKTeX 25.3) reached stable references in three passes and produced identical 48-page PDFs. The following values use SHA-256.

| Object | Digest |
|---|---|
| Entry point | `10a4dcceaad3273726a274b1f4b99a158d9494df80c65951a31dccde6f6f636e` |
| D12 source list | `1d87190486cdf19c25fd33030a5d3666bd4e1cd237a4bc79697aeb4a9a66c44b` |
| Released PDF | `9e56b442f8370696ea6a9290dd0f1d03ee38c162ab342068dd196abf26127eb7` |
| Page rendering list | `01b5e26d580e484c290dff4031ac5eebe0e20118354fba596658799a0a671b19` |

All pages rendered with `pdftoppm -scale-to 1060 -png main.pdf page`. The page list contains one lowercase SHA-256 digest of the PNG bytes per page in numerical order, each followed by LF. This last digest is specific to the rendering installation. The source build, page checks and review files are separate from the mathematical arguments.
