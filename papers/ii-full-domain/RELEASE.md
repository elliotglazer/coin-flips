# Full-domain prognostics and Fubini measures

Part II · 1 January 2027 · Tag `prognostics-ii-v1.4.0` · 49 pages

[Manuscript](main.pdf) · [TeX](main.tex) · [Part I](https://github.com/elliotglazer/coin-flips/tree/v1.0.0)

**Protocol_A tracked author verification.** The standard used is [edition 2, with the 16 December research handoff amendment](https://github.com/elliotglazer/protocols/blob/ed51f74964c5fcddeb6ce0c517c1c1c4937b332a/Protocol_A.md). See the [project](PROJECT.md), [inventory](INVENTORY.md), [findings](FINDINGS.md) and [cumulative handoff](RESEARCH.md).

## Scope of the check

Version 1.4.0 adds [Lemma 12.5, Theorem 12.6 and Corollary 12.7 on pages 37–38](main.pdf#page=37). Suppose an infinite well-ordered cardinal embeds in the reals and the reals do not map onto its power set. For a fair Fubini measure on the real positions, almost every subset of the square has measure one half in every vertical and every horizontal section, using the induced length law. The proof gives simultaneous product integrals for whole-section tests.

The author checked the final TeX, the earlier inputs used by the new proof, its consequences and the revised introduction and abstract. See [SQ1–SQ5](INVENTORY.md), [F29–F31](FINDINGS.md) and the [cumulative handoff](RESEARCH.md). An additional [agent check](research/sections/ROW-AVERAGING-CHECK.md) covered the mathematical argument before final typesetting. No new external theorem or computation is required. The scope of the [previous edition](https://github.com/elliotglazer/coin-flips/tree/prognostics-ii-v1.3.0/papers/ii-full-domain) and the earlier checks is recorded below.

Version 1.3.0 added [Theorem 12.4 on pages 36–37](main.pdf#page=36) and its statement in the abstract. Assuming a Fubini measure on the well-ordered cardinal κ and no surjection from the reals onto its power set, the range of the sampled sequence has full Lebesgue outer measure. More generally the range almost surely meets all sets of any fixed real-indexed family of positive one-coordinate probability.

The author checked the assembled paper, including the two section calculations, the scope of the nonsurjection assumption, and the passage to outer measure without countable choice. See [OZ1–OZ5](INVENTORY.md) and [F26–F28](FINDINGS.md). The [working proof](research/outer-measure/range.md) and [first TeX text](research/outer-measure/first-proof.tex) accompany this edition. This addition has author verification only. The earlier reviews below concern their specified versions.

The [first public edition](https://github.com/elliotglazer/coin-flips/tree/prognostics-ii-v1.2.1/papers/ii-full-domain) remains available. The [source history](history/README.md) covers the development from the first draft through D13. All earlier public tags are preserved. [VERSIONS.tsv](history/VERSIONS.tsv) locates each TeX input for drafts D3–D13. The [cumulative guide](RESEARCH.md) links the working proofs and reviews.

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

Two clean builds with Python 3.14 and MiKTeX-pdfTeX 4.21 (MiKTeX 25.3) reached stable references in three passes and produced identical 49-page PDFs. The following values use SHA-256.

| Object | Digest |
|---|---|
| Entry point | `20b57cb9aa74818680f9825dd92fec65aa6526e158f8b0af421e03c9119fdefb` |
| D13 source list | `55c0fa92c9e8b35c6bb0c9bddac39d4f5d7f373a6471c736c83ba54e94074109` |
| Released PDF | `184bf6a314ca89d21f9f88c480b7970fb8240aa46d9ba2ab0d8fe3ac3e47f7e9` |
| Page rendering list | `b30bd090d2ec2de387ca20423a2927b40bd47a40f2b49e73c07ed25b677ee3a2` |

All pages rendered with `pdftoppm -scale-to 1060 -png main.pdf page`. The page list contains one lowercase SHA-256 digest of the PNG bytes per page in numerical order, each followed by LF. This last digest is specific to the rendering installation. The source build, page checks and review files are separate from the mathematical arguments.
