# Paper II. Audit input inventory

The source labels used in [FINDINGS.md](FINDINGS.md) and [WORK.md](WORK.md) are fixed SHA-256 digests of the exact files read. The source collection is the 31 December 2026 snapshot. See [the local excerpts and source hashes](../research/antecedents/ORIGINS.tsv). The Paper I edition is coin-flips v1.0.0. All mathematical evaluations in the initial report are conditional on the definitions of these editions. The source locations are relative to the specified projects.

| Label | File | SHA-256 |
|---|---|---|
| I | Paper I, borel-prognostics.tex | c1b7b20c2b3e4a3a1d80c8250b211d1d4f60ad6c29085825853c0e4ad9433506 |
| I-O | Paper I, verification/ORBIT.md | a3e05f10924482456563f2cf2f3832cd87da8992c3a476bb2cb1a11bdc06d6b6 |
| I-S | Paper I, verification/SOURCES.md | f69decb6083f3a6695851166ab9260675a18bf6530f38b319068779b903dcde2 |
| S | research/orderable-images/spreadability-in-the-real-classifier-model.tex | 0586ab89a46e3a5577ed7937f9dc24492cb11ae4b86edf8cb1f01fb91ed63d20 |
| T | research/orderable-images/trichotomy-and-spreadability.tex | 74eb26968f2043b8b56214a2fd6d1ef9895c7f84a4f6f9db008a7b5e1fc2bc1c |
| R | outputs/prognostics-spreadability-2026-12-01/null-reflection-reduction.tex | 4ff22112e8f6b2675056c5dfb38cd4c0fe85ab279472b8dfb6f4a624bbc87e50 |
| D | work/spreadability-attempt-2026-12-02.txt | 198a6fe8c0ec3a9073476d5f08a18afc607b75922e8ebeef1d446fb7b30575f3 |
| P | research/prognostics-review-notes.md | 1f3a27e8eb53172846fe6de1cb4fe6c4f3b5d16d8c8b0423072a0d1445de29a9 |
| W | research/orderable-images/well-ordered-unions-and-spreadability.tex | 73cd9a01fb4022eb3dd9d91aaa35d7f87743ba838bf69d76082910a6265bdbc2 |
| N0 | Paper II first noise.tex draft | 5e56d0dba89cd1f677e49baa41245570d5e7de325fb4eebf892355dfe225dbf4 |

## Source application checks

| ID | Input and exact scope | Consumer and check |
|---|---|---|
| A-I1 | I, Definition 1.1 and Theorem 1.2, 76–129. All six axioms on coded Borel events of the countable binary cube, including supported (WI). | S 64–90 and S 201–228, T 145–182. Applied only after transporting the full law or order to a coded success sequence. The original board need not be countable for the trial argument. |
| A-I2 | I, Lemma 3.1 and the coded strong law. Coded probability statements in a real-parameter constructible universe. | S 223–224, 287–294, 715–718, 758–764. The law on a countable product is coded by the single explicitly supplied sequence of finite probabilities. Full-board event labels enter a countable factor; the labels need not themselves have codes. |
| A-I3 | I, Lemma 4.1, Proposition 4.2, Lemma 4.3, 363–435. | S 169–199, T 145–158. The algebra rules are finite and hold without any regularity. The sections are along specified balanced splittings. An unused copy of the entire index set ensures the relevant sections are balanced copies too. |
| A-I4 | I, Proposition 5.1 and Lemma 5.2, 458–578. | S 230–268 and T 184–204 use their finite-track proofs. The necessary change from permutations of bits to permutations of a whole row label is checked in [DIRECT-INPUTS.md](DIRECT-INPUTS.md). The general compression theorem can be avoided by adapting I-O. |
| A-I5 | I, Lemma 7.2, 844–940. Matching built from a finite Borel graph, independent of the invariant probability. | S 818–856 and R 272–307. Use disjoint labelled copies for two overlapping events. The free, invariant conull part and relative expansion are verified on the countable factor. Rescaling by the two labels preserves the two alternatives. A single Borel matching suffices before pulling back. |
| A-I6 | I, Lemma 7.3 and Lemmas 7.4–7.5, 941–1065. | For T 249–266 the finite-letter Bernoulli factor allows a direct variant. Use nonconstant orthonormal one-letter functions on the positive letters, their finite tensors and the regular free-group shift, as in I 949–977. The fixed-point-free involution that swaps paired rows need not belong to the expanding family. For general ergodic components use [SPECTRAL-GAP.md](SPECTRAL-GAP.md) and [DIRECT-INPUTS.md](DIRECT-INPUTS.md). |
| A-X1 | T 457–872, pair densities, star coupling and mixing. | Checked in [WORK.md](WORK.md) as a numerical implication from the required full-array substitutions. This check does not establish the latter for a general law. |
| A-X2 | S 903–938, T 882–910, D and P. | Null-reflection obstruction and strengthened inclusion embedding. Use both orders of integration on every subset, before any sampling pushforwards. |
| A-X3 | N0 1–246. | Finite entropy, sphere approximation, table averaging, product amplification, transfer to stream thresholds, sharpness and prediction. See [WORK.md](WORK.md). |

No computational experiment supplies a premise in these checks. Elementary proofs are provided in the linked notes for the nontrivial replacement inputs. The checks do not assert that an uninspected cited edition of a separate external source is correct.

## Intermediate versions and supplementary arguments

| Label | Relative source | SHA-256 |
|---|---|---|
| I-X | Paper I, verification/INDEX.md | 1d119060b4a87fe3c79220461c65940f79dda013a1411300c8d036162d45982d |
| N-H | [choice-thread-sharp-hypercontractivity-on-total-boards.md](../research/antecedents/choice-thread-sharp-hypercontractivity-on-total-boards.md) | bb2ef1dd150fc2caa064f0b7cdb8e00cd6eb3faba14fac818523b5b3ae4cc543 |
| M0 | Paper II, main.tex, preliminary abstract and input list | af3fa3dc1f2fa040dd107a73553ffc836ecaeac1c899b789b89741f195cc48b9 |
| Q0 | Paper II, statements.tex through line 190 | b955f0ab837f411f3ff59514c3f4e274f00469d4eb8dffa31e86e9c9ca893630 |
| H0 | Paper II, history/finite-orbit-and-gap.md | 3703dc51cea650381de555ccb40c533b322d2f97c19ed733f899b6a3d04f6592 |
| T0 | Paper II, trials.tex through line 239 | 8169d4c9189c2661fdc81f8b6edf19ec22a8888971cab86fcaf214e7d204333e |

N0 is preserved in the contributor's history as noise-v1.tex. The two-exponent argument in N0 extends the equal-exponent argument of N-H. H0 uses a different quota and the same subgroup method as the independent notes. The condition on marker cylinders in the matching proof also follows from [MARKERS.md](MARKERS.md). The trial proof has the further corollaries in [COMMUTATION.md](COMMUTATION.md). These are mathematical notes and need not be read as additional claims of the article.

## Assembled versions and source applications

The [assembled review](ASSEMBLED.md) applies to all ten TeX sources in each of the paper's D0 and D1 snapshots. Each row below binds them by the SHA-256 of the manifest itself, whose per-file entries were checked. The file names are relative to the paper directory. The later single-file application check is kept distinct.

| ID | Input | Hash |
|---|---|---|
| D0-all | history/D0/SHA256SUMS | 8334e891c238140be2819257a4871c98d3730c0450bf0d624d825d509bcc312c |
| D1-all | history/D1/SHA256SUMS | c5e7246f16f2419feb699208e656cf288e014f029d80b9f0c2ec86a64bc64b29 |
| ST2 | streams.tex, expanded proof of the coded calculus after D1 | fc62f678086420b6b7c33efb75d60e76a847840fdce38b8cbec3bc4f874e0fdd |
| L1 | applications-v1.tex, explicitly verified prefix of D0 applications.tex | 0b522aeb89e927a4d482fbed2c407574303e6a954673a825ccf72388f98dd200 |
| L2 | applications-v2.tex, byte-identical to D0 applications.tex | e52f8e49d01a8ffcff04d62324b9102c3113e3ff7b6b0d56bfed4fd2975a323d |

| Check | Consumer and source | Detailed record |
|---|---|---|
| II-V1 | Theorem 1.3. Paper I Definition 1.1, Lemma 3.1 and Theorem 1.2 on the success sequence. Full-domain trial countable additivity, matched conditional masses, cuts and representation. | [Balanced comparisons](BALANCED.md), [gap](SPECTRAL-GAP.md), [markers](MARKERS.md), [D1 changes](ASSEMBLED.md) |
| II-V2 | Theorem 1.4 and commutation. Bernoulli coding, finite word automorphisms, full transfer by Borel samplers and both bias transformations. | [Stream arguments](REFLECTION-STREAMS.md), [commutation](COMMUTATION.md), [expanded coding](ASSEMBLED.md) |
| II-V3 | Theorem 1.5. Reflection, the stronger inclusion obstruction, affine action, stream transfer, coupled permutation proof and exact full-array substitutions. | [Reflection](REFLECTION-STREAMS.md), [obstruction and numerical checks](WORK.md), [couplings](COLUMNS-OBSERVATIONS.md), [D1 review](ASSEMBLED.md) |
| II-V4 | Section 7. Triangular permutations and empirical coupling for observation words in the stated partially ordered arrays. | [Observations, O1–O2](COLUMNS-OBSERVATIONS.md) |
| II-V5 | Section 8. Entropy proof and sharpness for every prescribed exponent pair, noise and prediction. | [Noise N0](WORK.md) |
| II-V6 | Sections 9–12. Successive integration, self-commutation, prediction, independent extensions, dichotomy and cardinal implications. | [Application checks](APPLICATIONS.md), [cardinality proof](CARDINAL-ZF.md) |
| II-H1 | Theorem 12.1, attribution. [Glazer, arXiv:2211.10474v1, §4 Lemma 1 and §5 Proposition 2](https://arxiv.org/pdf/2211.10474v1), historical preprint read at pp. 4–5. | [Application check L7](APPLICATIONS.md). The recursion and its lifted version used here have direct proofs. |

The additional arguments in [DIRECT-INPUTS.md](DIRECT-INPUTS.md) concern alternate routes for earlier texts. The final proof of conditional matching uses the invariant projection directly. None of the unpublished precursors is used as a black-box mathematical premise.

## Final source comparison

The later assembly consists of the D1-all sources with two changes only. ST2 replaces streams.tex. The repaired statements.tex has SHA-256 96c0f255aa259638668fffd18a5440125356bc654e3426f608a83acdaa1ce70a. See [FINDINGS.md](FINDINGS.md), A3, for the recheck. Forming a sorted list by file name of the ten TeX source hashes, each followed by two spaces, the base file name and LF, gives manifest SHA-256 13d6b7c0d30562cec73a3c2e959446df527c8f0b15e11a80e74c795a44131fe2. This review applies to that mathematical text. The source and findings histories are indexed in [HISTORY.md](HISTORY.md).
