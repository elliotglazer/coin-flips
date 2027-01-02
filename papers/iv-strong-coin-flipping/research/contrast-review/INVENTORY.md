# Independent review of Paper IV's counterexample appendix

1 January 2027. The [proof checks](WORK.md) cover the C2 TeX argument and the specific inputs listed below. The [findings](FINDINGS.md) distinguish the reviewed claims from optional strengthenings. No part of the proof rests on a numerical experiment or computation.

## Versions checked

| ID | Source and scope | SHA-256 |
|---|---|---|
| D | Earlier project source, research/orderable-images/permutation-invariance-does-not-imply-spreadability.tex in the shared source inventory. Context, including the former weaker obstruction at lines 1482–1528. | e604cc8c275e1b3d790295d21fcf27609bc71839b95741599485a18e26d908c2 |
| C1 | counterexample-v1.tex. Differences against C2. | e119a0de12235e3c50c882bcd345650e50f7ec9c4e3add5f1a7da9f7773e6875 |
| C2 | counterexample-v2.tex, identical to the assembled counterexample.tex. Lines 1–1624. | 44b69208887bd1858a1761560c8c9e4c8c9e01ef30b8e9bb211e7a8b581352b5 |
| M | model.tex 71–139 and 997–1033. Probability completion, forcing and symmetric names. | af3db9ac28a93a7e692ae59e0faacc69f62560c10d41c1000a9c36263e73066a |
| B | measure.tex 1–58. Bounded densities on complete subalgebras. | b56faa1ea9ebe8a4781772b57f1e9229bad8a613da423ede3ff1a34303672a46 |
| P | consequences.tex 707–731. Scope of the comparison with the separate positive theorem. | b3bb53a097d2b438d6ad66c60e84507d2c8a142ed69ac585747dce7339ecc426 |
| I | intro.tex 157–164. Description of the appendix checked against C2. | 56cebafae130d96f95bfe0270ad0867b4bb20bbe8283a9bab68e4d2296d323ae |
| II | Paper II D2, manifest of the ten TeX sources. Matched definitions, quantifiers and criterion. | 13d6b7c0d30562cec73a3c2e959446df527c8f0b15e11a80e74c795a44131fe2 |
| I-B | Paper I v1.0.0, borel-prognostics.tex. Countable coded-Borel restriction in the introductory comparison. | c1b7b20c2b3e4a3a1d80c8250b211d1d4f60ad6c29085825853c0e4ad9433506 |

## Dependency checks

| ID in WORK.md | Consumer in C2 | Inputs and check |
|---|---|---|
| IV-C01 | 137–276, later uses of the common-representative and pure-frame lemmas | M and B with physical slots $\kappa^+$. Conditional probabilities exist on every complete subalgebra. The finite grid controls common prefixes, then identical Boolean parts justify all remaining bit equalities. |
| IV-C02 | 278–465, throughout the forced comparison | IV-C01, M, J1–J4 below. Local coloring extension, $\kappa$-length closure, complete algebra in the intermediate model, diagonal automorphisms, hereditary symmetry and short sequences with prescribed member labels. |
| IV-C03 | 467–739 | IV-C01–02 and B. Projections of forcing decisions, local recovery by substitution, all-table invariance, lifting over independent coordinates, and conditioning with remembered observations. |
| IV-C04 | 741–934 | IV-C03. Strict failures persist even against alternative names. For supported weak independence the conclusion is a disjunction on Boolean parts. For conglomerability a single arbitrary remaining test is handled after conditioning. |
| IV-C05 | 935–1107 | IV-C01–04. Compatible pasted ordinary tests identify color parameters equal only on a part. Dyadic integration gives the section formulas. Balanced comparisons and the power-set embedding follow on all internal events. |
| IV-C06 | 1109–1370 | IV-C03–05. Test after arbitrary section, finite guessing for the first relation, private generator algebra for the second, strict finite chain and the difference between a section and a lift. |
| IV-C07 | 1372–1514 | IV-C05. Finite-coordinate approximation under the ordinary probes, projection to arbitrary marginals, ground subsequences and impossibility of a total translation-invariant probability on real positions. |
| IV-C08 | 1516–1624 | IV-C01–07 applied to each table with a fixed zero rule on the other tables. The cardinal conclusions use the bound on readings and the fresh-stream coloring extension. |

The order on the full board satisfies exactly the six axioms used in Paper II, including supported weak independence and the original comparison on sections. Every infinite well-ordered cardinal here admits the required countable splitting. Restriction to the countable coded-Borel events preserves the axioms because Borel sections and permutation inverse images have codes, so the characterization in Paper I applies there. The failure of spreadability under translation symmetry implies failure of trichotomy by Paper II. The appendix also constructs incomparable pairs directly. The hypothesis of P is a Fubini measure on real positions with autonomous completeness. C2 excludes even a translation-invariant total probability on those positions, so the conclusions are consistent with P. No use of that positive theorem enters the forcing proof.

## The forcing input

I compared the shared reference against the indexed printed page text of Thomas Jech, [*Set Theory*, Third Millennium Edition](https://link.springer.com/book/10.1007/3-540-44761-X), Springer 2003, [corrected fourth printing, 2006](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/front-matter.pdf#page=3), ISBN 978-3-540-44085-7. The direct chapter URL did not open separately. The page-indexed copies exposed the statements and relevant proof steps. No later applicable correction was identified.

* **J1.** [Lemmas 14.18–14.19, p. 211](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/14-forcing.pdf#page=11) supply disjoint mixing and fullness in the complete Boolean model. The choice ground handles the witness and antichain selections. For membership in a symmetric set only local witnesses are needed.
* **J2.** [Lemma 14.23 and Theorem 14.24, p. 212](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/14-forcing.pdf#page=12) cover ordinal names by ground ordinal values and give ZFC in the full Boolean model. The product poset has the exhibited regular-open completion.
* **J3.** [Theorem 14.29, p. 216](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/14-forcing.pdf#page=16) and [Corollary 14.30 and Lemma 14.31(i), p. 217](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/14-forcing.pdf#page=17) justify interpretation by a generic ultrafilter, full ZFC and preservation of ordinals for the full extension. The symmetric part uses the separate restricted-quantifier proof in M.
* **J4.** [Theorem 14.34, p. 220](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/14-forcing.pdf#page=20) gives cardinal and cofinality preservation by the countable chain condition. Only the second forcing requires this hypothesis. In the possible-values argument the union is over the smaller domain ordinal, regardless of the larger subscript displayed in the indexed proof. See IV-C02.

## Assembly follow-up

The same description of C2 in intro.tex moved to lines 164–171 at SHA-256 69720a7c65968a36301bd7398ec34707608fff6fec411bcdf093a39c8507ae1e. I checked that passage again. The appendix statements and their scope are unchanged. The first 6754 bytes of this inventory retain the previous state, SHA-256 3b9d5b6ff7a1acf09c9f6b7235f4299c70d4eb803bd9a1bfc1d207ed528319b0. The retained earlier sections of WORK.md indexed in [FINDINGS.md](FINDINGS.md) end after 10599, 18663 and 27499 bytes respectively.
