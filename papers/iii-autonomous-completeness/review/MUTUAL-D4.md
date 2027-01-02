# Paper III, mutual randomness and natural density

**Verdict.** The corollary to Lemma 17.1 passes on the D4 and D5 sources. D4's introductory summary leaves AuC implicit before the standing convention takes effect. D5 corrects that sole scope issue by adding AuC at line 189. No further correction identified.

## Source identification

The following SHA-256 values refer to the paper directory. Both source lists match when D4 uses the archived main file.

| File | SHA-256 |
| --- | --- |
| history/D4/SOURCES.sha256 | `7bc09c1a7e5b481a650615ffa0cfb04701619aec2d92c23ffacce44cc6cc35b9` |
| history/D5/SOURCES.sha256 | `dfb0cc4200b5f22e629b71cb4dab321f3dd83a19adff626fb9bfaf9821b663c3` |
| history/D4/main.tex | `c012c7da278539dc8776847e6806bb695e15a6153cb5727a0874dc5299e0aa97` |
| main.tex (D5) | `1470937150d247302de4e654faa8a88273e7ae8874108e6420c9a784cb78d95a` |
| applications.tex (both) | `c5be6aebe0a7666f37befb0d400922e3598b843a2400ca9b4423cdbe620b57df` |
| bias.tex (both, inventory only) | `11ca4a9e7138c51ea3f5eed470cd3d9cf1c3bc6efd370db4a5f3df0b7a5b7b58` |

## Checks

Scope covers applications.tex 103–201 and main.tex 93–111, 188–193 and 207–276. It uses the assumed fair full-domain Fubini law and AuC in ambient ZF.

1. A single fixed inner model of ZFC supplies a **set** of real test codes. Its internal well-order comes with an ordinal isomorphism in that model, hence is an ambient well-order. Equivalently the assertion in ZF can take any one well-orderable set of codes as parameter. There is no union over inner models. The example using the constructible universe relative to a realized row correctly disproves interchanging these quantifiers.
2. The product-cylinder bounds are finite rational comparisons. Ambient evaluation of each list still obeys its bound by continuity from below. Conversely each failed test gives a coded null Borel set in the inner model. The reverse inclusion uses outer regularity there and the well-founded rank of a tree projecting the Borel difference. Any ambient counterexample would yield a descending ordinal sequence. No choice of covers in ambient ZF is needed.
3. The first-index comparison in main.tex 260–273 applies to the union over those codes on the sampled finite product. Lemma 17.1 then applies to this one null relation. The cylinder separations use explicit finite words, the induction only needs reversed full integration and AuC on the last disjoint family, and the countable intersection over arities is specified. The marginal argument identifies the resulting array with the raw board on every event.
4. For one word, disjoint columns give variance at most \(1/(4N)\) for the empirical frequency. At positive square lengths the Chebyshev bounds have explicit summable tails, so each positive rational threshold yields a test in \(L\). For lengths between consecutive squares, bounding the count by the two endpoint counts and using the ratio of the squares gives the claimed limit. The intersection and the two-word symmetric difference follow. These density assertions need no inner-model parameter.
