# Paper IV. Ground probabilities and consistency strength

This review supplements [ASSEMBLY.md](ASSEMBLY.md) and [DELTA.md](DELTA.md). The earlier bounded-density lemma is my contribution. Here it is used in the choice ground.

| File or state | Lines | SHA-256 |
| --- | --- | --- |
| ground.tex, first | 155 | ed0204271702d84100caeedb07311b1f3c11583c4b6343c9b9b81c718b3b8c99 |
| ground.tex, second | 155 | 591e1abbca39cfc4c572317cd351f7d4dd8b0aa96a548879efbe7164894336db |
| ground.tex, third | 191 | b84e1a4f0cb1d634291c35c045982fc7aa5668b9712a607ae92a2c5b25e94bf6 |
| ground.tex, fourth | 192 | 46a4dedc7d3886991c0da673c543b2d7cde50d8902253a24fa130f38f001fb02 |
| consequences.tex, first insertion | 1814 | 14e2f25f3b21ff7c0defbede1b0722379eb984ec145059347d7a861aa4115625 |
| consequences.tex, clarified sections | 1815 | c18595c9e2ffada1f7897047f13c50146ec7b939bff30c31812db935a0e6deb6 |
| intro.tex, scheme | 186 | 4a1cfd51a611ee1bec78da92a1505d27ebbedbd3ab80bf6c5800e3eb55a949d6 |
| intro.tex, fixed fragment | 188 | 4186d485a2fc3c9f1c3c2d406f02338d3b97fb96a5d9dc1e1445a50fab1e6f61 |
| Paper III applications.tex | 1490 | 55037f043d41942bb2c3cd37f308e9ffbb245e297386e02b209062f06499bd2c |

IV-F12. In the first version the tuple for an old subset was called constant. Except for the empty and whole sets, only the individual coordinates are constant random variables. The later versions describe the zero and one entries correctly. Resolved. The third version replaces the scheme-only converse with an inner-model argument for each indicated fixed fragment. The fourth specifies the convention on probabilities throughout the subsection and identifies the common support. Line numbers below refer to this fourth version.

## IV-R49. Lifting and descent, lines 1–72

The convention at model.tex 141 includes strict positivity. For descent, a positive Boolean value \(c\) forcing the law suffices. Take the cuts of the value on each ground subset there and of zero off \(c\). For an old disjoint sequence the partial sums converge on \(c\), remain bounded by one and integrate to the mass of the union in the limit. Divide by \(m(c)>0\). There is no need for a single witness name below the top condition.

For lifting, all functions \(i\mapsto m(b\wedge a_i)\) are measurable for the ground law on the whole power set. For disjoint \(b\)'s their finite sums are bounded by one. Thus \(L_a\) is countably additive and dominated by \(m\). The density gives a unique Boolean cut at each rational. If the tuples agree on \(c\), a positive part below \(c\) on which one density exceeds the other by a positive rational would contradict equality of the integrals over that part. Testing on images of Boolean elements gives equivariance since the group preserves \(m\).

The group fixes the old indices as check names. Normality preserves the collection of supported tuples, so the whole graph is supported. Each subset name is represented locally by its membership values as in model.tex 1019–1026. For an old set \(A\), \(L_a(b)=\nu(A)m(b)\). Each name for an element of the old set agrees locally with a check name, which gives all singleton tests.

At lines 56–59 take the values of the formulas asserting membership of \(\check i\) in the \(\check n\)-th value of one sequence name. Its support works for every value by equivariance. One does not intersect countably many independently chosen supports. Even if \(c\) is unsupported, the tuple of joins in the proof is supported. Testing on all \(b\le c\) bounds the partial sums by the union density on \(c\). Bounded convergence there and the same positive-discrepancy test prove equality to the limit. This handles new sequences without a symmetric maximum principle.

## IV-R50. The two changes of ground, lines 74–114

Paper III applications.tex 924–940, Theorem 21.3(2), applies to \(T\) via the singleton cover, with no self-commutation assumption on the second law. The classifier has autonomous completeness and centrality of \(\tau\). The corresponding conclusion for the prescribed \(v\) uses those same two facts.

For \(\kappa=(2^{\aleph_0})^V\), every ordinal below \((\kappa^+)^V\) injects into \(\kappa\) by a ground map. A point-null law on that ordinal gives one on \(\kappa\), itself below that bound. By IV-R49 the obstruction is precisely the ground one. Push the law in the classifier forward by the old enumeration of the ground reals. Its mass is carried by a well-ordered union of null singletons. On the first positive initial union compare the orders of integration of the strict order relation. One order gives zero and the other the square of the positive mass. This also excludes a pushforward of the board law, since a pushforward of a self-commuting law is self-commuting by pulling back both arguments of a test.

Start instead with any ordinal \(\gamma\) carrying such a law in a choice model. In the fair-bit algebra each pair of different rows agrees up to length \(n\) with probability \(2^{-n}\). Complete equality has Boolean value zero. The arbitrary join of these zero elements is zero, with no uncountable additivity assumption. The full extension contains an injection of \(\gamma\) into its reals and, by IV-R49, a law on all its subsets of \(\gamma\). Push forward and transport by a well-ordering of those reals to the new continuum cardinal. This full extension satisfies Choice. Use it directly as the ground for the symmetric classifier and apply IV-R49 again. There is no intervening optional collapse to CH. The least obstruction is weakly inaccessible by the preceding corollary, so the optional specification \(\Theta=\omega_2\) in the unaugmented consistency theorem cannot be added here.

## IV-R51. The fixed fragment and the inner model, lines 116–175

The forward construction uses presentations.tex 117–132 and the finite-proof interpretation at 317–323. This covers the external scheme. For the lower bound take any fragment containing the one at presentations.tex 275–291. The statements at consequences.tex 1616–1620 apply to the prescribed marginal. Failure of self-commutation implies failure of sampling, and lines 544–565 give a point-null law \(q\) on an ordinal below \(\Theta\). The argument requires no extra fragment depending on a hypothetical inconsistency proof.

In ambient ZF, allow the fixed parameter \(q\) in the level definitions. The least codes are well-ordered on any set by first minimizing the level and then the remaining finite data. Level definitions become ambient definitions with ordinal parameters via satisfaction of a set structure. For the converse take the least witness rank for each true existential instance on a tuple at the current level, for the finitely many subformulas needed. Bound these ordinals by Replacement and increase the rank strictly. Iterating this definable operation gives a reflecting limit level by formula induction, with no simultaneous choice of witnesses.

The hereditary part \(N\) includes all ordinals. For a set of elements of \(N\) defined from \(q\), ordinals and finitely many \(N\)-parameters, substitute their ambient definitions and reflect. The set is definable and all its descendants are already in the definable class. This gives the relative power set, Separation and Replacement after relativization, and the restrictions of the least-code ordering. Thus \(N\) is a ZFC inner model. The parameter \(q\) itself need not belong to \(N\). For an internal subset of the ordinal the rational cut of its mass is a definable set of rationals in \(N\), hence also in \(N\). The graph of these pairs is again definable with the one parameter and the ordinal, and has all its members in \(N\). Nonnegative sums agree by comparing finite partial sums to rational bounds. The restriction works on the whole internal power set.

## IV-R52. Stronger grounds and different counterexamples

For lines 178–192, take the graph of the offending law as the distinguished predicate. A countable disjoint sequence is coded by one board, as is any subset of \(T^2\). The dyadic tests of the iterated integrals use only the lower sorts, as in consequences.tex 1757–1768. A full-ZFC presentation sees the failure by elementarity. Its four name domains exhaust the corresponding internal sorts by presentations.tex 140–149. Descent supplies the law in the presenting choice ground. Apply the lift once more to the full generic extension before transporting along the inclusion of old reals in the new reals. This extension is countable by evaluation of the countable set of names. The prescribed real is present because the embedding fixes the integers and hence each real in its domain. This gives the stated necessary condition. The fixed-fragment equiconsistency result does not settle the strength for full ZFC presentations.

The marked involution at marked.tex 34–44 has a different base and conclusion. The old unary construction over a choice ground and subsequent countably closed forcing over the choiceless model give the stated relative consistency from ZF, using passage to the constructible universe. The second forcing is outside the lifting criterion. The unchanged stream law and native calculation at 2128–2175 give the exceptional event and involution, and 3571–3582 exclude the indicated strong coin-flipping fragments. Separately, the contrasting symmetric construction at counterexample.tex 69–113 and 1475–1514 permits the indicated lengths of dependent choice over an arbitrary choice ground but admits no translation-invariant board probability. Neither construction gives the counterexample under strong coin flipping used in IV-R51.

The revised introduction states the fixed-fragment and scheme conclusions and specifies the orientation and indexing for adaptive predictions. The change at consequences.tex 661–662 specifies the section with the second argument fixed. I found no open proof input in the new criterion or the strengthened finite-fragment consequence. This is a mathematical review of the identified texts.
