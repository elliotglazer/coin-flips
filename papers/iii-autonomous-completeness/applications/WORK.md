# Part III working mathematics

These are research notes for the applications of autonomous completeness. All arguments take place in ZF on the full power set of the binary cube on Cantor space, with the Fubini measure and, where indicated, autonomous completeness. Write \(T=2^\omega\), \(X=2^T\). The source paths below are relative to the project repository in the shared source inventory. The new arguments here are independent of the forcing constructions.

## Finite tuples and a random subgroup

The independent-copy argument in the finite-changes manuscript (source S01), lines 130–203, proves the collision bound by separating two indices with basic cylinders. There is a useful extension to any given null relation on distinct finite tuples of draws. It requires no regularity of the relation. For prescribed disjoint cylinders, separate the last cylinder, apply induction to the sections of measure zero in the other cylinders and integrate. Now all samples in the last cylinder avoid the exceptional set by autonomous completeness. Countably many choices of the separating cylinders suffice. In particular it is unnecessary, and generally wrong, to declare the tuple events autonomous merely because the indices in each tuple are distinct.

Let \(H(z)\le X\) be arbitrary. Take a copy \(z_i\) of the full field for each real \(i\) and put \(L=\sum_{i\in T}H(z_i)\), with algebraic sums throughout. Define the deterministic subgroup
\[
 B=\{a\in X:\exists n\geq 1\quad
         \Pr[a\in H(z_1)+\cdots+H(z_n)]>0\}.
\]
Closure follows by concatenating two independent finite samples. Each prescribed \(a\notin B\) is absent from \(L\) almost surely by the tuple argument. Each prescribed \(a\in B\) is hit almost surely on a fixed countable subsequence by repeating successful blocks. Thus \(L\) and even its countable analogue agree with \(B\) in measure, by integrating in \(a\).

If \(B\) is null this proves nullity of \(L\) and the finite-change theorem also gives nullity after all finite flips. Equality modulo null sets does not identify the subgroups pointwise in this case. If \(B\) has positive measure then an additive subgroup agreeing with \(B\) modulo null sets equals \(B\) exactly. Indeed the intersection has positive measure and a translate in either difference would have that same measure. The countable sequence of increasing finite sums reaches \(B\) already at a finite stage. As soon as one finite sum has positive measure, it has finite index, and hence admits only finitely many strict enlargements. This argument avoids choosing a coset hit on each exceptional sample. It also gives a geometric upper bound for the tail of the first generating time by repetitions of a fixed finite successful block.

## Pointwise invariance under the unused directions

For a map \(q:X\to A\) into an abelian group, suppose all differences of order \(d+1\) vanish everywhere. A nonzero map of this kind is nonzero with probability at least \(2^{-d}\). For \(d=0\) it is constant. For the step, find a nonzero first difference unless the map is constant, use induction and bound the probability of a nonzero difference by twice that for \(q\). Thus for a polynomial observation every almost-sure period is a pointwise period. It actually suffices for each first difference to be a polynomial of some finite degree, with no uniform bound over directions.

This upgrade is essential. An almost-sure period for each fixed singleton flip does not provide a single conull set of invariance under all flips. In particular one cannot apply the cardinal bound for active indices directly to a null event and conclude robustness.

## Simultaneous testing of sampled subsets

The retention argument in Bernstein samples (source S03), lines 151–200 and 366–432, works for a thoroughly arbitrary test on a sampled small set of coordinates. Here small means having no surjection onto \(T\). Let \(B_j(z)\) be such a set for each parameter \(z\), with every coordinate included with probability zero. Take a separate field \(z_{jm}\) for each pair of a real index and a trial number. A given trial set almost surely misses the union of all other trial sets, by freezing the one set, using autonomous completeness in the remaining fields for each point of it, and using the small-union theorem. Keep a row when all its trials survive. Every given row is retained almost surely, which does not claim simultaneous retention.

For fixed draws and retained rows, the tests on a fresh table, centered by the separate expectation of each test in the table, have variance of the first \(2^k\) sample mean at most \(2^{-k}\). Sum the error probabilities over \(k\) and apply autonomous completeness to all retained rows. The conditional expectations converge in the same averages to their target by the identical estimate applied on the parameter fields. If a fixed table violates the integral formula on even one row, the independent parameter draws detect that row almost surely. This proves the simultaneous assertion by Fubini.

An extension allows an additional parameter \(h(x)\) from the table, where \(h\) is an observable to which the influence theorem applies. Make real-indexed rows of copies of the entire experiment. Delete intersections between different outer rows and use influence and symmetry to show that the surviving part of the designated experiment is inactive for \(h\). In the centered argument first condition on the exterior of this part. Then \(h\) is almost surely constant on the remaining fillings. On reversing the order of integration \(h\) is fixed with the table, which also suffices for all averages of the parameter trials. The addresses must still be specified from the parameter fields before freezing the exterior. Allowing arbitrary dependence of the addresses on \(h\) would invalidate that step.

## A stronger commutation theorem

The argument of source S07 reaches real images by pushing an acyclic relation down across a surjection, then uses self-Fubini for a well-ordered reduction. The larger domain can be reached before any such reduction. Suppose \(S=\bigcup_{t\in T}S_t\), each \(S_t\) small. The cover need not be a partition. An image of any subset of an ordinal times \(T\) has this form by fixing the real argument.

Suppose \(N_s\subseteq X\) is null for each \(s\) and \(\nu\{s:x\in N_s\}>0\) on a positive set of \(x\). Read countably many independent \(z_n\) from one fresh field \(z\). Put \(B(z)=\{s:\exists n\ z_n\in N_s\}\). Some fixed \(\delta>0\) satisfies \(\nu(B(z))\ge\delta\) almost surely, by repetition. For each \(i\), the test \(B(z)\cap S_i\ne\varnothing\) is null by small-union completeness, regardless of \(\nu\).

On an array of fields \(g_t\) consider arrows \(t\to i\) when \(B(g_t)\cap S_i\ne\varnothing\). Sources S07 and S08 give the idea of ruling out cycles. In the present version the labels on the two ends denote respectively a sampling row and a whole piece of the cover. Almost surely there are no directed cycles, and every row has mass at least \(\delta\). Use
\[
                 R_s=\bigcup_{t:\ s\in S_t} B(g_t).
\]
Each of these unions has mass at least \(\delta\). A cycle of the relation \(s\to u\) when \(u\in R_s\) would give a closed directed walk of row labels by choosing just finitely many witnesses, one per edge. A closed directed walk would contain a cycle. Overlaps among the pieces create no difficulty. If \(\nu\) is self-Fubini, a sample of \(n\) points must contain a sink, but the expected number of sinks is bounded by \(n(1-\delta)^{n-1}\). Here self-Fubini is used precisely to move the tested position to the outer integral.

If instead \(\nu\) commutes with one diffuse sampled law on \(T\), singleton certificates give almost surely a null set of successful row labels for every piece, with respect to that law. Thus any fixed witness array contradicts the two orders on the relation \(s\in B(g_t)\). These arguments establish the required null-section implication, and one sequence of ordinary dyadic averages then proves equality of the integrals. No assumption about a family of measures on the cover pieces or a choice of a label representing each point is needed.

## From one independent extension to a full family

Source S06 already contains the finite-tuple observation in the first note above. The new random-subgroup application uses it on the test of membership of one fixed point. It also transfers single-field independence lemmas to all finite tuples. The assumption of one fixed test cannot be dropped. The stream of a first field always equals some second label even though the probability is zero for any fixed pair.

For the Boolean argument in S10, the original proof of countable support for a regular open subset made countably many choices of approximating finite cylinder families. The finite bound in Part II's approach removes this. For a given size bound \(n\), choose just one union of positive cylinders of weight within strictly less than \(2^{-n}\) of the supremum of finite weights. Its finite domains must include every coordinate witnessed by an opposite pair of size at most \(n\), since a missing coordinate would admit the positive member disjoint from the whole union. Hence the intrinsically defined set of witnesses at each bound is finite. The countable union of these sets is small by the small-union theorem. One extra finite set, the intersection of the domains of all bad patterns, accounts for coordinates that cannot be omitted. This is enough for the translation calculation without choosing representatives across all labels.

The application to signed measures uses S11. For the coefficient measure corresponding to a vector \(e_i\), only its equivalence class is needed. Its total absolute value on a cell is bounded by the integral there of \(|e_i|\). For a given cell, nonzero correlations have small support by the finite projection norm identity. Across disjoint cells the two nonzero supports are disjoint almost surely. Freezing just one cell first is vital. There is no well-ordering or common bound on the original index set.

## Historical source register

All twelve entries are existing sources at the repository revision given above. The paper gives complete proofs of the assertions it uses. The historical documents may contain other claims whose status is separate from this component. A0 adapts S01, S03, S04 and S05 with the stream theorem developed from S02. A1 integrates S06–S12. A2 uses the stronger commutation proof above, extends the influence result to small products and clarifies the degree and disclosure hypotheses. These notes supplement the longer originals, which are retained in the repository. No absent mathematical note has been reconstructed.

| ID | Source path and passage | SHA-256 |
| --- | --- | --- |
| S01 | `research/orderable-images/finite-changes-and-null-subgroups.tex`, 107–693, finite changes, influence, repairs and disclosure | `24493c867b6c0221ebb6a2c619b69a71f675e7d2eade1d49336d226c2cda7559` |
| S02 | `research/orderable-images/generalized-autonomous-substitution.tex`, 1927–2133, full stream theorem | `70cfafa5ef25739be9d632964c25852c0564ddb85bf67e68ee425eb1dfcdceb7` |
| S03 | `research/orderable-images/bernstein-samples-and-perfect-sets.tex`, 151–200, 366–432, sampling and retention | `187a2e605ae03f5d967622aacb179835e88c7c858b6f3514d4497f6fad524fad` |
| S04 | `research/orderable-images/replacement-and-hidden-branches.tex`, 291–383, subgroup coordinates and shifts | `2fc008cb03760df771a9773edc635306f474cbe3ffbee1bc8a3a3b104de0fd9f` |
| S05 | `research/box-games/box-games-and-autonomous-completeness.tex`, 53–158, two-player game on streams | `945860d95d6d7575aaa85a81b1ab73c46f0658fc95f9e494faa3fbcf940fc8e1` |
| S06 | `research/canonical-n/vp-symmetric/choice-thread-independent-real-indexed-bits-in-every-diffuse-law.md`, 17–57, fixed tuple tests and averaging | `8d21b881feccc23f463cf93b78371667eba272ccc8c45a01887f37b2960e5a03` |
| S07 | `research/canonical-n/vp-symmetric/choice-thread-bare-autonomous-completeness-and-commuting-real-quotients.md`, 5–71, commutation with other laws | `113f66554b367c83da7cb66a1b23c99ba5ba2dec8b72125e2bdd239346a63e5a` |
| S08 | `research/canonical-n/vp-symmetric/scfa-homogeneity-transfer-parameter-uniform-avoidance-for-sampled-hits.md`, 22–107, complementary fields, finite cycles and certificates | `b33e4e40c41e0a0ba5f8e279b0d2740836f80182e779614639f83255aaa69c9d` |
| S09 | `research/canonical-n/vp-symmetric/choice-thread-no-maximal-orthonormal-or-independent-family.md`, 5–52, orthogonality and independent events | `be57bf2dc0be5a6b88d82065e45e018acdb650416373f39c8e61a859aaff42db` |
| S10 | `research/canonical-n/vp-symmetric/choice-thread-no-maximal-boolean-independent-family.md`, 5–72, Boolean patterns, translation and finite extension | `be8d1ac2f2d565cf944530b4a7ef914386ad009c7aff5160cec1d223a4180b61` |
| S11 | `research/canonical-n/vp-symmetric/choice-thread-simultaneous-splitting-of-unsampled-laws-under-support-bounds.md`, 7–23, signed measures | `870231fef5e29c2a3f42bb152e3d414b1cf1e96baba94810f4fd99d4fbcd9114` |
| S12 | `research/canonical-n/vp-symmetric/choice-thread-row-swaps-exclude-every-separable-diffuse-law.md`, 5–23 and 39–64, cell swaps and averaging | `f70a24dd4b9c981454dceb107e61d6523d4e3779fb668c5c3c67b2f78f141035` |
