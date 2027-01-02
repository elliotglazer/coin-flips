# Elementary transfer of real sampling and its exact obstruction

30 December 2026. This applies [the full classifier sampling theorem](choice-thread-universal-sampling-in-the-full-classifier.md), denoted R. Let \(T=2^\omega\), \(G=2^T\), and let \(\tau\) be a fixed ordinary stream marginal of the prescribed board law. Use the full classifier, or elementary strong coin flipping with a sufficiently large fixed finite fragment as in [the three transfers](scfa-one-finite-fragment-and-the-three-transfers.md). Use dependent choice where countable selections are mentioned. For selections of board objects only, the required choice statement also transfers by the same lower-sort coding.

## 1. Sampling in the lower sorts

If \(q:T\to Y\) is any surjection and \(\nu\) any countably additive probability on all subsets of \(Y\), the following are equivalent.

* Every wellordered union of \(\nu\)-null sets is null.
* For some \(F:T\to T\), the map \(q\circ F\) has law \(\nu\) under \(\tau\).
* The two orders of integration against \(\nu,\nu\) agree on all subsets of \(Y^2\).

In particular any two such probabilities satisfying the first condition commute on every joint event, including on different spaces. A sampler includes a real representative of the sampled value even if \(q\) has no section.

Here is the coding for the nontrivial implication. Represent \(q\) by the equivalence \(D\) on \(T\) of having the same value. Its saturated boards code exactly the subsets of \(Y\). Include in the initial universally quantified event the rational cuts of \(\nu\) on these boards, by tagging with a natural number. Normalization, probability values and countable additivity are lower-sort tests since one board codes a countable sequence of boards. The first condition is equivalent to the following lower-sort assertion.

> Whenever a saturated positive board is prewellordered by a relation constant on the \(D\)-classes in each argument, at least one of the equivalence blocks of the prewellorder has positive mass.

Indeed a counterexample gives a wellordered positive union of null blocks. A positive union of a wellordered family of null sets gives such a prewellorder by first hitting indices. Well-foundedness itself can be tested using all subboards.

Code \(F\) by its real graph. Its required law is tested for each saturated board \(B\) by asking that \(\tau(F^{-1}B)\) equal the stated mass of \(B\). In the lower-sort prescription (earlier study outside this selection), §1, include the common verification record in the initial universal block as usual, guard by its correctness and substitute the predicate on the sampled board given by the stream and \(F\). Thus all remaining quantifiers are over numbers, reals and boards. R for \(\eta=\omega\) establishes this sentence in every classifier, so the finite-list transfer applies. The converse implications follow internally by the stream Fubini theorem and the least-positive-initial-union argument.

This coding does not quantify over laws on arbitrary spaces of uncountable words. R's larger word domains are assertions in the full classifier.

## 2. Ordinal strata and the obstruction to automatic sampling

For **any** surjection \(q:U\to Y\) with \(U\subseteq\alpha\times T\) and \(\alpha\) an ordinal, the three assertions of §1 remain equivalent, taking \(F:T\to U\) in the sampling assertion. Assign to each \(y\) the least ordinal of any of its representatives. The first condition implies that countably many positive strata cover a conull set. For each such stratum the real domain at the assigned index maps onto it. A nonempty subdomain of \(T\) can be parametrized by all of \(T\) using one default point and the identity elsewhere. Apply §1 to the normalized restriction. Choose the countably many samplers and use a separate part of the stream to sample the stratum with its given mass. Append the corresponding ordinal to the returned real witness. In this argument countable choice of witnesses and of the board codes of the samplers suffices. Countable choice of boards follows from elementary transfer by putting the entire countable sequence of nonempty families into the initial event with natural-number tags, and coding the selection by a board.

For real images the following obstruction is exact. All countably additive probabilities on all real images are sampled if and only if **no wellordered subset of \(T\) carries a countably additive point-null probability on all its subsets**. In fact if the first condition of §1 fails, the first-hit ordinal on the positive union has a point-null law after normalizing there. Its range is a real image. CPP, which transfers as a lower-sort sentence, gives a real injection of that range by classifying the fibers of this surjection. This gives the indicated wellordered example. Conversely such an example on a wellordered subset, even extended by zero to all of \(T\), violates the first condition. If every wellordered real subset has size at most \(\omega_1\), old simultaneous ordinal codes and the Ulam argument of R exclude the obstruction. In particular this applies in the CH-ground classifier.

## 3. No simultaneous lifting for all point laws

A single sampler cannot in general be chosen as a function of a real parameter indexing these laws, even if arbitrary randomness from a second input is permitted and even if success is required only off a null set of parameters.

Let \(q:T\to Y\subseteq T\) classify eventual equality using CPP. Consider the laws \(\delta_y\) on \(Y\), indexed by \(y\in Y\). Each has a representative sampler by §1. Suppose that for \(q_*\tau\)-almost every \(y\) a single function \(L(y,u)\) of these arguments gives \(q(L(y,u))=y\) for almost all streams \(u\). The same argument works if \(u\) is an entire board. For each such \(y\) the distribution of \(L(y,u)\) is concentrated on a countable class. Its maximal point mass is positive and attained, with finitely many maximizers. Taking the lexicographically first maximizer gives a selector on a conull set of classes. Its range, translated by the countable group of finite changes, partitions their conull preimage. These countably many sets have the same \(\tau\)-mass by translation invariance, an impossibility.

Thus §1 supplies real representatives separately for each law. It does not assert conditional distributions on the fibers of every quotient map.
