# Part III working mathematics

These are research notes for the applications of autonomous completeness. All arguments take place in ZF on the full power set of the binary cube on Cantor space, with the Fubini measure and, where indicated, autonomous completeness. Write \(T=2^\omega\), \(X=2^T\). The source paths below are relative to the project repository in the shared source inventory. The new arguments here are independent of the forcing constructions.

## Finite tuples and a random subgroup

The independent-copy argument in the finite-changes manuscript (`research/orderable-images/finite-changes-and-null-subgroups.tex`), lines 130–203, proves the collision bound by separating two indices with basic cylinders. There is a useful extension to any given null relation on distinct finite tuples of draws. It requires no regularity of the relation. For prescribed disjoint cylinders, separate the last cylinder, apply induction to the sections of measure zero in the other cylinders and integrate. Now all samples in the last cylinder avoid the exceptional set by autonomous completeness. Countably many choices of the separating cylinders suffice. In particular it is unnecessary, and generally wrong, to declare the tuple events autonomous merely because the indices in each tuple are distinct.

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

The retention argument in Bernstein samples (`research/orderable-images/bernstein-samples-and-perfect-sets.tex`), lines 151–200 and 366–432, works for a thoroughly arbitrary test on a sampled small set of coordinates. Here small means having no surjection onto \(T\). Let \(B_j(z)\) be such a set for each parameter \(z\), with every coordinate included with probability zero. Take a separate field \(z_{jm}\) for each pair of a real index and a trial number. A given trial set almost surely misses the union of all other trial sets, by freezing the one set, using autonomous completeness in the remaining fields for each point of it, and using the small-union theorem. Keep a row when all its trials survive. Every given row is retained almost surely, which does not claim simultaneous retention.

For fixed draws and retained rows, the tests on a fresh table, centered by the separate expectation of each test in the table, have variance of the first \(2^k\) sample mean at most \(2^{-k}\). Sum the error probabilities over \(k\) and apply autonomous completeness to all retained rows. The conditional expectations converge in the same averages to their target by the identical estimate applied on the parameter fields. If a fixed table violates the integral formula on even one row, the independent parameter draws detect that row almost surely. This proves the simultaneous assertion by Fubini.

An extension allows an additional parameter \(h(x)\) from the table, where \(h\) is an observable to which the influence theorem applies. Make real-indexed rows of copies of the entire experiment. Delete intersections between different outer rows and use influence and symmetry to show that the surviving part of the designated experiment is inactive for \(h\). In the centered argument first condition on the exterior of this part. Then \(h\) is almost surely constant on the remaining fillings. On reversing the order of integration \(h\) is fixed with the table, which also suffices for all averages of the parameter trials. The addresses must still be specified from the parameter fields before freezing the exterior. Allowing arbitrary dependence of the addresses on \(h\) would invalidate that step.
