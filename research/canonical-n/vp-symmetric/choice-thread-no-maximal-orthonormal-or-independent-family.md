# No maximal orthonormal family or maximal independent family in a diffuse real probability

30 December 2026. This applies the disjoint-cell argument of simultaneous coefficients (earlier study outside this selection) directly to an **arbitrarily indexed** family in the input space. It needs no enumeration or surjection hypothesis on that index set. For the basic conclusion autonomous completeness is unnecessary.

## 1. Statement

Let \(T=2^\omega\) and suppose \(2^T\) has a total fair board probability \(\rho\) with translation invariance and the splitting and Fubini properties for arbitrary events in disjoint copies. Let \(\mu\) be any diffuse countably additive total probability on \(T\). For a board \(b\) use the unit vector \(s_b(t)=(-1)^{b(t)}\) of \(L^2(\mu)\).

**Theorem.** Given any orthonormal family \((e_i:i\in I)\) in \(L^2(\mu)\),
\[
              \Pr_b[\ \forall i\in I\quad
                          \langle s_b,e_i\rangle=0\ ]=1.       \tag{1}
\]
In fact this holds for every Bessel family. Thus there is no maximal orthonormal family, no orthonormal basis, and no total Bessel family. The result holds locally in every positive part. It also applies to the Hilbert completion of the bounded functions for any finitely additive probability on \(T\) admitting finite partitions of arbitrarily small mesh. In this last formulation take a supplied sequence of such partitions, available under countable choice.

A Bessel family means one with a fixed finite bound \(C\) on \(\sum_{i\in J}|\langle f,e_i\rangle|^2/\|f\|^2\) over nonzero \(f\) and finite index sets \(J\). Taking one copy of each member suffices for any orthonormal set.

## 2. Proof

First, for a fixed cell \(D\subseteq T\) and fixed \(i\),
\[
                         a_D(i)=\langle 1_Ds_b,e_i\rangle
\]
is zero almost surely. To see this, partition \(T\) into finitely many sets \(P\) of mass at most \(\delta\). The contribution of each \(D\cap P\) reverses sign under the fixed translation flipping that set and the others are unchanged. This kills mixed second moments. Cauchy–Schwarz gives
\[
        \mathbb E |a_D(i)|^2
        \ \le\ \sum_P\mu(D\cap P)\,\|1_{D\cap P}e_i\|^2
        \ \le\ \delta\|e_i\|^2 .
\]
Use arbitrarily small \(\delta\). The finite-support projections by indicators are contractions and extend to the Hilbert completion. For diffuse countably additive \(\mu\), dyadic cylinders give a sequence of partitions with mesh tending to zero by finite branching.

Take two disjoint cells \(D,E\). The entire coefficient vector on \(D\) is a function of the bits there alone. Its nonzero entries are a countable union of finite sets by the Bessel bound at thresholds \(1/n\). Freeze all those bits. For each of the indicated indices the coefficient on \(E\) vanishes almost surely by the preceding calculation. Their countable union of finite sets poses no choice issue. Integrating in the two fields proves
\[
          \Pr_b[\exists i\quad a_D(i)\ne0\text{ and }a_E(i)\ne0]=0.
                                                               \tag{2}
\]
Splitting over arbitrary disjoint sets here can be obtained by putting them in separate copies with unused padding. The total Fubini identity applies even if \(I\) has no ordering.

Apply (2) at all pairs in each partition of a fixed sequence with mesh decreasing to zero. On a single conull event, each \(i\) receives a nonzero contribution from at most one cell at each level. Therefore for every \(i\), at every level of mesh \(\delta\),
\[
                      |a_T(i)|\le \sqrt{\delta}\,\|e_i\|.
\]
Let the mesh decrease to zero. This proves (1) on that event.

## 3. Independent events

Suppose \((A_i:i\in I)\) is any independent family of events under \(\mu\). Use the normalized centered indicators of events of probability strictly between zero and one. Their products over distinct finite supports, including the empty product, are orthonormal. By (1), almost every \(b\) is a new fair event independent of the entire given family. Expand finite patterns in those products to see independence. Events of probability zero or one cause no restriction. The proof works for event classes without requiring simultaneous choices of representatives. In the countably additive case it gives independence from the entire generated sigma algebra by probability uniqueness.

Thus there is **no maximal independent family of events** in this probability sense. In the pairwise variant the individual normalized centered indicators and the unit already suffice. For finitely additive \(\mu\) these assertions refer to finite patterns.

Under autonomous completeness there is even an independent family of \(T\) new fair events jointly independent of all the given ones. Use a field of board signs \(s_y\). For each positive finite \(k\) the product of \(k\) independent board signs has the law of one sign, by translation invariance and Fubini. The failure of (1) for that product is one fixed null event on \(k\) boards. By [the simultaneous fixed-test lemma, §2](choice-thread-independent-real-indexed-bits-in-every-diffuse-law.md), almost surely the product on **every** tuple of \(k\) distinct labels avoids the failure. Intersect over \(k\) and expand the finite patterns. In particular the closed orthogonal complement of any one orthonormal family contains all these nonconstant Walsh products, which themselves form an orthonormal system.

## 4. Subspaces in place of vectors

The theorem extends to an arbitrary family \((H_i:i\in I)\) of closed subspaces under two assumptions.

1. For each fixed \(i\), almost every sign localized to any one fixed cell \(D\) is orthogonal to \(H_i\).
2. For each vector \(f\), the set of \(i\) to which \(f\) is not orthogonal is covered by a wellorderable set, or by a countable union of finite sets.

In (2) replace a nonzero coefficient by nonorthogonality to the indexed subspace. Wellordered completeness of nullity follows from self-Fubini by comparing two independent least covering indices at the first positive prefix union. When only one cell per level can contribute, Cauchy–Schwarz against any vector of that subspace gives the concluding bound. The hypotheses apply, for example, to **any** pairwise orthogonal family of subspaces each having a wellorderable dense subset, even without a simultaneous assignment of dense sets. Indeed for each fixed subspace use the first calculation of §2 on a dense set. For the second condition take the suprema of the correlations with unit vectors in each subspace. Finitely many positive suprema above a given threshold are bounded in number by Bessel, using just finite choices of witnesses. No projection theorem is necessary.

In particular one may repeat this argument through any given wellfounded presentation of subspaces formed by taking closed spans of wellordered families or of arbitrary orthogonal families, starting from single vectors. For localized signs the estimates in smaller cells are the same, so induction preserves the first property. Such a presentation never exhausts the Hilbert space.
