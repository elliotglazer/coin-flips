# Exact finite comparison and closed-nullity identification of Bernoulli bias sets

2026-12-31 · companion proof note to the [delivered manuscript, exact pin](../../borel-prognostics.tex), blob a22b6d1595ea44dd245bf6bd0e2566ac544ef0b5. These are ZF deductions about the represented orders, not a replacement proof of the representation theorem. The manuscript's one-way continuity observation in §9.5 is sharpened.

Let R_P denote unanimous comparison of Bernoulli laws with p in P ⊆ [0,1], including the empty P (indiscriminate relation). Write B_p for the empirical-limit event at p.

## Proposition 1: exact finite comparison invariant

For all P,Q ⊆ [0,1],
 
    R_P restricted to clopen events ⊆ R_Q restricted to clopen events
         iff closure(Q) ⊆ closure(P).

In particular the restrictions are identical iff the closures coincide. Indeed the same equivalence holds when only symmetric finite events are compared against their complements.

**Proof.** For clopen E,F the set of p such that beta_p(E) ≤ beta_p(F) is closed, because each mass is polynomial in p. If closure(Q) ⊆ closure(P), every comparison unanimous on P consequently holds on Q. Conversely suppose closure(Q) is not contained in closure(P). Choose q∈Q outside closure(P); this is possible since its complement is open. If P is empty, Ω R_P ∅ but Ω does not R_Q ∅. Otherwise take a rational r>0 with 2r < dist(q,P), and a positive integer n > 1/(2r²). Define the clopen E = {x : |S_n(x)/n−q| < r}, where S_n is the number of ones in the first n positions. For any t, the variance of S_n/n in beta_t is t(1−t)/n ≤ 1/(4n). Thus

    beta_q(E) ≥ 1−1/(4nr²) > 1/2,
    beta_p(E) ≤ 1/(4nr²) < 1/2     (p∈P),

the second bound because |p−q|>2r implies E ⊆ {|S_n/n−p|>r}. Therefore E R_P Eᶜ but not E R_Q Eᶜ. The test is symmetric on its n-coordinate block, with no appeal to choice. ∎

Practical finite witness: for separation distance d>0, take any rational r between d/4 and d/2 and n > 1/(2r²) (e.g. order d⁻²). No optimal sample-size claim. This distinguishes the bias-set closure exactly, in contrast to the finite rectangular comparisons discussed in the Luce–Narens note. Clopen nullity without comparisons is considerably weaker: if P contains an interior bias, all nonempty clopen events have positive mass at that bias.

## Proposition 2: closed nullity identifies arbitrary bias sets

For each p∈[0,1], there is a closed set K_p with beta_p(K_p) ≥ 3/4 and beta_t(K_p)=0 for every t≠p.

**Proof.** Set

    K_p = ⋂_{n≥577} {x : |S_n(x)/n−p| ≤ n^(−1/8)}.

The n-th condition depends only on the first n coordinates, and finite unions of their cylinder codes give an explicit sequence of codes, uniformly from p. Consequently K_p is closed and codable Borel. The fourth-moment bound in §3 of the manuscript implies

    beta_p(|S_n/n−p| > n^(−1/8)) ≤ 3 n^(−3/2).

By the coded countable union bound and the decreasing integral comparison,

    beta_p(Ω\K_p) ≤ 3 ∑_{n≥577} n^(−3/2)
                  ≤ 3 ∫_{576}^∞ u^(−3/2)du = 1/4.

Every member of K_p has limiting empirical frequency p. Hence K_p ⊆ B_p and beta_t(K_p)=0 for t≠p by the strong law. The estimates also apply at p=0,1 (where the appropriate constant sequence has mass 1). ∎

It follows that p∈P iff K_p is nonnull for R_P, so knowledge of which closed events are tied with ∅ recovers P itself, not merely its closure. The empty set of biases is the case where all K_p are null. This does not assert that closed events form a Boolean algebra or that the representation axioms restricted to them by themselves imply the classification.

Combining the propositions gives exact finite-versus-Borel information separation: finite comparisons identify the closed set of possible biases; closed nullity already recovers exactly which biases occur. No new priority claim or independent verification of the main representation proof.
