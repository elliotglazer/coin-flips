# First assembled components of Paper II

Independent review, 1 January 2027. SHA-256 digests of the components reviewed here are as follows.

| Source | Digest |
|---|---|
| statements.tex | b955f0ab837f411f3ff59514c3f4e274f00469d4eb8dffa31e86e9c9ca893630 |
| trials.tex | 8169d4c9189c2661fdc81f8b6edf19ec22a8888971cab86fcaf214e7d204333e |
| matching.tex | 2b39182e26969f26914baaa9aa19e64db5cf5fe14867fe4b710d76f13b96a0c7 |
| history/finite-orbit-and-gap.md | 3703dc51cea650381de555ccb40c533b322d2f97c19ed733f899b6a3d04f6592 |

**Verdict.** The balanced comparison theorem is supported on every nonempty $S$ with the specified countable splitting. The proof uses only the stated choice-free Borel theorem and elementary arguments on full power sets. It does not assume autonomous completeness, unconditional simultaneous bisection, Hilbert-space completion in ZF, or a measurable ergodic decomposition of a full power set.

## B1. Definitions and countable additivity

The comparison axioms in statements.tex 31–54 agree with Paper I Definition 1.1 including the supported form of weak independence. The placement argument in trials.tex 3–16 uses one spare balanced embedding before comparing injections. A permutation between residual sets exists because each includes a copy of $S$ and embeds in $S$. This is a single application of Cantor–Bernstein for the particular pair. The proof is not choosing embeddings simultaneously for a family without a supplied joint placement.

In the three- and six-track arguments at lines 92–148, the failure of a competitor to hit the designated set makes the relevant source section empty. On each remaining section, absence of a unique maximal first-hit rank bounds the variable track's first hit and fixes the common maximum. The competitors then provide a common finite bound on every required branch index. Applying the injection on the bounded initial segment gives finitely many permutations of the variable track. Distinct branch cells have disjoint images by injectivity. The six-track counts are correct, including the spare cell where no maximum is unique. For each tag size, permutations of tracks equate all the cells. Two disjoint copies of $R_0$ fit inside $L_0$ even if cells are empty.

At lines 156–209 the label space is the whole sequence space with the stated frequencies, not just the realized labels. For each such sequence a first occurrence with value at least $K$ exists, since otherwise $r=1$. The type limiting proportion is $r^m d_i$ for the first such occurrence at $m$, including $m=0$ and zero masses. The sum over types is $(s-r)/(1-r)$. The strict quota slack therefore fits, even when $s=0$. Targets in previous finite orbits remain inside each larger orbit, and ineligible types inherit their quota bound by summation. Every fixed point is eventually eligible by the limiting fraction. The second target has the same multiset of labels as its source, so a realized array above it can be obtained by permuting any realized source array. Thus a second target remains available even if some labels never occur for actual rows. The extension of the first orbit map cannot hit it. This verifies the use of countable saturation, without a countable family of independent selections.

At lines 218–233 the trial-failure sections are null for each fixed parameter. Applying (P6) to the failures, then using the trial-null identification, precedes integration. The projection keeping the parameter and selecting one row is a coordinate injection. The resulting section formula is valid for arbitrary events. The frequency event for a single distinguishing test would witness mutual singularity of unequal board laws. Thus the weaker nested-ideal uniqueness conclusion follows directly.

## B2. Pair angle and relative expansion

In matching.tex 11–78 the products of the three elementary matrices have the displayed entries. The three principal $2\times2$ minors all equal one in characteristic two. The characteristic polynomial is $z^3+(1+t)z^2+z+1$. The commutator root subgroups for the three cyclic pairs occur in positions $13,21,32$, with the factor of $t$ exactly in the latter two cases. For fixed nonzero second parameter, the map from the first parameter to the commutator is bijective onto the eight central elements. The phrase “this third subgroup” at line 47 means this commutator subgroup, not the omitted generating subgroup.

The two projection identities follow on each nontrivial central character sector. If $P$ is zero there, $QPQ=Q/8$ also forces $Q=0$. Otherwise $Q u_j/c$ are orthonormal by $PQP=c^2P$, and for $v$ in the range of $Q$, $v=QPv/c^2$ proves spanning. For each two-plane the perpendicular lines have cosine in absolute value $c$. Orthogonal summation gives the displayed lower bound. The finite pair-group span removes any use of an infinite orthonormal basis. Squaring and summing the three pair inequalities subtracts at most $2c$ times the sum of the squared norms of the complementary projections, giving $d_0=(1-2c)/3$ after normalization. A basis-free check is in [SPECTRAL-GAP.md](SPECTRAL-GAP.md).

At lines 81–135 the energy recurrence has the correct direction. Put $H=1-A$ and expand $D(Av)=D(v)-2\|Hv\|^2+D(Hv)\le D(v)-\|Hv\|^2$. The geometric sum of integrals gives a pointwise limit outside a specified null set. Its invariance under the group can be fixed by deleting the countable saturation of the exceptional sets. On any invariant set $B$ use $1_B(f-Jf)$ in the same estimate. This gives the localized norm inequality and hence, upon testing all invariant sets, the inequality for the conditional masses. For every rational $r$ the conditional expectation of $(A^n1_Y-r1_{QY})^2$ is nonnegative, so the discriminant inequality holds after taking only countably many null exceptions. For $u\ge1/16$ the ratio is at least $256/271>15/16$ and for $u\le1/16$ its denominator is at most $17/256<1/8$.

## B3. Matching and bisection

At lines 153–227, $(1,\sigma)$ covers the orbit part with two copies of the opposite side. The conditional neighborhood bound is at least $[QY]/2$ and additionally at least $d-1/16$ when $[QY]\ge15/16$. The graph is locally finite and the marker need only distinguish points in one orbit to separate paths sharing a vertex. The prefix itself, including its length, is the color. One can always list each augmenting path from its $B$-endpoint to its $C$-endpoint. This convention makes the bound $(i+1)u_i$ immediate even when paths are regarded as undirected. Each changed vertex lies at a specified position on a word starting at one of the disjoint, newly matched $B$-endpoints. The words are finite in number at each length. For each stage, the countable visits can be summed by conditional monotone convergence.

For the growth estimate the forward and reverse reachable sets are subsets of $B$ at distances $2k$ and $2k+1$, respectively. Deleting loops preserves the directed orientations. The smaller side may vary pointwise, since the inequalities needed are countably many conditional identities. The recurrence for previous odd stages gives either forward or reverse doubling for $k$ steps. The bound $u_i\le d2^{-k}$ suffices after summing $(i+1)u_i$. No convergence assertion about an uncountable collection of paths is needed.

At lines 236–267 the choice of a longest prefix list is made among finitely many possibilities and pasted on invariant parts. The maximal lists at successive levels are nested because each selected cylinder is partitioned into its children. The upper bound on the shortfall follows from the next omitted interval, unless the entire cell is chosen and the shortfall is zero. The sixteen paired cells and opposite colors give both required conditional masses. In fact marker condition (b) follows already from condition (a), as shown in [MARKERS.md](MARKERS.md). It causes no problem to prove (b) separately as in this draft.

## B4. Applying the matching

The trial labels under the board law have the finite product probabilities. At least two positive labels give a collision probability $\sum_c p_c^2<1$, so the disjoint row-pair argument proves orbit separation. A given finite marker prefix depends on a finite list of rows. Only finitely many powers of $h$ cause that list to meet its translate. The variance of the time average is $O(1/n)$, which identifies its invariant conditional mean. Thus the identity row copies meet all hypotheses for equality. In the one-label case equal event masses force the two label bits to agree.

A nontrivial-valued trial event supplies an atomless real variable by ternary coding, so any mass up to that of the larger event can be cut from it. The excess when comparing backwards is a null difference by cancellation. When all values are zero or one, the null ideal distinguishes both classes. The converse uses numerical additivity, coordinate invariance and the full section formulas on rectangles and on general sections. These arguments support precisely the claimed correspondence, including its translation-invariant restriction.

## Scope and optional wording

No substantive correction to the above files was needed. For directness one could say “commutator subgroup” at matching.tex 47 and “orient each augmenting path from the $B$ side” at lines 176–179. The abstract of the preliminary main.tex should name permutation invariance as part of the board law. Neither the remaining trichotomy proof nor the later applications are included in this component verdict.
