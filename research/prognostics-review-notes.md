# Further tests for null reflection and notes on the December reviews

**Archival status, 29 December 2026.** This is an edited mathematical reconstruction from the December 28 spreadability investigations and the parallel checks of the definability argument. The short arguments below were dispersed through research reports. Their proofs have been written out here, with hypotheses and limitations. They are working notes. The files linked below give the manuscripts to which the reports refer. This supplement does not extend the scope of the earlier bias-selection release.

## Common hypotheses

Use [the six axioms and the notation of the trichotomy paper](orderable-images/trichotomy-and-spreadability.tex), with a specified splitting of $S$ into countably many copies of itself. Put $\Omega=2^S$ and use $\preceq$ for the original order. In these tests assume the conclusion on **balanced comparisons**. The trial probability $\mu$ is countably additive on all subsets, invariant under coordinate injections and satisfies both section identities for all events. If an event of trial probability zero is tested on a copy of $S$ leaving a spare copy of $S$, then the test is prognostically null. The problem is to remove the spare copy.

By positivity and cancellation, inclusion implies comparison. Null sets form an ideal under subsets and finite unions, and adding or deleting a null set preserves equivalence. No countable closure of this ideal is assumed. A *defect* is an event of trial probability zero which is prognostically nonnull.

## What conditioning at finite depth misses

Suppose $N$ is a defect. Write $T_n$ for the tail of the row partition starting with row $n$. For $n\ge1$, let $C_n$ be the inverse image of $N$ using **all** of $T_n$ in the natural order of its rows. The event

$$
Z=\bigcup_{n\ge1} C_n
$$

is null in the original order. Indeed as an event on $T_1$ it is a countable union of trial-null events, by invariance of the trial probability under injections. Its lift to the original board is balanced. Yet every section obtained by fixing the first $n$ rows, for every $n\ge1$, contains a full copy of $N$ on the remaining coordinates, by the term $C_n$. Each such section is nonnull. The same holds for the nonnull root $N\cup Z$. Thus the test for survival at every positive finite depth cannot distinguish the two roots.

## An order obstruction from independent samples

The argument in [Section 8 of the countable-board paper](orderable-images/spreadability-in-the-real-classifier-model.tex) produces a countable antichain. The following version keeps track of domination by a union.

Let $\kappa$ be infinite and well-orderable with $\kappa\times S\cong S$. If there is a defect then the order below a single trial-null event contains a copy of $(\mathcal P(\kappa),\subseteq)$. No choice of witnesses from a family of nonempty sets is needed.

First, every well-ordered union of $\mu$-null sets is $\mu$-null. Otherwise take the shortest initial segment with union of positive measure and rank a point by its first covering index. Every bounded initial union ending at an index of this segment is null. On the square of the union both weak rank comparisons have probability zero by the section identities, although they cover the square.

Write the defect on two blocks and replace its positive-measure sections by the empty event, obtaining sections $A_y$ of measure zero. Only a balanced null cylinder has been discarded. Draw $\kappa$ independent rows $Y_i$ and let $U(Y)=\bigcup_{i<\kappa}A_{Y_i}$. It is trial-null for every draw. Put

$$
Z=\{y:\Pr[A_y\preceq U(Y)]=0\}.
$$

If $Z$ is null, countably many independent copies of the experiment give a union dominating $A_y$ almost surely for each $y\notin Z$. Interchanging the draw with $y$ gives one trial-null union $W$ dominating almost every section. Outside the exceptional parameter cylinder, conglomerability compares the original event to the cylinder over $W$. Both cylinders are prognostically null, a contradiction.

So $\mu(Z)>0$. In each of $\kappa$ disjoint infinite batches use the first hit of $Z$, denoted by $z_i$. All batches succeed almost surely by well-ordered null-union closure. Fill in a failed batch with one fixed point of $Z$ if needed. For fixed $i$, the union of the selected sections for $j\ne i$ is contained, off the failure set, in the union from **all** rows of the other batches. Those rows can be reindexed by $\kappa$ and have the original array law. For each $y\in Z$, the probability that $A_y$ is below that larger union is zero. The block section identities separate batch $i$ from the rest. Thus almost surely

$$
A_{z_i}\not\preceq\bigcup_{j\ne i} A_{z_j}
$$

simultaneously for all $i$, again by well-ordered null-union closure. For one such draw, $J\mapsto\bigcup_{i\in J}A_{z_i}$ preserves inclusion and reflects comparison by the displayed inequalities.

There is a variant for $\kappa=2^\omega$ when the required row splitting exists and $\mu$ has autonomous completeness. Here one must change **two** steps.

1. The union of the sampled sections is null almost surely. For almost every fixed point $x$, the section identity gives $\mu\{y:x\in A_y\}=0$. Autonomous completeness on the row array gives simultaneous avoidance of $x$. Interchange $x$ and the draw. This suffices for the argument proving $\mu(Z)>0$. Batch failures also have disjoint supports.
2. Irredundancy still holds for each fixed index almost surely, but the failures need not be autonomous. In the nondegenerate case the board supplies a diffuse real-valued random variable on countably many coordinates, for instance the bits themselves at fair bias. Denote its law by $\rho$. Interchanging an independent $\rho$-index with the array gives one draw for which the good indices form a $\rho$-conull set $G$ and the total union is trial-null. The degenerate biases cannot give a defect under the endpoint conclusion of the trichotomy paper.

To see that $G$ contains a copy of $2^\omega$, sample independent $\rho$-reals on the prescribed real-indexed blocks. They belong to $G$ simultaneously by autonomy. For each finite word $s$, the range sampled on indices extending $s0$ is $\rho$-null almost surely, by simultaneous avoidance of each fixed real and the section identities. The samples indexed by extensions of $s1$ avoid this range almost surely, by the same argument after fixing the first block. There are countably many $s$. Every pair of different indices separates at one of these splits, so the sampled map is injective. Restrict the union embedding to this copy. No well-ordering of the reals has been used.

These are conditional obstructions. The [color construction](orderable-images/permutation-invariance-does-not-imply-spreadability.tex) gives its own explicit ordered family. Section 9 of the [countable-board paper](orderable-images/spreadability-in-the-real-classifier-model.tex) separately rules out a well-ordered intersection representation on the trial-null events in the presence of a defect.

## Slowly erasing coordinates

Here $S=\omega$ and $\mu$ is translation invariant under bitwise addition. Let $S_n$ be increasing sets of positions, each with infinite complement. Suppose $A_i$ is supported on $S_{n(i)}$ and $\Phi(x)=(1_{A_i}(x))_{i<\omega}$. For a coded Borel $C\subseteq2^\omega$ of $(\Phi_*\mu)$-measure zero, $\Phi^{-1}(C)$ has a balanced prognostically null hull. The $A_i$ need not be Borel.

Indeed choose a summable sequence of clopen tests $D_j$ whose limsup covers $C$, for the Borel law $\lambda=\Phi_*\mu$. To do this in ZF one may work in $L[r]$, where $r$ encodes the Borel code and the cylinder probabilities. The Borel probability of the code is absolute by evaluation on a well-founded code, using finite intersections and increasing unions. Take open covers with summable masses there and partition each into minimal basic cylinders. Inclusion of the coded Borel set in each open cover persists by well-foundedness of a tree for the analytic difference. Enumerate all the pieces with their repetitions, padding with empty tests if necessary.

Put $E_j=\Phi^{-1}(D_j)$, supported by some $S_{m_j}$ since $D_j$ uses only finitely many observations. Choose strictly increasing cutoffs $b_k$ with $\sum_{j\ge b_k}\mu(E_j)<4^{-k}$. Choose distinct increasing holes $h_k$ outside all $S_{m_j}$ for $j<b_{k+1}$, leaving at least one unused position between successive holes. For $b_k\le j<b_{k+1}$ only the first $k$ holes can meet the indicated support. Saturating $E_j$ under arbitrary edits on the holes therefore costs at most a factor $2^k$ in measure, by finite translation invariance. The saturated tests are still summable. Their limsup is trial-null and depends only on the infinite complement of the holes, giving the desired balanced hull.

In particular a defect $N$ must satisfy

$$
\inf_n \mu\{x:x|_{S_n}\in N|_{S_n}\}>0.
$$

Otherwise the decreasing intersection of the displayed projection cylinders would be a trial-null coded combination of those cylinders covering $N$. Small **sections** alone give no such bound on projections.

## Sparse visits to orbits

Continue on the countable board and assume translation invariance of the original prognostic as well. Any finite permutation of the words of length $k$ acting on initial digits preserves every event up to equivalence. For a transposition, the two differences between the old and the new event are carried to each other by one fixed translation. Cancel the common part and compose finitely many transpositions.

The binary odometer $T:x\mapsto x+1$ on the 2-adic integers preserves event classes. Write $a,b$ for the even and odd digits starting with the least significant digit. If the first zero of $b$ is at $m$, increment the low $m+1$ digits of $a$ modulo $2^{m+1}$, giving $a'$. If the first one of $a'$ is at $n$, increment the low $n$ digits of $b$ modulo $2^n$. Use the identity for a missing stopping digit. Each layer is a bijection whose sections are finite permutations, so conglomerability applies. Outside the first exceptional cylinder and the first layer's preimage of the second, binary carry gives exactly $T$. Both exceptions are prognostically null. This proves the assertion for inverse images, hence for images too.

The eventually constant sequences lie in a balanced null cylinder, by testing eventual constancy on the even positions. Off this set, every odometer orbit lies in one finite-change class and the action is free. If $W$ meets each such class in at most one point, first remove the eventual constants. For $U=\bigcup_{n\ge0}T^nW$ one has $TU=U\setminus W$ and $TU\sim U$, so cancellation gives nullity of $W$. The same conclusion holds with a fixed finite bound on each intersection, by splitting into the finitely many possible lexicographic ranks. This does not assert nullity of the whole finite-change saturation.

A related test applies to any action of the free group $F(a,b)$ by event-class-preserving bijections. Let $H=F(a,b)N$. For $x\in H$ consider the nonempty return set $R_x=\{g:g^{-1}x\in N\}$. If every such set is finite or has exactly one accumulation end in the Cayley tree, then $H$ is prognostically null.

In fact $R_{gx}=gR_x$. For a finite return set take the center of its finite convex hull. In the edge case orient the edge by its positive generator and use its initial vertex. From the resulting vertex $v$ use the end $v a^\infty$. For an infinite return set take the unique accumulation end. This defines an equivariant map to the boundary. Write $H_s$ for the inverse image of the cylinder beginning with $s$. Then $s(H\setminus H_{s^{-1}})=H_s$. For $s=a$ cancellation gives nullity of $H_b\cup H_{b^{-1}}$, and $s=b$ gives nullity of the complementary pair. Only a finite union is needed. This test has a limitation. A coded comeager Bernoulli-null set contains a whole orbit for every specified countable sequence enumerating a group of homeomorphisms, by the Baire argument applied to the translated dense open sets.

## Which review objections matter on rereading

The following are checks on particular steps, conditional on the background results cited in the drafts. They record what to look for when comparing versions. They are not independent verifications of the entire forcing construction.

* [Definability, Sections 4 and 6](orderable-images/ordinal-definability-of-the-fubini-measure.tex). At a limit, a countable list of raw positions may be unbounded. The useful statement is that each separate middle approximant has a term over one bounded stage. Prescribe the old part of the raw list before the arbitrary match at that stage. Only finitely many already matched stream variables are needed for that term, even when the term reads infinitely many bits. For a new real argument, put the needed coefficients and the value to be tested in the same countable comparison. One comparison isomorphism must handle that list. Different lists need not have the same isomorphism. The passage from a local representative on a Boolean part to a uniform stage for the entire list would be unjustified.
* [Definability, Sections 10 and 11](orderable-images/ordinal-definability-of-the-fubini-measure.tex). An extension record must carry the maps on old positions and tags. Merely recording that there exists an embedding loses the parameters used by the event test. Keep the type convention in view. With reals at type one, the outer universal variable of the uniform sentence ranges over sets of boards. Ordinary projective quantification over reals alone would be absolute between the symmetric model and its choice host with the same reals.
* [Uniform sentence, Sections 4–6](orderable-images/a-universal-sentence-for-the-real-classifier-model.tex). Over an arbitrary choice ground the constructible basis argument requires a replacement. Complete the old data over the common part first and retain both potential ground tags when a later condition decides which is used. In the countable approximation argument track the common part of the target with the old frame. In checking complexity, one simultaneous first-admission record must cover all the requested comparisons. A separate existential quantifier over records inside the matrix could change the asserted bound.
* [The counterexample](orderable-images/permutation-invariance-does-not-imply-spreadability.tex). Joint representations use alternating enlargements of the frames. Mere inclusion of the supports does not guarantee simultaneous compatibility. For weak independence, equality of names may hold only on part of the Boolean algebra. Localize on that part. In conditioning, keep the parameter board in memory. The proof for the omission of a single coordinate additionally uses stability of the generator after adjoining an independent factor.
* [Mixing and spreadability](orderable-images/trichotomy-and-spreadability.tex). In the random permutation calculation the transition law is for the history with the partner marked. In the coupling, a tie that changes the selected index requires a discarded entry attaining the positive maximum. In passing to the whole board one needs equality of laws on arbitrary array events. Agreement on every finite collection of columns is insufficient. In the last section the exceptional Borel code is used only for the specified comparisons. The moving private interval endpoints in the one-column argument do not require taking a union over their possible values.

The open question from this part of the handoff is the converse from trichotomy for arbitrary splittable coordinate sets without the extra avoidance hypothesis or translation symmetry. The [main guide](prognostics-handoff.md) separates that question from the counterexample for orders which allow incomparability.
