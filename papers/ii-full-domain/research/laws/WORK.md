# Working arguments for the full-domain paper

These mathematical notes accompany the sections on noisy observations and consequences of Fubini measures. The earlier mathematical texts are [filed with their source hashes](../antecedents/ORIGINS.tsv). The [first two sections](history/applications-v1.tex), [extended text](history/applications-v2.tex) and [noise section](history/noise-v1.tex) preserve the mathematical revisions. Consult [the inventory](INVENTORY.md) for hashes and [the findings](FINDINGS.md) for limits.

## 1. Two independent exponents, with the top parity kept

The starting points are [choice-thread-finite-distance-and-noise-on-whole-boards.md](../antecedents/choice-thread-finite-distance-and-noise-on-whole-boards.md) §1 and [choice-thread-sharp-hypercontractivity-on-total-boards.md](../antecedents/choice-thread-sharp-hypercontractivity-on-total-boards.md) §§1–4. The finite-table lemma is especially useful because a finite collection of frequencies by itself does not identify a whole-board law. It is a bit permutation *of the cube of input patterns* that transports between the two noisy implementations. Permuting the addresses would generally leave an entire noise mechanism unchanged.

To separate the two norm exponents, use the one-bit semigroup on functions $k$ with the path $u(s)=E k+e^{-s}(k-Ek)$ and the exponent $d(s)=1+(b-1)e^{2s}$. For $E$ the two-point average, differentiating gives
\[
 \frac{d}{ds}\log\|u\|_d=
 \frac{d'}{d^2}\frac{\operatorname{Ent}(u^d)}{Eu^d}
       -\frac{E(u^{d-1}(u-Eu))}{Eu^d}.
\]
The power-difference inequality is
\[
 (A^{d/2}-B^{d/2})^2
 \le (d/2)^2(A-B)\int_B^A v^{d-2}\,dv
 =\frac{d^2}{4(d-1)}(A-B)(A^{d-1}-B^{d-1}).
\]
Apply it to the larger and smaller value of $u$. For the entropy step normalize $w=1\pm t$. Subtracting $\operatorname{Ent}(w^2)$ from $2t^2$ gives first derivative
\[
 4t-2[(1+t)\log(1+t)-(1-t)\log(1-t)]+2t\log(1+t^2).
\]
The derivative of this expression is nonnegative, as written in the manuscript. This proves the entropy inequality at equality of the two values, throughout the interior, and at the endpoint by continuity. The powers cancel with $d'=2(d-1)$. This does not require both exponents to lie on one side of two. A weighted Cauchy–Schwarz bound directly on the constant and linear coefficients, sufficient in the earlier note for equal exponents, would leave this issue open.

The upper parity term in the sphere estimate has norm one and cannot be dropped. For the balanced radius it is a *positive* projection because $N/2$ is even, so controlling the sum of the two projections controls the table average. For the desired radius take absolute values on the two main terms and retain the factor two until applying the uniform estimate on $d$ copies. The factor two then becomes $2^{1/d}$. The perturbation at one site requires
\[
  2cd|1-2p_t|\le(a-1)c^2+(b-1)d^2.
\]
This checks sharpness even when the supremum site is missing. For the unfrozen threshold mechanism the dyadic approximation step is an inequality for expectations conditional on fixed tails. A claim that all bits stabilize simultaneously in the infinite array would require a different argument.

## 2. The two null tests and the positive-hit argument

The sources [cpp-fubini-from-the-two-null-ideals.md](../antecedents/cpp-fubini-from-the-two-null-ideals.md) and [cpp-full-split-or-a-conull-symmetric-graph-with-null-neighborhoods.md](../antecedents/cpp-full-split-or-a-conull-symmetric-graph-with-null-neighborhoods.md) address different missing hypotheses. Translation invariance gives the finite Fourier average without independent reindexed samples. Rectangular independence instead gives the dyadic empirical average without invariance under translations. The graph conclusion does not require an irreflexivity assertion. The concentration of ordinal values and the consequence for well-orderable lists use the first-hitting argument of [finite-changes-and-null-subgroups.tex](../antecedents/first-hits.tex), first section, with the box selection example of the former null-ideal note.

The positive-hit problem in [choice-thread-wellorderable-hits-of-an-arbitrary-self-fubini-law.md](../antecedents/choice-thread-wellorderable-hits-of-an-arbitrary-self-fubini-law.md) §§1–2 is that $\nu$ need not commute with the fair stream law $\lambda$. The earlier proof used repeated removal of negative pieces of a signed measure. The following change eliminates the sequence of choices. For $B_t=\{y:t\in A_y\}$ let $a_n$ be the expected $\nu$-mass of the union of $n$ random $B_{r_i}$. A new translated sample covers at most $a_{n+1}-a_n$ additional mass on average against the other $n$ samples. The point is to exclude its own index from the comparison. Thus for every fixed $t$, almost every sequence of stream samples has
\[
        \bigcup_i B_{t+r_i}=\bigcup_i B_{r_i}\pmod{\nu}.
\]
The reverse inclusion follows by translating the whole sequence, an allowed operation on the stream of streams. Interchange $t$ and that sequence, both of which come from $\lambda$. Positive initial mean gives a single sequence whose unshifted union is positive and for which equality holds almost everywhere in $t$. This provides the fixed set on which to normalize $\nu$. No exchange between $\lambda$ and $\nu$ is needed.

## 3. Signs, support and Boolean extension

The related texts are [choice-thread-no-maximal-orthonormal-or-independent-family.md](../antecedents/choice-thread-no-maximal-orthonormal-or-independent-family.md) §§1–4, [choice-thread-sampling-all-conditional-walsh-coefficients.md](../antecedents/choice-thread-sampling-all-conditional-walsh-coefficients.md) §2 and [choice-thread-no-maximal-boolean-independent-family.md](../antecedents/choice-thread-no-maximal-boolean-independent-family.md) §§1–4.

An intermediate argument for the orthonormal question used a family $W_t$ of orthogonal signs in $L^2(\lambda)$ of a diffuse stream law. To get these signs in the native case first bisect all prefix cylinders by one sign and read it on the positions coding prefixes of $t$. Two such subsequences overlap only finitely, and centering conditional on a long enough prefix makes the readings orthogonal. If $I(z)$ is the support of the coefficients of a random sign $z$ against a fixed orthonormal system, then $I(z)\cap I(zW_t)$ is empty for almost every $t$ at each fixed $z$. For each active coordinate $i$ of $z$, Bessel on the $W_t$ against $zu_i$ leaves a countable union of finite sets. Yet for fixed $t$, splitting the sign over the two level sets of $W_t$ shows $I(z)=I(zW_t)$ almost surely.

The earlier proof in the project used successive dyadic splits. Neither dyadic splitting nor an orthogonal system of multipliers is necessary. Take the multiplier from a second independent board, with no change of sample space. For each fixed multiplier split once, then integrate in reverse over the board of multipliers. This gives the full Bessel-family statement even for a fine finitely additive probability with no prescribed sequence of partitions. Arbitrarily small meshes suffice to make each fixed coefficient vanish, and all further statements concern the genuine countably additive board law.

For the Boolean analogue, consider the abstract cube of assignments to the proposed family. Write $P_x,N_x$ for the open unions of cylinders with value respectively under $[x]$ and its complement. They are disjoint by Boolean independence. Put $K_n(x)$ equal to the coordinates admitting twin cylinders of opposite signs with support of size at most $n$. The key estimate is finite and intrinsic. Every cylinder of weight at least $2^{-n}$ contained in $P_x$ intersects any finite union of positive cylinders within strictly less than $2^{-n}$ of the best weight. If the index of a twin pair is outside the support of that finite union, flipping it preserves the union but meets $N_x$, impossible. It follows that $K_n(x)$ is finite, with no need to select approximants as $(x,n)$ varies.

The remaining possibility is that every monochromatic witness already mentions an index. For each board collect all such indices in $J(x)$, a subset of any one witnessing finite domain and empty when there is no witness. For each fixed $i$ translate by one representative of its generator. A witness omitting $i$ at $x$ becomes opposite twins at $x+a_i$. Therefore if failure has positive probability, every index occurs with positive probability in one of the explicitly assigned finite sets. The first attempted route took countable independent samples to capture all positive hits. There is a shorter bound. For a random finite set $F$ and any finite list $D$ of indices,
\[
 \sum_{i\in D}\Pr(i\in F,\ |F|\le k)=E(\mathbf1_{|F|\le k}|D\cap F|)\le k .
\]
The $1/\ell$-threshold list thus has size at most $k\ell$. This makes the entire index set a countable union of finite sets, with a specified cover by such sets. All finite patterns have the same property. A single pattern has null failure by translations in the interval below it. Countable additivity finishes the proof. This argument avoids a separate case distinction by surjectability onto the reals and uses neither the disjoint-support null axiom nor dependent choice.

## 4. Streams and cardinals

The stream construction extends [choice-thread-a-dichotomy-for-fubini-extensions-of-fair-coin.md](../antecedents/choice-thread-a-dichotomy-for-fubini-extensions-of-fair-coin.md) §§1–4. At general interior bias use the actual prefix probabilities in the conditional fractions. The conditional formula is only for finite trials with a Borel input test. To extract the fair bits it suffices to compute at finite depths, testing each fixed word of trial bits on the Borel condition that its left endpoint lies above the threshold. The conditional weights are interval lengths. The error is at most the largest length, a product of maximal factors going to zero almost surely. The successive threshold events are increasing. Thus no assertion about disintegration of a total law over a non-Borel family is needed. The two alternatives for input data should not be confused with independence relative to every input event. Each output bit is itself such an event.

The cardinal results build on [fubini-cardinal-bound.tex](../antecedents/cardinal.tex) §§2–4. The quotient $Q=T/E_0$ is sufficient. The collision recursion need only query the range of the earlier outputs, which is well-orderable by first occurrence in the recursion. Thus $\mathcal W(Q)$ suffices as input set. Sending one such family to its union gives a subset of $T$ null for every diffuse self-commuting probability. It is incorrect to enumerate all those classes simultaneously by merely observing each one is countable. This is why the further conclusion on $\mathcal W(T)$ has an extra choice premise. For the lower bound the cut is itself random and the same Fubini array supplies the independent cut and the common translating row on separate copies. A positive probability of any collision would give a positive probability of a separated one. This sidesteps selecting a colliding pair on every bad array.

## 5. An additional question on perfect subsets

The earlier [bernstein-samples-and-perfect-sets.tex](../antecedents/splitting.tex) gives two sufficient conditions for simultaneous splitting, and a finite-pattern result when the zero-row probability is zero. A bare law permits the alternative in which a prescribed word occurs somewhere in a real-indexed array almost surely. For a fixed injection $j:T^2\to T$ and fixed label $i$, label every address by a stream $g(a)$ and look at
\[
        D_i=\{j(s,t):g(j(s,t))=i\}.
\]
The projection of this piece onto $s$ is conull almost surely in that alternative, by integrating first over the label array for each $s$. This does not give all $s$ at once. With a family of injections $j_i$ the different pieces are disjoint, so masks can be laid on them, but a bad pattern only determines the mask modulo equality almost everywhere. To use finite translate packing then requires a separate bound on the real images in that quotient, precisely the second hypothesis in the earlier note. The arguments above do not supply it. No unconditional simultaneous splitting assertion of that strength is included here.
