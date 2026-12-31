# A direct compression argument for the orbit relation in §5

This is a new verification note for the private edition, adapted from the mathematical constructions in [NullQuota](../BorelPrognostics/Prognostics/Borel/NullQuota.lean), [NullBudget](../BorelPrognostics/Prognostics/Borel/NullBudget.lean), [CompressionQuota](../BorelPrognostics/Prognostics/Borel/CompressionQuota.lean) and [CompressionAllocation](../BorelPrognostics/Prognostics/Borel/CompressionAllocation.lean). It uses one small open cover at each parameter in place of a limsup cover. The direct proof below tracks the codes in ZF. This is an alternative check on the application in [Theorem 5.3](../borel-prognostics.tex#L611-L642). The manuscript uses the published theorem checked in [S1](SOURCES.md).

**Proposition.** Let $X\subseteq 2^{\mathbb N}$ be codable Borel, invariant under all finite permutations of the coordinates, and suppose that $\beta_p(X)=0$ for every $p\in[0,1]$. In ZF there is a coded Borel injection

$$
 H:X\times\{0,1\}\longrightarrow X
$$

such that $H(x,b)$ is obtained from $x$ by a finite coordinate permutation for each $x,b$.

**Proof.** Write $[s]$ for the prefix cylinder of a binary word $s$. We use the coded numerical calculus in [C1](ARGUMENT.md).

### 1. A family of open covers

We first justify a uniform approximation. For a Borel code for $A$ and a rational $\eta>0$ one can construct closed sets $K_p$ and open sets $O_p$ such that

$$
 K_p\subseteq A\subseteq O_p,\qquad
 \beta_p(O_p\setminus K_p)<\eta .
$$

The precise form of uniformity is that $O_p$ and $K_p^c$ are unions of prefix cylinders, with a Borel predicate of $p$ and the finite word specifying which cylinders occur. The following recursion produces codes for those predicates.

For a cylinder take both approximations equal to the cylinder. For a complement interchange the complements of the two approximations. For $A=\bigcup_{j\ge0}A_j$, take the approximations of $A_j$ with errors $\eta\,2^{-j-3}$. Use $O_p=\bigcup_j O_{j,p}$ and choose the least $N=N(p)$ satisfying

$$
 \beta_p\left(O_p\setminus\bigcup_{j<N}O_{j,p}\right)<\eta/2 .
$$

This integer exists by continuity from below. It is Borel as a function of $p$, since the section masses of the jointly coded events are Borel. Put $K_p=\bigcup_{j<N} K_{j,p}$. Its complement is a finite intersection of coded open sets for each fixed value of $N$. Use intersections of compatible prefix cylinders on the Borel piece where $N$ has that value. The gap is at most the displayed tail plus the sum of the child errors, hence less than $\eta$. The recursion is on the supplied code, with integer and rational parameters. It makes no choices of covers from an unindexed family of witnesses.

Apply this to $X$ with $\eta=1/4$. Since $K_p\subseteq X$, the open cover has mass less than $1/4$ for every $p$. Enumerate all finite binary words without repetition as $(s_i)_{i\ge0}$. In the description of $O_p$ discard a listed word if a proper prefix is listed. The remaining cylinders are disjoint and still cover $X$. Let $C_i(p)$ be $[s_i]$ when retained and $\varnothing$ otherwise. These depend Borelly on $p$ by a finite prefix test. In particular

$$
 X\subseteq\bigcup_i C_i(p),\qquad \sum_i\beta_p(C_i(p))<1/4 .
$$

### 2. A bias and a budget on each orbit

For $x\in X$ define

$$
 p(x)=\liminf_{n\to\infty}\frac1n\sum_{j<n} x_j,\qquad
 \ell(x)=\min\{i:x\in C_i(p(x))\}.
$$

The bias is invariant under finite permutations, since all sufficiently long prefix sums are unchanged. Both functions are coded Borel. Give label $i$ the fraction

$$
 q_i(x)=2\beta_{p(x)}(C_i(p(x)))+2^{-i-2}.
$$

Each $q_i$ is constant on each orbit. Their sum is less than $2(1/4)+1/2=1$.

Let $F_n(x)$ be the finite set of distinct boards obtained by permuting positions strictly below $n$. It lies in $X$ by invariance. These finite equivalence classes increase with $n$. A class $F$ at level $n$ admits label $i$ if

$$
 2\,|\{y\in F:\ell(y)=i\}|\le q_i(x)|F|,\qquad x\in F.
 \tag{1}
$$

Every point $x$ belongs to a class admitting its own label at some finite level. To see this fix $x$, $p=p(x)$ and $i=\ell(x)$. Every point of $F_n(x)$ with label $i$ lies in $C_i(p)=[s_i]$. Uniform counting on the **distinct** orbit points is the same as averaging over all permutations of the first $n$ positions, since every fiber has the same stabilizer size. If $k=|s_i|$ and $n\ge k$, the first $k$ entries are an ordered sample without replacement. At empirical bias $p_n$ the probability of the word differs from $\beta_{p_n}([s_i])$ by at most $\binom{k}{2}/n$, by coupling to sampling with replacement until the first repeated index.

Along a subsequence with $p_n\to p$ the cylinder probability therefore tends to $\beta_p([s_i])$ by polynomial continuity. Such a subsequence is obtained by taking successively the least later index within $1/j$ of the liminf, for $j\ge1$. Eventually twice the cylinder frequency is below $q_i(x)$ because of the positive allowance. This proves (1) at a level for $x$, including when $p$ is an endpoint or the full sequence of frequencies diverges. The choice of a subsequence is used only to prove existence of a level for a fixed $x$.

### 3. Allocate two distinct targets to each point

Start with no assigned points. At level $n$, work inside each $F_n$-class $F$. Keep every earlier pair of targets. Assign two fresh, distinct targets in $F$ to each as yet unassigned point whose label satisfies (1). All targets must be different, even between different labels.

The induction invariant after processing the class is that for every label $i$, twice the number of assigned points of that label in $F$ is at most $q_i(F)|F|$. At the start of level zero this is immediate for the empty assignment. At a later level the inherited bound follows by summing over the preceding classes inside $F$. Their fractions agree, and all previous targets for points in $F$ lie in $F$. Targets for points outside $F$ lie outside it. For an admitted label, (1) bounds the total demand even when all its points have been assigned. For other labels the inherited bound remains valid. Only finitely many labels occur in $F$, so summing the bounds shows that the old targets and all the new demands fit together inside $F$.

There is a canonical Borel implementation. List the distinct members of $F$ in lexicographic order by sorting the finite list of permutation images and deleting repetitions. This list is the same starting from any member. Pair the new requests in lexicographic order of the source and the bit with the first available targets in the same order on $F$. Counts, eligibility, and whether a target was previously used are all Borel tests on this finite list. Earlier assignments are never changed. Recursion on the integer level and restriction to the first assignment level give a single coded Borel function. The preceding paragraph proves injectivity and the argument of §2 proves totality. This proves the proposition. $\square$

### Application to the paper

Put $f(x)=H(x,0)$. The range of $H(\cdot,1)$ is disjoint from $f[X]$ and meets every orbit in $X$. The range of $f$ is coded by partitioning its domain according to the first implementing finite permutation, as in lines 510–515 of the paper. Consequently $X\setminus f[X]$ is a coded complete section in the sense of meeting each orbit.

Take $X$ to be the finite-permutation saturation of the given universally null event. It is universally null by coded numerical additivity. The proposition supplies exactly the injection used at lines 626–637. Now Lemma 5.2 and Proposition 5.1 give the conclusion as in the text. The construction uses the **numerical** Bernoulli laws to prove existence of the injection and never assumes a numerical representation of the qualitative order.
