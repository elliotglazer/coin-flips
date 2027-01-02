# Obstacles to a second Fubini law in the packed class

1 January 2027. SL0. This gives restrictions on any second law. The existence question remains open here.

## 1. A separator that survives changes on whole rows

Work internally in the class $D$ of [Closed class](../../chang/closed-class/closed-class.tex), with $T=2^\omega$, $K=2^T$, $+$ denoting XOR, and $\mu$ the prescribed Fubini probability on $K$. Write $\tau$ for the countable marginal. Suppose $\nu$ is a *different* Fubini probability on the same sites, defined on all events. Both laws are invariant under all fixed masks and all permutations and have the two section identities on splitting into two copies. The only extra inputs for §§1–3 come from [IV, Consequences](../../../../papers/iv-strong-coin-flipping/consequences.tex), in particular its last transfer theorem, via SCFA.

* The countable marginal of $\nu$ must be $\tau$, by uniqueness of the translation-invariant total probability on $T$. In particular $\tau$ commutes on arbitrary events with each of $\nu,\mu$, by taking one marginal in a disjoint splitting. We do not assume the two board laws commute.
* The $\mu$-null ideal is closed under wellordered unions. Suppose a family of events is indexed by an oriented set embeddable in $K$, and each event remains $\mu$-null after any fixed overwrite on wellorderably many sites. Its union is $\mu$-null. An orientation chooses one of each pair of distinct elements. This input concerns the prescribed law only.

Fix address bijections identifying $T^2$ and $T\times\omega$ with $T$. For either board law, placement via any injection of $T$ into $T$ preserves the law. Indeed an injection with complement of size $T$ works by splitting and permutation invariance. Postcompose any injection by one of that kind. Both the latter map and the composite now work. Thus if we split a board $y$ into rows $y_r\in K$ for $r\in T$, each is a copy. Similarly for a countable split, where indicators on distinct copies are pairwise independent for arbitrary fixed tests.

Choose an event on which the probabilities differ. Test its limiting frequency on a countable split for equality to its $\nu$-probability. The resulting event $A\subset K$ has $\nu(A)=1,\ \mu(A)=0$. This uses Chebyshev's inequality on square lengths, summability and interpolation between squares, for each law separately.

For $B\subseteq K$ put
\[
             \mathcal R B=\{y:\tau\{r:y_r\in B\}=1\}.
\]
Then $N=\mathcal R A$ again has $\nu(N)=1,\ \mu(N)=0$ by the two commutations with $\tau$. Membership in $N$ is invariant under changing the board on **any $\tau$-null set of whole rows**, with arbitrary changes inside those rows. In particular it is invariant under every wellorderable edit since the projection of a wellorderable set is wellorderable, and a wellorderable set of reals is $\tau$-null. The same assertions hold for every translate of $N$. This permits the use of the oriented union assertion.

The operation can be iterated any finite number of times, using a fixed iterated splitting. One may use any probabilities on $T$ commuting with both laws in place of $\tau$. To ensure invariance under wellorderable edits take ones vanishing on all wellorderable sets. Images of $\tau$ under injections suffice.

## 2. A whole family of candidate rows at once

Let $\sigma$ be a total probability on any set $Z$ commuting with $\mu$ on all tests. It need not commute with $\nu$. For $z\in Z$ let a pool of candidates consist of boards
\[
                    f(z,r,i)\in K,\quad r\in T,\ i\in I.
\]
Here $I$ is allowed to be an ordinal union of images of oriented sets embeddable in $K$. Include the parametrizations as needed, or argue for each piece separately. The table $f$ is arbitrary. In particular $I$ may include all words on an ordinal below $\omega_2^D$, by comparison at the first difference and the available embedding of that ordinal into $T$. We can include all such lengths by the ordinal union.

**Separation theorem.** There are a single $g\in K$, a $\nu$-conull class $C$ of boards and a $\sigma$-conull $Z_0\subseteq Z$ such that for every $y\in C$ there is a $\tau$-conull set of $r$ with
\[
       \tau\{s:(y_r)_s=f(z,r,i)_s\}<1
                 \qquad\text{for every }z\in Z_0,\quad i\in I.       \tag{1}
\]
The inner equality concerns the *whole* subrow. The lower bound on the disagreement mass need not be uniform.

**Proof.** Fix $z$. For each $r,i$ the test $g+f(z,r,i)\in N$ is $\mu$-null and remains so after any fixed wellorderable overwrite of $g$, by §1. For each allowed oriented parametrization the product with $T$ still admits an orientation, comparing the real first, and embeds into $K$ by coding. The union assertion followed by wellordered null closure thus gives
\[
                  \mu\{g:(\exists r,i)\ g+f(z,r,i)\in N\}=0 .
\]
By commutation fix $g$ for which the avoidance holds simultaneously at all $r,i$ for each $z$ in a single $\sigma$-conull set $Z_0$. For each fixed $r$, $\nu$ gives $g+y_r\in N$ probability one by translation invariance. Commute $\nu$ with $\tau$ to get a $\nu$-conull $C$ on which this holds for $\tau$-almost all $r$. For such an $r$ equality outside a $\tau$-null set of subrows with any candidate would force membership for that shifted candidate as well, a contradiction. This proves (1).

The conclusion is independent of a choice of coupling between $y$ and $z$. Even under a partial joint law whose marginals are absolutely continuous with respect to $\nu$ and $\sigma$, respectively, almost surely one cannot find a candidate separately at each of a positive $\tau$-mass of rows, up to arbitrary changes on a $\tau$-null set of subrows. Nor is any uniformization of a successful choice used. One can vary the candidate anew after seeing the entire output and the row. In (1) the good rows can even be chosen before seeing $z\in Z_0$.

Apply the result also to each fixed further finite depth, coding a tuple of row indices into $r$ and using the law of independent $\tau$ copies on those indices. This law commutes with $\nu,\mu$ by the common countable marginal and splitting. It can be used as the outer row law in the last step of the proof. Thus at almost every path to that depth the leaf board disagrees with **all** candidates on a positive mass of next-level subrows. One can impose countably many such conclusions by intersection. There is no assertion about an infinite path or a limit of these lower bounds.

## 3. Consequences and scope of the restriction

A second law is singular to *every* law commuting with $\mu$. For instance take $Z=K$ with any such law $\sigma$, and $f(z,r,0)=z_r$. Then $C$ and $Z_0$ are disjoint. In fact (1) rules out the following more flexible mechanisms.

* Any sampler from the prescribed board, or a family of its samplers indexed as in §2, even with a new choice of sampler at each row. One may overwrite an arbitrary wellorderable set of coin sites in each such row. These sets may depend on every variable. A wellorderable set projects to a $\tau$-null set of subrow indices.
* Common random data from any law commuting with $\mu$, including finite iterated draws from commuting-with-$\mu$ laws. For the latter, move the $\mu$ integral through the other integrals successively. The other laws need not commute with each other. Ordinary functions of the whole source and additional candidate indices of the allowed form are already included in the proof.

The same $g,C$ can be used for a supplied family of source laws and tables with a further index of the allowed kind. For each source, the set of $g$ where the avoidance probability is less than one is $\mu$-null by the first commutation in §2, and invariant under wellorderable changes by §1. Apply the oriented union assertion again and take the very same $C$ for that $g$. Each source has its own conull set $Z_0$. This rules out mixtures using arbitrary mixing weights on such indices when one samples the chosen source with its specified law or a dominated law. It does not say that a data-dependent selection of an exceptional source outcome preserves its conditional law.

## 4. A further restriction in the symmetric presentation

Here is a separate, external test of sampling proposals. Use the actual symmetric model $S$ of the classifier before the final hull collapse in [Closed class](../../chang/closed-class/closed-class.tex), with its designated sample labels, and write $B$ for its board set. In $S$ the prescribed law agrees with the fresh frequency law. The test applies also to any inner family of events on the same boards for which the prescribed values are the restrictions of those in $S$, with the same fixed masks and row codings. For this test one does not need an extension of an alternative law to all events of $S$.

Suppose a $\mu$-null test $N$ in that family has value one under an alternative translation-invariant law. This always happens for two distinct Fubini laws by §1. Fix a small support $J,P$ for the name of $N$, enlarging to include any localizing condition and setting the name empty off that condition. For each fresh designated field $g_i$ outside $J$ one has
\[
                        N+g_i\text{ has alternative mass one}.       \tag{2}
\]
However, in the symmetric forcing, *no* board name supported with tags omitting $i$ can belong to $N+g_i$ on a nonzero piece. Indeed if $x$ has such a support, $N+x$ is still $\mu$-null, and $g_i$ is fresh over its support. By IV's total probability calculation, the ground mass of the Boolean $[\![g_i\in N+x]\!]$ is the expectation of the frequency value of $N+x$, hence zero. Strict positivity makes that Boolean zero.

In particular, for each fixed board realized in the symmetric extension,
\[
                  \{i\notin J:x+g_i\in N\}
\]
has size at most the size of a small support, as measured externally before collapse. Pick any one name of $x$ and one support of it. The displayed indices must occur among those tags. There is no simultaneous choice of names in the symmetric model in this argument.

This excludes a direct attempt to change the law by a second supply of fresh diagrams. More precisely, take a fixed small background support, then a fresh $i$ outside both that support and $J$, and present the test (2) with $i$ also in its data. If candidate draws are given by names using only the fixed background, original raw slots and new diagrams disjoint from the test support, then **every** draw fails (2). This includes cases where extra auxiliary tag types were picked for the particular test, provided their closed supports still omit $i$. It prohibits recovering the alternative probability by frequencies on those draws, or by attributing mass only to their possible values. One may even add arbitrary wellorderable errors if $N$ is chosen as in §1. By contrast a proposal using the actual tag $i$ in the draw's closed support, for instance as a predecessor in the auxiliary memory, is not excluded by this argument.

For the last calculation the equality of prescribed values on common events can be used whenever the inner model has a correct record also correct in the outer model and the same three lower sorts. The rational-cut formula of IV uses only those sorts once the record and event are supplied. Equivalently one may restrict the test to an event known to be null for the symmetric probability.

One cannot now intersect (2) automatically across a long *external* list of labels. A wellordered list of those designated fields longer than a small support is not provided inside the symmetric model. This is precisely the failure of the attempted cardinal contradiction from these support bounds. Neither the direct test nor (1) proves that every possible second law has a sampling presentation of the excluded forms.
