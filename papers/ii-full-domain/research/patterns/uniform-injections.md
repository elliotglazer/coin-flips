# Uniform ordinal injections and the first power sets beyond the reals

1 January 2027. Working proof in ZF and relative consistency argument. This note concerns the cardinal step in the partition principle question. It does not decide the compatibility of that principle with invariant volume.

Write $h=h(\mathbb R)=\aleph(\mathbb R)$ for the least ordinal not injecting into the reals and $\Theta$ for the least nonzero ordinal which is not a surjective image of the reals. We identify $\mathbb R$ with $\mathcal P(\omega)$. Always $h\le\Theta$, since an injection of a nonzero ordinal into the reals admits a left inverse.

## The uniform hypothesis up to the Hartogs number

**Lemma.** Suppose one family $\langle f_\alpha:\alpha<h\rangle$ gives injections $f_\alpha:\alpha\to\mathbb R$. There is a largest well-orderable cardinal $\lambda$ injecting into the reals. Put $\kappa=\operatorname{cf}(\lambda)$. Then
\[
  h=\lambda^+,\qquad
  h\hookrightarrow{}^\kappa\lambda\hookrightarrow\mathcal P(\kappa).
\]
The first injection can be chosen with pairwise eventually different values. In particular $\kappa$ is regular uncountable.

**Proof.** The union $W$ of the ranges is well-orderable. Order its members by their least occurrences in the lexicographically ordered set of pairs $(\alpha,\xi)$ with $\xi<\alpha<h$. Put $\lambda=|W|$. Then $\lambda<h$ and composing with one bijection $W\to\lambda$ gives injections $e_\alpha:\alpha\to\lambda$ simultaneously. Consequently $h=\lambda^+$.

Fix an increasing cofinal sequence $\langle\gamma_i:i<\kappa\rangle$ in $\lambda$. The terms may be ordinals. For $\alpha<h$, recursively set
\[
 g_\alpha(i)=\min\bigl(\lambda\setminus
       \{g_\beta(i):\beta<\alpha,\ e_\alpha(\beta)<\gamma_i\}\bigr).
\]
There are at most $|\gamma_i|<\lambda$ forbidden values. Given $\beta<\alpha$, every sufficiently large $i$ has $\gamma_i>e_\alpha(\beta)$, hence $g_\alpha(i)\ne g_\beta(i)$. To code a function in $\lambda^\kappa$, use $\lambda\hookrightarrow\mathcal P(\omega)$ and $\kappa\times\omega\cong\kappa$. If $\kappa=\omega$, this would inject $h$ into the reals. This proves the lemma.

## The uniform hypothesis up to the surjective bound

**Theorem.** If a single function assigns an injection $\alpha\to\mathbb R$ to every $\alpha<\Theta$, then there is a regular uncountable $\kappa<h$ such that $\mathbb R$ does not surject onto $\mathcal P(\kappa)$.

**Proof.** The hypothesis gives $\Theta\le h$, so $\Theta=h$. The preceding lemma gives $\kappa=\operatorname{cf}(\lambda)$ and an injection of $\Theta$ into $\mathcal P(\kappa)$. Its inverse on the range, extended by zero, is a surjection onto $\Theta$. A surjection from the reals onto this power set is therefore impossible. The same failure holds for every ordinal at least $\kappa$, by restriction. No choices of real codes from fibers were used.

**The least exponent for the injection is regular.** Let $\sigma$ be least such that $h\hookrightarrow\mathcal P(\sigma)$. We have $\omega<\sigma\le\kappa$. If $\sigma$ is singular, restrict a fixed witnessing list of subsets to increasing segments cofinal in $\sigma$. At each segment, order the distinct restrictions by first occurrence. Their order type is below $h$ by minimality, so the maps $e_\alpha$ label these restrictions by ordinals below $\lambda$ simultaneously. Each original subset can be recovered from its list of labels. Thus $h$ injects into $\lambda^{\operatorname{cf}\sigma}$ and hence into $\mathcal P(\operatorname{cf}\sigma)$, a contradiction. This part uses the hypothesis only up to $h$.

**Application to weak partition.** Choice for well-ordered families suffices for the theorem. It gives the family of injections below $h$, and a surjection of the reals onto $h$ would yield an injection by choosing from its fibers. Thus $\Theta=h$. See the [argument for ordinal-indexed choice from weak partition](../../volume.tex).

Under this choice hypothesis even the *least* infinite cardinal $\rho$ whose power set is not a surjective image of the reals is regular. Otherwise let $\delta=\operatorname{cf}(\rho)<\rho$ and take increasing initial segments $\gamma_i$ cofinal in $\rho$. Choose surjections $\mathbb R\to\mathcal P(\gamma_i)$ simultaneously by ordinal-indexed choice. For each $A\subseteq\rho$, that choice also supplies a sequence of reals coding the restrictions $A\cap\gamma_i$. Union therefore defines a surjection $\mathbb R^\delta\to\mathcal P(\rho)$. Since $\mathbb R^\delta\cong\mathcal P(\delta)$, this contradicts minimality.

## The distinction is necessary

**Counterexample.** Relative to ZFC one can have
\[
 \mathsf{ZF}+\mathsf{DC}_{\omega_1}+V=L(\mathbb R),
 \qquad h=\omega_2,
 \qquad \mathbb R\twoheadrightarrow\mathcal P(\omega_1),
\]
and a function giving injections of every $\alpha<h$ into the reals. Thus the conclusion can fail at *every* regular cardinal below $h$ under the first hypothesis.

**Coding.** Start in $L$. Fix an almost disjoint family $\langle a_\xi:\xi<\omega_1\rangle$ of infinite subsets of $\omega$, for example the sets of prefixes of distinct branches in the binary tree. We use the almost disjoint coding of [Jech, proof of Theorem 16.20, pp. 276–277](https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/16-iterated_forcing_and_Martins_Axiom.pdf#page=10) with the finite-intersection convention. For $A\subseteq\omega_1$, take the order $Q(A)$ on pairs $(s,F)$ with $s\in2^{<\omega}$ and $F\subseteq\omega_1$ finite. Extend the stem and enlarge $F$, placing no *new* ones in $\bigcup_{\xi\in A\cap F}a_\xi$, using the old $F$. The underlying set of conditions is independent of $A$.

The union $x$ of generic stems, identified with its set of ones, satisfies
\[
  A=\{\xi<\omega_1: x\cap a_\xi \text{ is finite}\}.
\]
Stem length is unbounded. For $\xi\in A$ it is dense to put $\xi$ into the restraint set. For $\xi\notin A$ one can put a new one arbitrarily far along $a_\xi$ by almost disjointness. Conditions with a common stem have a common extension for any finite list.

**Iteration.** Use finite support for $\omega_2$ stages. At stage $\eta$ let $\mathcal N_\eta$ in the ground be all nice $P_\eta$-names for subsets of $\omega_1$. Take the finite-support product indexed by $\mathcal N_\eta\times\omega_2$, using a copy of $Q(\dot A)$ at $(\dot A,j)$. Use the dense presentation in which a condition assigns actual pairs $(s,F)$ at finitely many coordinates $(\eta,\dot A,j)$. At successor stages this is dense by deciding the finite assignment in the earlier forcing. The ordering at a coordinate is tested by the stronger condition restricted to the earlier stages. Use names over this presentation throughout.

Any two conditions with identical stems on their common coordinates are compatible. Merge by taking unions of the restraint sets on the overlap and keeping the other coordinates unchanged. This works regardless of the truth values of earlier names. A finite-support delta system and thinning to common stems on the root give ccc, including at limits.

Let $G$ be generic and $M=L(\mathbb R)^{L[G]}$. Every subset of $\omega_1$ in $L[G]$ has a nice name using at most $\omega_1$ conditions, hence lives at a bounded stage. It is coded at a subsequent step. Consequently the fixed decoding map belongs to $M$ and surjects onto the *full* $\mathcal P(\omega_1)$ of $L[G]$. The family used for decoding belongs to $L$. The three models have the same cardinals, by ccc and the inclusions.

**The symmetry bound.** Fix a nice name $\dot r$ for one real. Take a set $D$ of coordinates containing the supports of its conditions. Close under all supports of conditions occurring in the names $\dot A$ at included coordinates $(\eta,\dot A,j)$. Countably many rounds suffice. Each such name uses at most $\omega_1$ conditions, so $|D|\le\omega_1$ in $L$.

The trace of a condition records the finite assignment on $D$. If conditions $p,q$ have compatible traces in the sense of identical stems on their common coordinates in $D$, some automorphism fixing $\dot r$ takes $p$ to a condition compatible with $q$. Indeed build the automorphism by stages. At stage $\eta$, lift the earlier automorphism $\pi$ by sending
\[
   (\eta,\dot A,j)\longmapsto
         (\eta,\pi\dot A,\rho_{\dot A}(j))
\]
for permutations of the copy indices, leaving the actual stem and restraint pair unchanged.
Nice names are permuted because all nice names were included. Names at coordinates of $D$ are fixed by induction. Fix the required copy indices there and move the finitely many other coordinates of $p$ at this stage away from $q$ and $D$. There are $\omega_2$ copies and at most $\omega_1$ forbidden indices per name. This preserves the ordering by equivariance of forcing. At limits take unions. The images now have only the allowed overlap.

Each sequence of reals in $M$ of length $\omega_2$ is definable in $L[G]$ from ordinals and one real $r$, by the constructible hierarchy over the reals. Fix the formula and ordinal parameters, and use the preceding $D$ for a name for $r$. For each $\alpha<\omega_2$ and $n<\omega$, take in $L$ a maximal antichain deciding the formula that bit $n$ of term $\alpha$ is one, using a default if the definition fails. Record its countable set of traces with their verdicts. The resulting sequence of records over $n$ is a code for $\alpha$'s real.

If two indices have identical codes, their reals agree. At each bit, take the deciding conditions for these two indices in $G$. Their traces have identical stems on the overlap. Transfer the second trace with its verdict to a condition on the first index's antichain by equality of the codes. By the symmetry bound a copy of this condition is compatible with the first decision and still forces its original verdict for the first index. Opposite verdicts are impossible.

There are at most $\omega_1$ possible traces in $L$, hence at most $(\omega_1)^\omega=\omega_1$ such codes by ground-model CH. The sequence cannot be injective. On the other hand $L$ already supplies a single family of injections $\alpha\to\omega_1\to\mathbb R$ for $\alpha<\omega_2$. Hence $h^M=\omega_2$. Restriction gives the desired surjections at every smaller cardinal. In particular $\Theta^M>\omega_2$, since order relations on subsets of $\omega_1$ code every ordinal below $\omega_2$.

**Closure.** Every $\omega_1$-sequence of ordinals in the extension is in $M$. The ccc bounds the possible values of each entry by a countable ground set, using one name and a condition forcing it to be such a sequence. Ground choice supplies simultaneous lists. The selected indices are coded by one subset of $\omega_1$. Every $\omega_1$-sequence of reals is likewise coded by a subset of $\omega_1$. The usual uniform coding of elements of $L(\mathbb R)$ by ordinals and reals now gives closure under $\omega_1$-sequences from the extension, choosing the codes there. This yields $\mathsf{DC}_{\omega_1}$ in $M$.

The counterexample assumes no partition principle or invariant measure. The missing choice in it can be seen explicitly. The constructible well-order codes for $\alpha<\omega_2$ have nonempty fibers under the real decoding map. A simultaneous choice from these fibers would inject $\omega_2$ into the reals.
