# Adding an ordered cover without changing a prescribed rank

Working proof, 2 January 2027. This is a direct construction for the [separation between chains, quotients and arbitrary ordered families](ordered-quotients.md). It is independent of the invocation of structural conservativity there. The use of disjoint orbits of high subsets follows [Glazer's Kinna–Wagner coding argument](https://mathoverflow.net/questions/301773/does-foundation-increase-the-strength-of-second-order-logic/506933#506933). Here ground cosets label stabilizers.

**Proposition.** Let $V$ satisfy ZFC. Let $(B,\Gamma,\mathscr F)$ in $V$ be a symmetric system on a complete ccc Boolean algebra. Fix a regular uncountable cardinal $\delta$. Assume that $\mathscr F$ is a normal filter of subgroups closed under intersections of fewer than $\delta$ members, and that the stabilizer of each $b\in B$ belongs to $\mathscr F$. Let $M$ be the symmetric model in $V[G]$. For each ordinal $\alpha$ there is a symmetric model $N$ of ZF over $V$, in a further set-forcing extension, with

$$
 M\subseteq N,\qquad V_\alpha^N=V_\alpha^M,\qquad
 N\models\mathsf{DC}_{<\delta}+\mathsf{SVC}(\mathcal P(\lambda))
            +\mathsf{KW}_1^*
$$

for some ordinal $\lambda$. In fact $N$ contains all sequences of length below $\delta$ from any one of its sets taken in the final full extension.

The classifier meets the hypotheses at the ground successor of the continuum by [Paper IV, the support filter](../../../../papers/iv-strong-coin-flipping/model.tex#L929-L950) and [supports of Booleans and short sequences](../../../../papers/iv-strong-coin-flipping/model.tex#L1035-L1059).

## The product system

Work in $V$. Take a set $U$ of old hereditarily symmetric names, closed under $\Gamma$, sufficient to represent every member of $V_\alpha^M$. Build these domains starting with the empty set, taking at each successor all symmetric Boolean names with domain contained in the preceding set and taking unions at limits. For coverage replace any old name for a subset at a successor stage by its membership table on the preceding domain. Equivariance keeps its stabilizer.

Let $J$ be the disjoint union of the coset spaces $\Gamma/A$ for $A\in\mathscr F$, with left translation. The point $j_A$ of the $A$-summand given by the identity coset has stabilizer exactly $A$. Choose a regular cardinal $\lambda$ above $\alpha,\delta,|B|,|J|,|U|$. Use the product of $B^+$ and

$$
 Q=\operatorname{Fn}_{<\lambda}(J\times\lambda,2)
$$

ordered by extension. Write $H$ for the $Q$-generic filter and $h_j$ for column $j$ of its union. Use the group of all ground masks $c:J\times\lambda\to 2$ together with $\gamma\in\Gamma$, acting on $B$ by $\gamma$ and on $Q$ by permuting columns by $\gamma$ and then adding $c$ modulo two on the permuted domain. Write $g=(c,\gamma)$. The induced action on column names gives $g\dot h_j=\dot h_{\gamma j}+c_{\gamma j}$ up to forced equality.

Generate the support filter by

$$
 U(A,D)=\{(c,\gamma):\gamma\in A,\quad
 \gamma\upharpoonright D=\mathrm{id}_D,\quad c\upharpoonright(D\times\lambda)=0\},
 \qquad A\in\mathscr F,\quad D\in[J]^{<\delta}.
$$

Conjugation by $(c,\gamma)$ sends this subgroup to $U(\gamma A\gamma^{-1},\gamma D)$. The extra mask terms cancel on $\gamma D$. Intersections of fewer than $\delta$ basic supports use the intersection of the groups and the union of the column sets. This is a normal filter of the required completeness. Its symmetric model $N$ satisfies ZF. The usual proof by restricting the forcing relation to hereditarily symmetric names applies to this set system. Lifting old names with trivial second coordinate gives $M\subseteq N$.

## Preservation of rank

Let $\tau$ be a product name supported by $U(A,D)$. For $q\in Q$ form the ground set

$$
 T_q=\{(b,\sigma)\in B^+\times U:(b,q)\Vdash\ \sigma\in\tau\},
$$

using ordinary product forcing and the lifted name on the left of the membership sign. Densely in $Q$, $T_q$ is unchanged by every further strengthening of $q$. Indeed run through the fewer than $\lambda$ pairs. At each step put the pair into the table by strengthening the second coordinate if possible, leaving the first coordinate fixed. Otherwise it can never enter. Closure in the choice ground supplies all lower bounds.

Take such a $q\in H$. Put $A'=A\cap\operatorname{Fix}_\Gamma(D)\in\mathscr F$, using the coset stabilizers and completeness. For $\gamma\in A'$ take a ground mask $c$ zero on $D$ making $gq$ compatible with $q$. The two conditions already agree on their common domain in these columns, and all other conflicting bits can be flipped. By equivariance $T_{gq}=\gamma T_q$. Both tables are stable below their respective conditions, so a common extension gives $\gamma T_q=T_q$.

Consequently $T_q$ read as a $B$-name (joining coefficients for the same $\sigma$) is hereditarily symmetric for the old system. Its value is $\tau^{G,H}\cap\{\sigma^G:\sigma\in U\}$. For the nontrivial inclusion, if $\sigma^G\in\tau^{G,H}$, the truth lemma gives a witnessing product condition in $G\times H$. Strengthen its second coordinate in $H$ below $q$. Stability puts the same Boolean and $\sigma$ into $T_q$. This proves that $N$ has no new subset of $V_\alpha^M$. Induction on ranks now gives the claimed equality.

## Dependent choice

Let $X=\dot X^{G,H}\in N$ with a hereditarily symmetric name. In the full extension choose, for each term of a sequence in $X$ of length $\xi<\delta$, a name from the ground set $\operatorname{dom}(\dot X)$ with that value. The empty case is immediate.

Read the product as $V[H][G]$. The $<\lambda$-closed forcing $Q$ adds no sequences of ground objects of length below $\lambda$. In particular $B$ is still ccc in $V[H]$. In $V[H]$ present the sequence of names by $\xi$ countable maximal antichains in $B$ with labels from $\operatorname{dom}(\dot X)$. Use a default label off the Boolean part on which the sequence has the required type. The entire labelled system belongs to $V$ since it can be enumerated by fewer than $\lambda$ ground objects.

Mix the product names on the corresponding Boolean pieces in the first coordinate. A common support exists for all chosen names and all the Boolean coefficients, by the stabilizer assumption and completeness. The name for the sequence of mixtures is thus hereditarily symmetric and gives the required values. This proves the closure assertion. Any dependent choice construction on $X$ of length below $\delta$ can be performed in the full extension, since each partial history, and eventually the whole history, belongs to $N$.

## Coding the values of arbitrary names

Each column name is hereditarily symmetric using its single column. If $g=(c,\gamma)$ and $g'=(c',\gamma')$, then $g\dot h_j$ and $g'\dot h_j$ are forced different whenever the column indices differ or the masks on their respective columns differ. For different indices one can force disagreement at a fresh position below $\lambda$. For equal indices distinct masks already force disagreement.

Given a hereditarily symmetric name $u$ with support $U(A,D)$, let $t_u$ list the column at $j_A$ followed by the columns of $D$ in a fixed ground enumeration of length below $\delta$. Its name is hereditarily symmetric. Equality of $gt_u$ and $g't_u$ at any generic implies that $(g')^{-1}g$ belongs to $U(A,D)$. Indeed, equality at the first entry implies $(\gamma')^{-1}\gamma\in A$. At each $j\in D$ one has $\gamma j=\gamma'j$ and $c_{\gamma j}=c'_{\gamma'j}$, so the relative action fixes $D$ pointwise and has zero mask there. Hence the two translates of $u$ have the same value.

For any nonempty $Z\in N$ enumerate in the ground the domain of a hereditarily symmetric name for $Z$ by $(u_\xi)_{\xi<\beta}$. Choose supports there. Form the name with all pairs

$$
 ((\xi,gt_{u_\xi}),gu_\xi)
 \qquad(\xi<\beta,\ g\text{ in the product group})
$$

given weight one. This name is invariant under the entire group and all its entries are hereditarily symmetric. Its value in $N$ is a partial function by the equality test above. Restrict its range to $Z$. The identity translates already give every member of $Z$. A tuple of length below $\delta$ of subsets of $\lambda$ has a single subset of $\lambda$ as code, using a ground pairing and a length marker. With one default value we obtain in $N$ a surjection $\beta\times\mathcal P(\lambda)\to Z$. This proves the stated instance of SVC. Coding the ordinal coordinate separately by a singleton on a disjoint ordinal gives $\mathsf{KW}_1^*$. $\square$

## The two models

Apply the proposition to the symmetric classifier with $\alpha\ge\omega+\omega$. Its $T$, $K$, event space, prescribed law and ideals are preserved, as are all finite-order arithmetic sentences, including each fixed instance of SCFA true there. The ordinals $h(T)$ and $\Theta$ are unchanged because injections and surjections here are witnessed by well-orders and prewellorders on sets of reals. Their order types are absolute. In particular $\Theta=\delta$ and $\mathsf{DC}_{<\Theta}$ still holds.

In $M$, $\mathcal I_\kappa$ is closed under unions indexed by every set with choice on pairs. In $N$ there is a linearly ordered cover of $K$ by singletons, as $\mathcal P(\lambda')$ for some ordinal $\lambda'$ maps onto $K$. The ideal fails unrestricted ordered closure in $N$. The indexing family of singletons may repeat values. Its range need not inherit the linear order. All its chains still have unions in the ideal there by the argument in [the companion note](ordered-quotients.md). This also distinguishes $\mathsf{SVC}(K)$ from SVC with an unspecified witness for this application.
