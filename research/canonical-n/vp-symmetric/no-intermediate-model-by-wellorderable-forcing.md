# No intermediate model over determinacy by wellorderable forcing

29 December 2026. A Fubini measure on boards supplies a subset of the old reals splitting every old set of positive measure, even if the old sets of reals are far from wellorderable. This excludes **arbitrary wellorderable set forcing** over a determinacy model. It complements the metric argument for probability algebras (earlier study outside this selection). Here the forcing has no assumed probability.

## 1. A splitting theorem

Work in ZF with a total Fubini measure $\mu$ on boards $A\subseteq T=2^\omega$. Let $Y\subseteq T$, and suppose $\mathcal D$ is an algebra of subsets of $Y$ with a finitely additive probability $p$. Assume it includes the cylinder traces $Y\cap[s]$ for finite binary strings $s$, that $p(Y\cap[s])=2^{-|s|}$, and that traces of clopen sets are dense in the pseudometric of $p$. Neither $\mathcal D$ nor its dense subalgebra needs to be all of $\mathcal P(Y)$.

**Theorem.** For $\mu$-almost every board $A$, both $A\cap Y$ and $Y\setminus A$ have inner $p$-measure zero. Thus every positive member of $\mathcal D$ meets both sides, and in fact each side has outer measure $p(E)$ within each $E\in\mathcal D$.

For $U\subseteq Y$ put
$$
                 p_*(U)=\sup\{p(E):E\in\mathcal D,\ E\subseteq U\}.
$$
The key point is that for **any finite partition of $Y$ in $\mathcal D$**, this inner measure adds exactly over its cells for an arbitrary argument $U$. Intersect a member of $\mathcal D$ inside $U$ with the cells for one inequality. For the other inequality take finitely many near maximizers and use their union. Also $p_*(U)+p_*(Y\setminus U)\leq1$. Full additivity on arbitrary disjoint sets is unnecessary.

Fix a clopen $C$ and let $X_C(A)=p_*(A\cap Y\cap C)$. This random variable is measurable since the board measure is total. Complementation of $A$ preserves the law, so
$$
                       \mathbb E X_C\leq \tfrac12 p(Y\cap C).
$$
Split by the length $n$ cylinders. The summands are independent in pairs since they depend on disjoint coordinates. This is immediate from Fubini after embedding the relevant blocks in distinct copies of the board as in the bisection proof (earlier study outside this selection). Each summand is bounded by $2^{-n}$, so
$$
                          \operatorname{Var}X_C\leq 2^{-n}
                              \qquad(n<\omega).
$$
Consequently $X_C\leq p(Y\cap C)/2$ almost surely, simultaneously for all clopens and for the complements of boards by countable additivity.

If $E\in\mathcal D$ has $p(E)>0$ and is contained in such a board, take a clopen $C$ with $p(E\triangle(Y\cap C))<p(E)/4$. Then $p(E\cap C)>3p(E)/4$ and $p(Y\cap C)<5p(E)/4$, contradicting the bound on $X_C$. The same applies to the complementary board. The outer assertion follows by taking relative complements. $\square$

## 2. Wellorderable forcing

Let $M\models\mathsf{ZF}+\mathsf{DC}+\mathsf{AD}$ be transitive and put $Y=(2^\omega)^M$. Use as $\mathcal D$ the set of all ground subsets of $Y$ and as $p$ their ground fair coin measure. Its hypotheses in §1 continue to hold in every transitive outer model of ZF by the original clopen approximations. There is no need to assume that all the external countable sequences of ground measurable sets are in $M$.

Suppose $G$ is generic over $M$ for a set forcing $P$ wellorderable in $M$ and $M\subseteq S\subseteq M[G]$, where $S$ is transitive and satisfies ZF. The ground algebra and probability belong to $S$. A Fubini measure on boards in $S$ would give $A\subseteq Y$ in $S$ with no positive old subset in either $A$ or $Y\setminus A$. Choose a ground name $\dot A$ and define in $M$ for $q\in P$
$$
 E^+_q=\{y\in Y:q\Vdash\check y\in\dot A\},\qquad
 E^-_q=\{y\in Y:q\Vdash\check y\notin\dot A\}.
$$
For each $q\in G$ both are null, by the property of $A$. But in $M$ the union of **all the null sets among** $E^\pm_q$, for all $q\in P$, is null. Indeed wellordered unions of null sets are null in $M$ by determinacy and Fubini on the square of the real Cantor space. If a shortest initial segment has positive union, comparing the first covering ranks on its square gives opposite iterated values. Take a ground real outside this null union. Some $q\in G$ decides its membership, a contradiction.

Thus no such $S$ has a Fubini measure on boards. It is enough that **each individual subset of $Y$ in $S$ belongs to some wellorderable-forcing extension of $M$**, even allowing the extension to vary with the subset. The proof tests just the one set $A$. No preservation of reals, regularity of $\omega_1$ in $S$, or symmetry assumption was used.

## 3. Scope

The proof applies to any ground with a probability as in §1 whose null ideal is closed under wellordered unions in that ground. Wellorderability is required in the ground, so a countable ground seen from outside is no counterexample. An ordinal-indexed random algebra may have wellorderable metric density without any wellorderable forcing presentation. The companion metric argument covers that case separately.

In the canonical-model problem, if $N$ has determinacy and a same-real outer model of $N$ satisfies strong coin-flipping, it therefore contains a board which is in **no** extension of $N$ by a forcing wellorderable there. This conclusion also applies to any encoding from which the board can be recovered over $N$. It is entirely consistent with set capture by an arbitrary set forcing of $N$. In particular one cannot replace a set forcing in that argument by an ordinal presentation merely because the choice host can enumerate the forcing.
