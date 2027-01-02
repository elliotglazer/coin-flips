# Proof checks and an extension to biased boards

These are new mathematical notes on the exact substitution argument. The letters G, R, T, F and B refer to the [historical proof inventory](INVENTORY.md). The draft [bias.tex](bias.tex) develops T 317–378 beyond the single-bit application by removing any need to index the active rows in the original board.

## Which symmetries are needed

Let $S\times\omega\cong S$ with a given bijection. Suppose $A_j$ are autonomous tests with interior probabilities on prescribed pairwise disjoint $P_j\subseteq S$. The joint source for all auxiliary digits in all rows is
\[
   \{(s,n):s\in P_j,\ n\in\omega,\ j\in J\}\ \subseteq S\times\omega .
\]
The set expression takes the union over $j$. There is no multiplicity in the first coordinate. Choose a numerical encoding of finite tuples, and at each row reserve independent trial copies by this encoding. Index types include word histories, candidates, digits of priorities, shift words, the two trial sequences and ordinal positions in those sequences. The shift groups are finite cyclic free products with numerical names for letters. Each new digit is formed by the first disagreement of two fresh streams of trials of the row event. For a fixed row of parameter $q$, the same-digit tie probability through $n$ trials is $(q^2+(1-q)^2)^n$. It tends to zero. The source sets for all tie events for distinct digits are pairwise disjoint, so autonomous completeness gives simultaneous success.

A fixed bitwise translation on the outputs lifts to interchanging trials of prescribed pairs. A within-row permutation of these digits lifts to reindexing entire pair sequences. An injection of digits is handled by the split law. The same statements hold on any subarray and across any finite collection of separately allocated raw and fair arrays, by the section identities on the source coordinates. Every word-history table in G 217–238 is indexed inside a single row. Its priority ties are still autonomous across the different histories. The two return passes use finite permutations of copies of the same mixed packets at that row. The finite group averaging argument operates in the same way. Its auxiliary shift has the required finite-list independence and full shift invariance. These are the only hypotheses applied to this shift.

Given two rival row families, produce their fair arrays separately from disjoint copies of $S$. For any event $D$ of arrays of streams and their independent fair outputs $U,V$, integration of $1_D(U+V)$ first in $U$ gives the probability for $U$, and first in $V$ gives that for $V$. Hence the comparison law is independent of the family. No point of an individual block was chosen. The deterministic rows were removed by autonomy before this construction. For indices in $S$ itself one can use the same construction on the singleton tests when $0<p<1$, obtaining the reference law $\lambda$ on $2^S$.

This argument does not authorize a continuum of auxiliary positions at each point of an arbitrary $S$. In particular one cannot carry the proof of G 1116–1226 over unchanged. T 398–437 gives the needed workaround for *approximable* observations by extending finite bad-word classes dyadically and recovering the input via a single triangular permutation.

## The two directional averages

In G 827–886 let $v_i=Pf_i$, $p_i=\mathbb E f_i$, $s=p_kv_i$, $t=p_iv_k$. Both $s$ and $t$ are $H$-invariant and bounded below by $c=\delta^2$. Write $\rho=2/\sqrt m\le c^2/4$ and $\eta=c/2$. If $a,b\le\eta$ the intersection has mass at most $(\eta+\rho)\max(a,b)$, at most $c$ times the union mass. Using equal means, complementation interchanges $s,t$ and reduces the opposite corner to this one. Otherwise put $r=\max(a,b)$ and $d=\min(a,b)$. When $r\le1/2$ the quantity $r+d(1-2r)$ is at least $r\ge\eta$. If $d\ge1/2$ use the complementary argument. When $d\le1/2\le r$ it is at least $1/2$. These cases justify the middle lower bound $a(1-b)+b(1-a)\ge\eta$ without any comparability assumption.

Send supplies $\int_Ds$ from the $L$-invariant atoms to demands $\int_Ct$ at the $H$-invariant atoms with capacities $\int_{C\cap D}(s+t)$. The resulting $u$ satisfies $Pu=t$ and $Qu=Qs$. Define $r_{ik}=u-t$ for $i<k$, and $r_{ki}=-r_{ik}$. In both orders,
\[
   r_{ik}\le p_kv_i,\qquad Pr_{ik}=0,\qquad
   Qr_{ik}=p_kQv_i-p_iQv_k .
\]
Consequently $z_i=v_i-\sum_{k\ne i}r_{ik}\ge p_iv_i$ and $Qz_i=p_i$. The sign and side of each flow matter. Reversing only the supplies would not prove this. The finite-degree shift estimate is needed only on cylinder tests. When passing to the limit the test $Pz_n-Pf$ is itself a cylinder function. This removes any appeal to density of cylinder functions for a full-domain law.

## Inverting the return operation and finite averaging

In G 939–970 the original packet is at the first position in sequence zero, at the identity group word. Let $S$ be the change which cycles the designated sequence, then interchanges the two sequences according to the selector. At a fixed selector it is a bijection. If $a$ is the original report, the matched test on auxiliary stream $V$ for frozen packet array $R$ is $a(S(R,V))$. The comparison chart $J_0$ sends this test to the interval sampler for $f(R)$. Thus at the original input the chart must be $J_0S^{-1}$. Applying $S$ itself in place of $S^{-1}$ need not work, since the cyclic amount can have order greater than two.

For a finite group average put $S_1(R,V,U)=(h_U R,V,U)$. If the chart on streams sends $(V,U)$ to $(V',U')$ at frozen input $R_0$, it matches the threshold tests for $a(h_U R_0)$ and $b(h_{U'}R_0)$. For input $R$ set $R_0=h_U^{-1}R$. The new output is $(h_{U'}R_0,V',U')$, so $S_1J_1S_1^{-1}$ has the required direction. In particular fixing $h_U$ on the last step would give the wrong output where $U'$ selects a different element. None of these steps uses a simultaneous disintegration of a positive-probability event for every vector.

## A limitation of countable weighted averages

A possible replacement for the finite group averages in the countable-label case would be to mix countably many law-preserving moves $h_r$ with fixed weights $w_r$. For an arbitrary report $L$ with infinitely many positive probabilities $p_i$, put
\[
    f_i(x)=\sum_r w_r\,1_{\{L(h_rx)=i\}}.
\]
This construction cannot supply a uniform upper bound $f_i\le C p_i$ even with $C$ allowed to depend on the row. Indeed choose $r$ with $w_r>0$ and then $i$ with $0<p_i<w_r/C$. On an event of probability $p_i$ we have $f_i\ge w_r$. Hence this particular shortcut to the pair-flow proof fails. A continuum of masks avoids the atom argument but then finite decision in the mask parameter would require a separate proof. Equality of cylinder probabilities alone cannot replace it, as in the null-range example G 2236–2255. This obstruction is about the method and does not disprove unrestricted integer substitution.

A second tempting shortcut is to increase deterministic cutoffs independently in each row. For countably many specified rows one can allocate a summable total error budget to truncations. For a continuum of independent copies of one unbounded report, even a *fixed* arbitrarily large cutoff fails somewhere with probability one, by looking at just a countable sequence of distinct rows. An assertion of uniform small error per row alone is inadequate.

## Influence, sampled supports and the order of conditioning

The random grid in F 319–392 is applied to a section $P_w(X_A)$, not to a jointly selected arbitrary subset of the grid. At fixed grid the field $X_A$ has the original law by a fixed coordinate injection, so it is independent of the grid in both orders. One may freeze $X_A$ and eliminate the exceptional grid sets for all $w$ in its one small output. At $j\in A\setminus B$ one then freezes everything outside the changing part of the grid row. Now the other output $U(X_B)$ is fixed, so its small-union property applies to the Boolean observation of membership for each $w\in U(X_B)$. The two uses of smallness are on different frozen inputs.

For the parameter extension of the retained-row method, take a real-indexed collection of copies of the trial array. Subtract the intersections with all other outer rows. For each outcome the surviving outer supports are disjoint, and the set of active outer indices for the additional observable is small. A positive subset of the stream space admits an injection from the real index set by the diffuse-sample proof. Thus the active set is null in the stream law. Fubini over a stream index and exchangeability of the outer rows give inactivity at any one fixed outer index almost surely. Freeze the surviving supports before freezing their exterior. Then the additional parameter is almost surely constant on the remaining fillings. Apply the centered variance argument to disjoint retained inner rows. In the opposite order, with the tested field fixed, one witness of failure suffices. There is no assertion that every inner row survives simultaneously.
