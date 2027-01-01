# Simultaneous stationary patterns on random rows

Working argument, 1 January 2027. Assume a Fubini law on the real positions as in [Part II](../../history/D5/SOURCES.sha256). We use its full section identities, invariance under permutations and arbitrary bit flips, and Lemma 4.1. We work in ZF. Put $T=2^\omega$.

Let $\nu$ be the law of a random array $X$ on $T\times\eta$, where $\eta$ is regular uncountable and injects into $T$. This product is equipotent to $T$. Block marginals are independent of the embedding by spreadability. Any two disjoint blocks obey both section identities on all sets. The induced law on $\eta$ is a Fubini law. Every well-orderable family of null events has null union.

For a tuple of distinct real labels $\vec r=(r_0,\ldots,r_{n-1})$ and $\epsilon\in2^n$, write
\[
 B(X,\vec r,\epsilon)=
 \{i<\eta:(\forall j<n)\ X(r_j,i)=\epsilon(j)\}.
\]
The case of an empty tuple gives all of $\eta$.

## First reduction using stationary partitions

The initial question took the least regular $\eta$ for which $T$ does not surject onto $2^\eta$. Here is a sufficient condition at that length. Suppose there are $\eta$ disjoint stationary subsets $S_i$ of $\eta$. For each finite arity $n>0$ fix a pattern $\epsilon$. Let $p$ be the probability that some tuple of distinct labels has $B(X,\vec r,\epsilon)$ nonstationary. For each board let
\[
   F_X=\{\{i:B(X,\vec r,\epsilon)\cap S_i
                  \hbox{ is nonstationary}\}:\vec r\hbox{ distinct}\}.
\]
This is an image of $T$ since tuples are coded by reals and there is a fixed default tuple. The one-row measure of $F_X$ is zero. Indeed $F_X+F_X$ and every nonempty finite union of translates of this sumset are still images of $T$. An element outside the relevant finite union gives the next disjoint translate of $F_X$. Thus there are arbitrarily large finite disjoint families, as in Theorem 12.2.

Fix any $Z\subseteq\eta$. Keep only the columns on $\bigcup_{i\in Z}S_i$. With probability at least $p$ some one tuple is bad on every retained $S_i$, since the full failure event implies this. For each such restriction take a witnessing tuple in that section. On a fresh completion its pattern meets each remaining $S_i$ stationarily almost surely. For a fixed tuple this follows by applying Theorem 14.2 successively to its finitely many independent words, then using the ordinal null union property over $i$. The completion probability is one for each such restriction. There is no need to select the tuple as a function of the restriction.

Consequently $\Pr(Z\in F_X)\ge p$ for each $Z$. Draw $Z$ independently with the one-row law. The two orders of integration give $p\le0$. The same argument works inside a specified stationary $D$ with a disjoint family of $\eta$ stationary subsets of $D$.

This does not supply the partition itself. The absence of atoms proved in Theorem 14.2 gives a splitting of each stationary set, with no simultaneous sequence of choices. The final choice of length $\kappa=\operatorname{cf}\lambda$ avoids this issue altogether.

## The first proof at the cofinality

Assume a simultaneous family of injections below $\Theta$. Use [the ordinal calculation](uniform-injections.md) to obtain $\Theta=\lambda^+$, $\kappa=\operatorname{cf}\lambda$ and eventually different $g_\alpha:\kappa\to\lambda$. Regularity of $\Theta$ follows from the simultaneous injections into $\lambda$, by the first covering index calculation of Lemma 15.1. For each fixed stationary $D\subseteq\kappa$ there is a family of $\Theta$ subsets $C_\alpha$ of $\kappa$ with pairwise differences stationary on $D$.

Indeed take a random auxiliary board on $\lambda\times\kappa$ and use its values on the graph of $g_\alpha$ for $C_\alpha$. For any fixed pair the two graphs are disjoint on a tail. There the difference has the fair law by conditioning on one graph and translating the other word. Theorem 14.2 gives stationarity on the tail inside $D$. The pairs form a well-orderable set, so a single auxiliary board works.

Prove the conclusion by induction on the tuple length $n$, for every fixed $D$. For $n=0$ this is the stationarity of $D$ itself. Fix $n\ge 1$, a pattern and a list of pairwise disjoint basic cylinders, one for each row. For each $\alpha$ flip the first cylinder's rows at $C_\alpha$, leaving the other cylinders unchanged. Call this shift bad for the board if there exists a tuple in those cylinders whose pattern is nonstationary on $D$ after the shift.

For each pair $\alpha\ne\beta$ apply the induction hypothesis on the stationary set $D\cap(C_\alpha\triangle C_\beta)$ to the last $n-1$ rows and the last $n-1$ target bits. All pairs are covered at once by Lemma 4.1. On the resulting conull event, a given tuple witnesses at most one bad shift. Otherwise, on the stationary part where the final rows succeed the two shifted first rows are complementary. This would cover a stationary set by two nonstationary sets.

For such boards the bad shifts are a partial image of the tuple space and are therefore bounded in the regular ordinal $\Theta$. Off that conull event set the bound equal to zero. An ordinal-valued random variable is countably concentrated by Lemma 4.1. Thus one fixed index bounds all bad shifts strictly almost surely. Translation back proves the result. Countably many finite cylinder lists and patterns exhaust the possibilities.

## What changed in the paper

[The proof in D6](../../history/D6/patterns.tex) strengthens the pair construction to a simultaneous family realizing every finite pattern. It translates all cylinders. A tuple now has fewer than $2^n$ bad shifts on *every* board by the finite correction argument. This removes the probabilistic induction on row tuples. [A common family of shifts](STATIONARY-SHIFTS.md) goes further by coding finite tables.
