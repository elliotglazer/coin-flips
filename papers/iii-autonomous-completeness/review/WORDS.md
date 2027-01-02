# One sequence of zero words detects the column obstruction

Research note, 1 January 2027. This gives a direct proof of a stronger form of the criteria in [the frequency note](FREQUENCIES.md) and [the limit argument](LIMITS.md). It uses the section identities twice, first to permute words on a random set of indices, then to control errors along a single witness row. In particular it does not take a union of the padding or priority errors over the position set.

## Statement

Work in ZF. Fix a nonempty $S$ with a supplied bijection $S\times\omega\cong S$. Let $\nu$ be a board law on $S$ in the sense of Part II. This is a countably additive probability on the full power set of $2^S$, invariant under position permutations, with both section identities on every subset of a pair of interleaved copies. Write $p$ for its one-bit probability, $T=2^\omega$, and $\beta_p$ for ordinary Bernoulli probability on coded Borel subsets of $T$. In a raw sample write $X_s\in T$ for the column at $s$ under the given identification. We also call $s$ a row when viewing the columns as a list of streams.

Divide a stream into consecutive words of lengths $1,2,3,\ldots$ starting at digit zero. Let $B$ be the set of streams in which infinitely many of these designated words are all zero. This is one fixed Borel code, independent of the bias and the board.

**Theorem.** For $0<p<1$, the following are equivalent.

1. Almost surely every $X_s$ has only finitely many designated all-zero words.
2. For every coded Borel $\beta_p$-null set $N$, almost surely every $X_s$ avoids $N$.
3. For every supplied family of codes $(N_s)_{s\in S}$ for $\beta_p$-null Borel sets, almost surely every $X_s$ avoids its own $N_s$.

More generally, divide the stream into consecutive words of prescribed positive lengths $d_n$, $n\ge0$. In word $n$ designate any nonempty target $A_n\subseteq 2^{d_n}$, with ordinary probability $a_n$ satisfying $\sum_n a_n<\infty$. Use as $B$ the event of hitting infinitely many targets. Then the same equivalence holds with condition 1 replaced by simultaneous avoidance of $B$. If condition 3 fails then for each such prescribed test, **with probability one there exists at least one column in $B$**. The witnessing index can vary with the sample.

At $p=0$ or $1$ one should instead take $B$ to be the complement of the appropriate constant stream. Conditions 1–3, with this replacement, are then all equivalent to concentration of the board on the constant input. Even one forbidden digit makes its column belong to this $B$.

For the general interior test $a_n>0$ by full support. The sum bound gives $\beta_p(B)=0$ by tail estimates. For the particular all-zero words $a_n=(1-p)^{n+1}$. Thus 3 implies 2 implies 1. We prove the other direction below.

## Permuting only the words with distinct priorities

We recall the consequences of the section identities used in the argument. Any injection of $S$ into itself preserves the law of the selected array. For a placement with complement equipotent to $S$ this is a marginal identity. Follow a general placement by such a placement and use the same identity for the composite, whose complement is still equipotent to $S$ by the two injections. Smaller arrays have placement-independent laws as well, by first placing both layouts inside a spare copy and matching their complements. Disjoint groups of positions admit either order of integration on all tests by pulling back to a splitting. In particular finite sets of digits have the ordinary independent probabilities. All layouts below use at most countably many positions per $s$, with given enumerations.

Let $W=(W_j)_{j\in J}$ be raw disjoint finite words, $J$ supplied with an injection into $S$. Prescribe a bijection $H_j$ on each word space preserving the number of ones. In an independent raw bank give every element of the finite group $G_j$ of permutations of the digit positions in word $j$ its own disjoint priority stream. Use the natural finite enumerations. Call $j$ active if these priorities are pairwise distinct and let $D$ be the random set of active indices. Each fixed $j$ is active almost surely, since two streams agree through $k$ digits with probability $(p^2+(1-p)^2)^k$. We make no assertion that $D=J$ almost surely.

Write $H_D$ for the product of the given maps on active words and the identity elsewhere. The joint law satisfies
\[
                          (D,H_D W)\ \sim\ (D,W).                \tag{1}
\]
This equality is on every subset of the joint space, averaging over the priority bank.

To prove (1), take $g_j$ to be the element of least lexicographic priority at active indices and the identity at inactive indices. For any fixed family of permutations $\pi_j$ of the sets $G_j$, relabel the priority streams. This preserves $D$ and replaces $g_j$ by $\pi_j(g_j)$ on $D$, leaving it the identity off $D$. The whole priority array has invariant law under this single position permutation.

Now fix $W=w$. On each group choose $\pi_j$ with
\[
                  \pi_j(u)w_j=H_j(uw_j)\qquad (u\in G_j).
\]
Indeed the orbit consists of the words of that weight, and the fibers of $u\mapsto uw_j$ have equal sizes by left multiplication. Match the corresponding fibers in enumeration order. Relabeling therefore gives $(D,H_D gw)\sim(D,gw)$ in the priorities at this fixed input. Integrate over $w$. In the opposite order, for fixed priorities the map $W\mapsto gW$ is a fixed position permutation. Removing it on both sides gives (1). This argument never cancels the random set $D$ or assumes preservation for an arbitrary prescribed value of $D$.

## Two disjoint lists of rare word events

Fix the supplied family in 3. We describe the construction for one $N=N_s$, suppressing $s$. All choices are rules on the supplied data.

For each integer $j\ge0$ cover $N$ by an open set of probability below $2^{-j-1}$. For completeness, recurse on a given code at each positive rational tolerance to obtain inner closed and outer open approximations with gap below the tolerance. Cylinders are exact. Complement interchanges the two sides. For a countable union give the children prescribed tolerances summing to less than half the current tolerance. Use the union of all outer open sets. Take as inner set the first finite initial union of inner closed sets for which the corresponding initial union of outer sets misses less than half the tolerance in the full outer union. Such a length exists by continuity from below, and the child gaps bound the remaining error.

List the minimal included prefix cylinders of all these open covers by integer codes for pairs of a cover index and a finite word. Put empty events at unused indices. The resulting $C_i$ satisfy
\[
           N\subseteq\limsup_i C_i,\qquad \sum_i\beta_p(C_i)\le1,
\]
since each individual cover is partitioned by its minimal cylinders and different covers retain their repetitions.

Put $m_0=h_0=0$ and $b=\min(p,1-p)$. For $r\ge1$ let $n(r)=\lfloor(r-1)/2\rfloor$. Choose the least $m_r>m_{r-1}$ with
\[
                 \sum_{i\ge m_r}\beta_p(C_i)
                        < b^{h_{r-1}} a_{n(r)}/4.
\]
Let $h_r$ be the least integer above $h_{r-1}$ bounding the lengths at all nonempty entries $i<m_r$. Every nonempty cylinder in the batch $m_r\le i<m_{r+1}$ has length greater than $h_{r-1}$, since a shorter or equal one would have probability at least $b^{h_{r-1}}$. Its length is at most $h_{r+1}$. Ignore the first $h_{r-1}$ digit requirements and take the union of the resulting events in the batch. This gives a word event $E_{s,r}$ on the strip $[h_{r-1},h_{r+1})$. The cost factor for dropping the requirements is at most $b^{-h_{r-1}}$, so
\[
                         \beta_p(E_{s,r})<a_{n(r)}/4.             \tag{2}
\]
All cut points here may depend on $s$. Within either parity of $r$ the strips are disjoint, and $n(r)$ runs through all nonnegative integers in order. Every input of $N_s$ hits infinitely many $E_{s,r}$ of at least one parity. The omitted initial batch is finite.

## Padding and finite counting

Fix one parity, simultaneously for all $s$. Write $l$ for the length of a strip, $d=d_{n(r)}$, $a=a_{n(r)}$. Choose a rational $\epsilon>0$ and an integer $M\ge\max(l,d)$ such that
\[
  \binom{u}{2}/M+u\epsilon<a/4\quad(u=l,d),\qquad
  l/M\le\epsilon/2,\qquad 1/(M\epsilon^2)\le 2^{-r}.             \tag{3}
\]
First make $\max(l,d)\epsilon<a/8$, then increase $M$, using the first adequate choices in fixed enumerations. These numbers are fixed before any random input is examined.

Append $M-l$ fresh raw digits to the strip, using disjoint positions in a second independent board. Call a weight $k$ typical if $|k/M-p|\le\epsilon$. Among all words of weight $k$ the fraction satisfying any given event on the first $u$ digits differs from its ordinary probability at $p$ by at most
\[
                           \binom u2/M+u|k/M-p|.
\]
Indeed drawing $u$ positions with replacement incurs a collision with probability at most the first term and conditional on no collision gives the without-replacement distribution. For the remaining difference telescope over the $u$ independent bit probabilities, each change costing at most $|k/M-p|$. This is a count in a finite class. There is no assertion about the law of weights of the entire array or a conditional probability given their vector.

At a typical weight the fraction satisfying $E_{s,r}$ on the first $l$ digits is below $a/2$ by (2)–(3), whereas the fraction satisfying $A_{n(r)}$ on the first $d$ digits is above $3a/4$. Choose a weight-preserving word permutation carrying the first set into the second. Map the first set in order onto the first available words of the target, and match the remaining lists in order. Use the identity at atypical weights. This gives the maps $H_{s,r}$ for (1).

Apply (1) with a third independent board of priorities. From each output word retain the first $d$ digits and concatenate them in each row, in increasing order of $r$ of this parity. Denote the result by $Z_s$. By (1), and then the placement identity on the selected raw positions, **the whole array $Z$ has the law of $X$**.

## A witness before the auxiliary samples

Let $P$ be the event that some row hits infinitely many $E_{s,r}$ of the chosen parity. Freeze an original array $X=x$ belonging to $P$ and fix one such $s$ for this particular $x$. No selection function on $P$ is needed.

In each of this row's padded words the original $l$ digits are now arbitrary constants. The mean weight fraction differs from $p$ by at most $l/M\le\epsilon/2$ and its variance is at most $1/(4M)$ under the padding. Thus the chance of an atypical weight is at most $1/(M\epsilon^2)\le 2^{-r}$. The summable tail bound shows that almost surely only finitely many of these weights are atypical. Almost surely all the indices $(s,r)$ of this one row are active, by a countable union. Hence for almost every auxiliary sample, the output row $Z_s$ hits infinitely many targets and belongs to $B$.

The section in the auxiliary variables of the event $\{\exists t\ Z_t\in B\}$ therefore has probability one for every $x\in P$. Integrating and using the full array identity gives
\[
                       \Pr(P)\le q,\qquad
                 q=\Pr\{\exists s\ X_s\in B\}.
\]
Apply this to each parity. We conclude
\[
                   \Pr\{\exists s\ X_s\in N_s\}\le 2q.           \tag{4}
\]
In particular 1 implies 3. Finally, splitting the rows into two copies of $S$ and keeping each stream intact gives $1-q=(1-q)^2$ by the section identity. Thus failure of 3 forces $q=1$. This completes the proof.

## Consequences and scope

For an interior bias another equivalent test is that almost surely **each column has strictly positive lower density of ones**. Indeed apply the theorem to all-zero targets of lengths $d_n=2^{2^n}$. If infinitely many occur, then at their ends the fraction of ones tends to zero along that subsequence, since $\sum_{i<n}d_i/d_n\to0$. Conversely the ordinary coded exception to limiting frequency $p$ is null. For example the variance bound at prefix lengths $k^2$ gives summable errors for each fixed rational tolerance, and interpolation between consecutive squares gives the full limit. Apply condition 2. Exchanging zero and one gives the analogous lower-density test for zeros.

By [the bias comparison](BRIDGE.md), §§3–6, condition 2 at an interior bias is equivalent to a strict threshold representation by a fair Fubini law passing the column test of Part II. For a fair law itself this is equivalent to the column test by the equal-report formulation there. Consequently if trial-null reflection holds but spreadability fails, the trial law in Part II must almost surely have a column with infinitely many designated all-zero words when the bias is interior, or a column containing a forbidden digit at an endpoint. For the endpoint statement use the same two-copy argument for the complement of the constant stream.

These results supply a single explicit detection test. They do not establish simultaneous avoidance from the board axioms alone, or show that failure of avoidance forces failure of spreadability. The variable-family assertion requires a supplied family of codes. Its conull set can depend on that family.
