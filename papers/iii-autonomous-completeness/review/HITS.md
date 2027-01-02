# Simultaneous hits, dense open sets and endpoint laws

Research note, 1 January 2027. This examines the random set of exceptional positions in the [zero-word criterion](WORDS.md). The arguments below apply to arbitrary specified subsets of the position set, including those which do not admit two disjoint copies of themselves.

## Setting and conclusions

Work in ZF. Let $S\ne\varnothing$ have a supplied bijection $S\times\omega\cong S$. A board law $\nu$ is a countably additive probability on the full power set of $2^S$, invariant under coordinate permutations, satisfying both section identities. Thus on splitting a sample into two copies indexed by $S$, each event has the probability given by integrating the two $\nu$-sections in either order. Write $p$ for the common probability of a one. Until the last section assume $0<p<1$.

Put $T=2^\omega$ and let $\beta_p$ denote ordinary Bernoulli probability on coded Borel subsets of $T$. Write $[w]$ for the prefix cylinder of the finite word $w$. Use the given bijection to view a sample as an array $(X_s)_{s\in S}$ of streams. Partition each stream from the start into words of lengths $1,2,3,\ldots$. Write $B$ for the event that infinitely many of these designated words are all zero. Put
\[
 H=\{s:X_s\in B\},\qquad q(A)=\Pr(H\cap A\ne\varnothing)
                         \quad(A\subseteq S).
\]
The set $B$ is null under $\beta_p$ by the summable probabilities $(1-p)^{n+1}$. It is a dense $G_\delta$, since a word arbitrarily far along the stream can be made all zero after any given prefix.

**Theorem.** The following assertions hold.

1. For every $A\subseteq S$, $q(A)$ is zero or one. It is zero precisely when for every supplied family of coded Borel $\beta_p$-null sets $(N_s)_{s\in A}$, almost surely $X_s\notin N_s$ for every $s\in A$. One may also use any single prescribed $\beta_p$-null dense $G_\delta$ with a given sequence of open sets in place of $B$ in the definition of $q$, without changing its value.
2. If $q(A)=1$ and $(H_i)_{i\in\omega}$ are the hit sets from disjoint copies of the array, then almost surely
   \[
                         A\cap\bigcap_i H_i\ne\varnothing .
   \]
   Indeed for every fixed $I\subseteq\omega$, almost surely
   \[
               q\left(\left(A\cap\bigcap_{i\in I}H_i\right)
                    \setminus\bigcup_{i\notin I}H_i\right)=1.       \tag{1}
   \]
3. If $q(S)>0$, the sets with $q(A)=0$ form a proper permutation-invariant ideal closed under well-ordered unions and containing every well-orderable subset. Its quotient Boolean algebra has no atoms. The indicator of $H$ has a board law of bias zero giving probability one to nonempty support.

All almost sure assertions with a prescribed set, pattern or family are for that particular parameter. For example the position witnessing the intersection in assertion 2 can depend on the sample. Each fixed position is almost surely absent even from $H_0$.

## The comparison that keeps the witnessing position

We give the details of the word comparison used here so the argument does not require a simultaneous substitution theorem. Let $d_n$ be specified positive integers and let $D_n\subseteq2^{d_n}$ be nonempty with ordinary probabilities $a_n$ satisfying $\sum_n a_n<\infty$. Divide a stream into consecutive words of lengths $d_n$ and write $L$ for hitting $D_n$ infinitely often. For a supplied family of coded null tests on $A$ one has
\[
 \Pr(\exists s\in A\ X_s\in N_s)
       \ \le\ 2\Pr(\exists s\in A\ X_s\in L).                         \tag{2}
\]
Here and below the probability of an existential event is available on the full power set.

A coordinate injection of $S$ into itself preserves the raw law. For an injection with a complement equipotent to $S$ this is a section identity. Postcompose any injection by one of that form and apply the same identity to the composite, whose complement is equipotent to $S$ by the two injections. For smaller arrays place two candidate layouts in a spare copy and identify their complements by a bijection. Disjoint groups of addresses admit either integration order on arbitrary events by pullback to a splitting. In particular finite sets of digits have the independent Bernoulli probabilities. All addresses below fit in countably many explicitly indexed positions per $s$.

First we may permute each disjoint finite word by a prescribed weight-preserving bijection, provided we leave a word unchanged in case of a priority tie. More precisely, let $W_j$ be the raw words, $K_j$ the prescribed bijections and $G_j$ the finite groups permuting the positions of the individual words. Take fresh disjoint raw priority streams for all the group elements in all words. Activate $j$ if its priorities are pairwise distinct, forming a set $J$ of active indices. At $j\in J$ let $g_j$ be the element of least lexicographic priority, and otherwise use the identity. Each fixed $j$ is active almost surely since agreement of two streams through $k$ digits has probability $(p^2+(1-p)^2)^k$. No simultaneous assertion about $J$ is needed.

Write $K_J$ for the product of the specified maps on the active indices only. At a fixed input $w$, relabel the priorities in each group by a permutation $\pi_j$ satisfying
\[
                  \pi_j(u)w_j=K_j(uw_j)\qquad(u\in G_j).
\]
The orbit is the weight class and the fibers of $u\mapsto uw_j$ have equal sizes by left multiplication. Match corresponding fibers in enumeration order. Relabeling leaves $J$ fixed and carries $gw$ to $K_Jgw$. This is a position permutation of the priority bank at fixed $w$. Thus $K_JgW$ and $gW$ agree in law. Integrate instead over $W$ first. At fixed priorities $g$ is a position permutation, so $K_JW$ and $W$ agree in law after integrating the priorities. The equality holds on all subsets.

Extend the tests by empty sets off $A$. For each $N_s$ obtain a list of cylinders or empty entries $C_i$ with total ordinary probability at most one and $N_s\subseteq\limsup_i C_i$. To do this, cover by open sets of probabilities below $2^{-j-1}$ for $j\ge0$ and list all their minimal included cylinders by codes of pairs of a cover index and a word, retaining repetitions. Unused slots are empty. The covers come uniformly from the supplied codes. Recursively produce inner closed and outer open approximations with gap below each positive rational tolerance. Cylinders are exact, complement exchanges the two sides, and for a union give the summands prescribed tolerances totaling less than half the tolerance. Take the full outer union and the first finite initial inner union for which the corresponding finite outer union misses less than half the tolerance in the full outer union. Continuity from below supplies this length.

For this $s$, put $m_0=h_0=0$, $b=\min(p,1-p)$ and $n(r)=\lfloor(r-1)/2\rfloor$ for $r\ge1$. Take the least $m_r>m_{r-1}$ for which
\[
             \sum_{i\ge m_r}\beta_p(C_i)< b^{h_{r-1}}a_{n(r)}/4
\]
and the least $h_r>h_{r-1}$ bounding the nonempty cylinder lengths at $i<m_r$. The batch $m_r\le i<m_{r+1}$ uses lengths greater than $h_{r-1}$ and at most $h_{r+1}$ at every nonempty entry. A shorter or equal length at the lower boundary would give mass at least $b^{h_{r-1}}$. Drop the first $h_{r-1}$ requirements of each nonempty entry and take the union. The result $E_{s,r}$ on the strip $[h_{r-1},h_{r+1})$ has probability below $a_{n(r)}/4$, since the cost factor is at most $b^{-h_{r-1}}$. Each stream in $N_s$ hits infinitely many strips of at least one parity. Within each parity the strips are disjoint and $n(r)$ runs through $\omega$ in order.

Fix one parity. For each strip of length $l$, put $d=d_{n(r)}$ and $a=a_{n(r)}$. Choose a rational $\epsilon>0$ and then an integer $M\ge\max(l,d)$ so that
\[
 \binom u2/M+u\epsilon<a/4\quad(u=l,d),\qquad
 l/M\le\epsilon/2,\qquad 1/(M\epsilon^2)\le2^{-r}.
\]
It suffices first to make $\max(l,d)\epsilon<a/8$, using first adequate choices throughout. Append $M-l$ fresh raw bits to the strip from disjoint positions of another board. In weight class $k$ of this enlarged word the fraction satisfying a condition on the first $u$ bits differs from the ordinary probability by at most $\binom u2/M+u|k/M-p|$. The first term bounds a collision in sampling positions with replacement, and the second bounds the change of the independent bit probabilities one at a time. This is a finite count. Thus whenever $|k/M-p|\le\epsilon$ the fraction satisfying $E_{s,r}$ is below $a/2$ and that satisfying the target on the first $d$ bits is above $3a/4$. Match the former into the latter by a permutation within the class, matching remaining entries in order. Use the identity at other weights.

Apply these permutations where active using fresh priorities, then concatenate the first $d$ bits of each output word in its row. The output array has the original full law by the priority and placement arguments. Freeze an original input for which some $s\in A$ hits infinitely many strips of this parity and fix one such $s$ for this input only. In each enlarged word of this row the conditional mean weight fraction differs from $p$ by at most $l/M\le\epsilon/2$ and its variance is at most $1/(4M)$. Thus the probability of a weight outside the indicated range is at most $2^{-r}$. Along this single row almost surely only finitely many weights are outside the range and every group is active, by a tail sum and a countable union. Hence this same $s$ witnesses an output hit of $L$ almost surely in the auxiliary variables. Integrating bounds the probability of the original parity event by the probability on the right of (2) without its factor two. Union over the two parities to obtain (2). No choice of a witness as a function of the array enters this calculation.

## Countably many copies and the zero-one conclusion

The implication from $q(A)=0$ to the family assertion follows from (2) with $L=B$. For the reverse implication take $N_s=B$.

For a joint test on countably many arrays, use in (2) the lengths $d_n=(n+1)^2$ and the all-zero targets, whose probabilities are summable. Split word $n$ into $n+1$ pieces of length $n+1$, using piece $i$ as word $n$ of array $i$ for $0\le i\le n$. Supply the finitely many missing earlier words of each array from unused disjoint raw positions. By placement these are copies with exactly the joint law in assertion 2. Each hit of $L$ gives a hit of $B$ in every copy at the same position, since for every fixed $i$ infinitely many successful words have $n\ge i$. Using $N_s=B$ gives
\[
 q(A)\le2r,\qquad
 r=\Pr\left(A\cap\bigcap_{i\in\omega}H_i\ne\varnothing\right).
\]
Partition the copies into even and odd batches. Each batch has this same intersection probability $r$, and the two batch events are independent by the section identity. A common witness in all copies gives a witness in each batch. Thus $r\le r^2$. If $q(A)>0$ this forces $r=1$, and then $q(A)=1$ by considering just copy zero. This proves the zero-one assertion and the common intersection assertion without any splitting assumption on $A$.

Now suppose $q(A)=1$ and fix $I\subseteq\omega$. Supply one further independent copy $H_*$. With probability one $A\cap H_*\cap\bigcap_{i\in I}H_i$ is nonempty, by the common intersection assertion and marginalization. Freeze these copies and fix a witness for this particular nonempty intersection. In the remaining copies that position is almost surely absent from every $H_i$ for $i\notin I$, since a fixed position is null and only countably many copies are involved. Thus with probability one $H_*$ meets the set in (1). Integrate this existential event in the other order, with $H_*$ last. Its probability is the mean of the quantity in (1), so that quantity is one almost surely. Empty intersections in this formula are interpreted as $S$.

## Replacing the test by a dense null set

Let $G=\bigcap_{j\ge0}O_j$ be dense and $\beta_p$-null, with the open sequence supplied. Each $O_j$ is dense. Construct consecutive nonempty words $w_n$ recursively. If the preceding words have total length $k$, enumerate the finitely many possible prefixes $v$ of length $k$. Starting with an empty suffix, for each $v$ in turn extend the current suffix $u$ so that the cylinder of $vu$ is inside $\bigcap_{j\le n}O_j$. This is possible by finite intersection of dense open sets, and further extension preserves the earlier requirements. Use the first adequate extension in length and lexicographic order. Pad with enough zeros that the resulting $w_n$ has positive length and cylinder probability below $2^{-n-1}$.

The test $L$ of hitting infinitely many of the words $w_n$ in their designated intervals is contained in $G$, since each success enforces the first $n+1$ open requirements regardless of the preceding prefix. By (2), if $q(A)=1$ then with probability at least $1/2$ some column in $A$ belongs to $G$. In fact the probability is one. In the common intersection construction replace the $n+1$ pieces of word $n$ by $n+1$ copies of $w_n$. The target probabilities are $\beta_p([w_n])^{n+1}$, still summable, and the missing words are supplied as before. Equation (2) again gives positive probability of a common witness over all copies, now for $G$. The same two-batch argument gives probability one. If $q(A)=0$ use the family assertion directly. This proves the stated equality for $G$.

## The ideal and the endpoint law

The sets $A$ with $q(A)=0$ are closed under subsets and countable unions by their definition. They are invariant under permutations by moving whole streams, and contain each singleton by the ordinary word estimate. In fact the null ideal of any total probability commuting with itself is closed under well-ordered unions. If such a union were positive, take the shortest positive initial union. Its length must be a limit ordinal. Normalize on that union, preserving self-commutation by putting both restriction indicators into each integral. The first covering index of a sample has every lower or equal segment null. For two independent samples the strict order of their first indices then has section integrals zero and one, a contradiction. The board law commutes with itself by its section identities. Apply this fact to the events of a hit somewhere in the respective sets. Thus the ideal contains every well-orderable set.

If $q(S)>0$ the ideal is proper. Given any $A$ outside it, (1) gives $q(A\cap H_0)=q(A\setminus H_0)=1$ almost surely, by using a pattern with index zero included and one with it excluded, and passing to supersets. Fixing any such realization splits $A$ into two positive parts. This proves atomlessness of the quotient.

Finally the law $\eta$ of the indicator vector of $H$ is a board law. It is countably additive by pullback. Permuting output indices permutes whole input streams. Splitting the outputs into two copies splits the inputs into the corresponding two blocks of streams, so both section identities follow by pullback of every full-domain test. Each individual output is zero almost surely. If $q(S)>0$, the whole vector nevertheless has nonempty support almost surely by assertion 1. Thus $\eta$ has bias zero and differs from the point mass on the zero board. Complementing gives the corresponding example at bias one.

In particular, if every board law of bias zero on a given $S$ is concentrated on the zero board, then every board law there of interior bias satisfies simultaneous avoidance for each supplied family of coded ordinary null tests. Complementation takes care of bias one as well. Conversely, the existence of an anomalous endpoint law alone has not been shown here to produce an interior example. Nor is any existence of anomalous laws asserted.

With the separate [bias comparison](BRIDGE.md), §§3–6, the sufficient assumption concerning bias zero therefore rules out the entire list of obstructions to the implication from null reflection to spreadability in Part II, Theorem 1.5. The assumptions in that application concern all board laws on the specified $S$, since the endpoint law obtained by the indicator construction may differ from the trial law under investigation.
