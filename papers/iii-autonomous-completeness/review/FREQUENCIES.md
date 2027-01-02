# A frequency test for the full-column obstruction

Mathematical supplement to [the bias and column comparison](BRIDGE.md), 1 January 2027. This argument is separate from the article. It concerns the coded experiments of Parts II–III. The proof of the frequency criterion below uses only the board axioms and elementary finite calculations. Its consequences for the trichotomy problem use the further arguments identified after the proof.

## Statement

Work in ZF. Let $S\ne\varnothing$ be supplied with a bijection $S\times\omega\cong S$. Let $\nu$ be a board law of bias $p$ on $S$ as in Part II. Thus on the whole power set of $2^S$ it is countably additive, invariant under permutations of positions and satisfies the two section identities on every test of two interleaved copies. In a raw sample write $X_s\in T=2^\omega$ for the stream at position $s$, using the given bijection. Write $\beta_p$ for ordinary Bernoulli probability on coded Borel events of $T$. This is the restriction of the stream marginal, by its cylinder probabilities. The identification can be checked by approximating one given code in the sum of the two measures by a finite union of cylinders, as in Part II, §5.

For $a,b\in\{0,1\}$ put $q_1=p$, $q_0=1-p$, and define
\[
 C_n^{ab}(x)=\#\{i<n:(x(2i),x(2i+1))=(a,b)\}.
\]
Call $x$ good at $p$ if for all sufficiently large positive integers $n$,
\[
             |C_n^{ab}(x)-nq_aq_b|\le q_aq_b\, n^{3/4}
                 \qquad(a,b\in\{0,1\}).
             \tag{1}
\]
The exceptional set $D_p$ of streams which are not good is a single specified coded Borel set, with a code obtained by taking a countable limsup of clopen tests. It involves only the parameter $p$. Delays before (1) starts may differ from stream to stream.

**Theorem.** For $0\le p\le1$ the following conditions on $\nu$ are equivalent.

1. Almost surely every stream $X_s$ is good at $p$.
2. For each single coded Borel $\beta_p$-null set $N$, almost surely $X_s\notin N$ for all $s$.
3. For every supplied family of Borel codes $(N_s)_{s\in S}$ with $\beta_p(N_s)=0$ for each $s$, almost surely $X_s\notin N_s$ for all $s$.

The third condition also applies to any supplied collection of disjoint countably infinite streams with specified enumerations and an injection of the index set into $S$. In particular one can test a different coded ordinary null set at every address, with no countability requirement on the family of codes.

The condition is about a probability-one event for each given family. It does not assert that a single sample avoids the tests from all possible families at once.

## 1. Preliminary reductions

For each specified pair $(a,b)$, the centered indicators of the events in $C_n^{ab}$ are independent on finite lists under $\beta_p$, bounded by one and centered. In the sixth moment of their sum every term with an index occurring just once vanishes. There are at most $3^6 n^3$ remaining terms, since they use at most three distinct indices. When $q_aq_b>0$ the probability of exceeding $q_aq_b n^{3/4}$ in absolute value is therefore at most $3^6(q_aq_b)^{-6}n^{-3/2}$. A pair of zero probability never occurs almost surely by a countable union over the positions. A union over the four pairs and a tail sum give $\beta_p(D_p)=0$. This proves 2 implies 1. The implication 3 to 2 is immediate.

By the section identities and position permutations, every injection of $S$ into itself preserves the full marginal. Indeed this is first true for an injection with a spare complement equipotent to $S$. Follow a general injection by a fixed one of this kind. Their composite has such a complement as well, by the elementary two-injections argument. Applying the marginal formula twice suffices. Likewise the law of a smaller array is independent of its placement, by placing both layouts inside an extra copy of $S$ and matching their complements. Thus condition 1, when available, applies to each prescribed disjoint family of streams indexed by a set admitting an injection into $S$. The same holds after any transformation preserving the full law. In particular this applies when each of the original positions is used with countably many copies. Disjoint groups of raw inputs support integration in either order on arbitrary tests. These are the array conventions in Part II, §§1–2.

At $p=0$ or $1$ the bound for each pair of probability zero is exactly zero. Since the pair counts increase with $n$, even one appearance of a forbidden pair prevents eventual satisfaction. Thus condition 1 forces simultaneous equality to the appropriate constant at every digit, and condition 3 follows at once. This is why (1) uses the factor $q_aq_b$. For the rest of the proof assume 1 and $0<p<1$.

## 2. Permutations preserving the number of ones

We need simultaneous permutations of finite words, possibly different at every site, which permute each fixed-weight class onto itself. The groups of position permutations of these words come with canonical finite enumerations. We recall the finite-orbit argument of Part III with priority streams drawn directly from $\nu$, so that it needs no autonomous completeness and no prior access to a fair board.

For any prescribed family of disjoint finite words with index set embedding into $S$, give each group element in each word a fresh priority stream. All the addresses for the words, priorities and the pairs of priorities in one group fit by $S\times\omega\cong S$. For a fixed ordered pair of distinct priority indices within a word, interleave their two streams into a stream of consecutive pairs. By condition 1 the two streams differ somewhere simultaneously in all words with those two indices, because the frequency of the pair $(1,0)$ tends to $p(1-p)>0$. Here the pair of indices is fixed using the ordinary enumerations of the finite groups. For each such pair the tested streams in different words are disjoint. Take the countable union of exceptions over pairs of integer indices. This step does not treat the overlapping pairs in one group as disjoint streams.

Select the group element of least lexicographic priority in each word, using the enumeration to resolve ties on the null exception. The joint law of the selections $g$ is invariant under arbitrary fixed, simultaneous permutations of the enumerated group elements. These are induced by a single reindexing of priority positions. Let $H$ be the proposed map on words, acting separately by weight-preserving bijections. At a fixed input word $x$, the map $u\mapsto ux$ from its permutation group onto its weight class has constant fiber size, by composing with a permutation carrying one output to another. Thus a permutation $\pi$ of the group elements has
\[
                       \pi(u)x=H(ux).
\]
Match corresponding fibers in enumeration order. This rule works simultaneously for all the words, at every fixed input array. Thus $H(gx)$ and $gx$ have the same law in the selections at that input array. For fixed $g$ the map $x\mapsto gx$ is a single permutation of raw positions. Integrating in the two orders shows that the full word-array law is preserved by $H$. If unused positions are retained, the same argument with them present gives the joint assertion.

The assumption about pair frequencies was used to make the priority orders free of ties everywhere. An individual law of large numbers in each column separately would not suffice.

## 3. Concentrating the exceptional cylinders into two lists of strips

Fix a coded $\beta_p$-null set $N$. We give a procedure determined by its code and $p$. It can be used simultaneously for any supplied family of codes.

For every $j$ cover $N$ by an open set of measure at most $2^{-j-1}$. Here is a choice-free construction. Recursively on the given code, at each positive rational tolerance obtain inner closed and outer open approximants with measure of the gap smaller than that tolerance. On cylinders use exact sets. Complement interchanges the two approximants. At a countable union use one supplied tolerance per child, summing to less than half the desired tolerance. Take all the outer open sets in the union. Take a sufficiently long finite initial union of the inner closed sets, using the least length for which the uncovered tail of the outer open union has measure below half the tolerance. Continuity from below ensures this length exists. The remaining error is bounded by the sum of the child errors. This is a recursion on the code with explicit tolerances, no selection of a sequence of unrelated open covers.

Each open cover is the disjoint union of its minimal included prefix cylinders. List these over all $j$ by integer codes of pairs $(j,w)$, putting an empty event at unused indices. Denote the resulting list by $C_i$. Put $\ell_i=|w|$ at its nonempty entries and zero elsewhere. Then
\[
        \sum_i\beta_p(C_i)\le 1,\qquad
        N\subseteq\limsup_i C_i.
\]
Repetitions from different covers are intentional.

Put $b=\min(p,1-p)>0$, $c=1-p>0$, and $d_r=2^r$ for $r\ge1$. Set $m_0=h_0=0$. At step $r$ take the least $m_r>m_{r-1}$ with
\[
                \sum_{i\ge m_r}\beta_p(C_i)
                      < b^{h_{r-1}} c^{d_r}/4 .
\]
Then choose the least $h_r>h_{r-1}$ with $h_r\ge\ell_i$ for $i<m_r$. A nonempty cylinder in $m_r\le i<m_{r+1}$ has length strictly greater than $h_{r-1}$, since any shorter length would give mass at least $b^{h_{r-1}}$. It has length at most $h_{r+1}$. Drop its first $h_{r-1}$ requirements and keep the remaining requirements in the strip
\[
                         [h_{r-1},h_{r+1}).
\]
Dropping these digits increases its probability by at most $b^{-h_{r-1}}$. The union $E_r$ of the resulting word events on this strip has
\[
                        \beta_p(E_r)< c^{d_r}/4.             \tag{2}
\]
Every stream of $N$ belongs to infinitely many $E_r$, since each batch of indices is finite. For a fixed parity of $r$ the strips are disjoint. Only these two lists will be needed.

## 4. Enlarging each strip and moving its exceptional words

Take a given family of codes $(N_s)_{s\in S}$. Perform §3 separately for each code, with the same $d_r$. The lengths and the strip events may depend on $s$. Fix one parity. We work with one stream at a time in defining the finite maps, suppressing $s$ in the notation.

Let the strip for $r$ have length $l_r$. Append fresh bits to it so that its total length is an even integer $M_r$. The enlarged words are placed consecutively in the order of the selected parity. Write $P_r$ for the sum of the earlier enlarged lengths of that parity in this row. Choose $M_r$ as the least even integer larger than $P_r$, at least $\max(l_r,d_r)$, and so large that, for $u=l_r$ and for $u=d_r$,
\[
              \binom u2/M_r + 8u M_r^{-1/4} < c^{d_r}/4 .
              \tag{3}
\]
The two target lengths $l_r,d_r$ have already been fixed, so such a finite integer exists. All new bits together fit on a separate copy of the original board, with addresses supplied by the row and the ordinary integer indices. The concatenated enlarged words therefore give a raw array of streams on the full domain. In particular condition 1 holds for it.

For any stream satisfying (1), let $K(L)$ be the number of ones in its first $L$ bits. For all sufficiently large even $L$,
\[
              |K(L)-pL|\le 4(L/2)^{3/4}.
\]
Indeed use the counts of $01,10$ and twice the count of $11$. Subtract the estimates at $P_r+M_r$ and $P_r$. Since $P_r\to\infty$ and $P_r<M_r$, the weight $k$ of the enlarged word satisfies
\[
                         |k/M_r-p|\le8M_r^{-1/4}            \tag{4}
\]
eventually. The index at which this begins can depend on $s$ and the sample. Almost surely the assertion of eventual validity holds in every row.

Fix $r$ and $k$ satisfying (4). Under the uniform counting distribution on words of length $M_r$ and weight $k$, the first $u$ bits are drawn without replacement from that population. On any event of the first $u$ bits, their probability differs from the ordinary bias-$p$ probability by at most the left side of (3). Indeed the ordered sample with replacement gives independent bits of bias $k/M_r$, and the collision probability of its indices is at most $\binom u2/M_r$. Conditional on no collision its law is the without-replacement law. Coupling each bias-$k/M_r$ bit with a bias-$p$ bit by a common uniform number costs at most $u|k/M_r-p|$ in total. This is a finite counting estimate. We never condition the whole array law on a vector of weights.

It follows from (2)–(3) that in this weight class the proportion of words with the exceptional first $l_r$ digits is strictly below $c^{d_r}/2$. The proportion with their first $d_r$ digits all zero is strictly above $3c^{d_r}/4$. Choose a permutation of the weight class taking all the exceptional words to words with that zero prefix. For example, match the exceptional words to the first required number of target words in lexicographic order and match the two remaining lists in order. At a weight failing (4) use the identity.

These permutations depend only on the given data and the word itself. Taken together over all classes they form a weight-preserving bijection at each enlarged word. Section 2 proves that their simultaneous application preserves the entire law. Project the transformed words onto the first $d_r$ digits of each and concatenate these projected words in the same order. This again gives a raw array of streams, so almost surely every output stream has density of ones $p$ along the even prefix lengths. On that event, the density of ones within its successive projected words tends to $p$ as well. In fact their lengths increase by factors of four, so the total length through the $r$th word is at most $4d_r/3$. Subtraction of the two prefix estimates, divided by $d_r$, gives the assertion. These projected words therefore cannot be all zero infinitely often.

On the joint probability-one event of the good input and output arrays, in each row all but finitely many of its enlarged words satisfy (4). At any such word an occurrence of $E_r$ in the original strip forces the projected word to be all zero. Hence every original row has only finitely many of its $E_r$ occurrences for this parity. This last conclusion is about the original inputs alone, so it holds with their original law after projecting away the padding. Use the other parity and intersect the two conull assertions. By §3 every original row avoids its own $N_s$. This proves 3 and completes the theorem.

## 5. Consequences for the bias problem

Let $D_p$ be the explicit exceptional set in (1). Its code depends on $p$ and the fixed integer pairing only. The theorem and the proposition in [the comparison note, §§3–5](BRIDGE.md) give the following conclusions.

* At $0<p<1$, a board law $\nu$ admits a representation by strict thresholds applied to a fair Fubini law passing the column test of II **if and only if** $\nu$-almost surely every column satisfies (1). The inducing fair law is then unique by II, Corollary 5.5.
* At $p=0,1$ this same frequency condition is equivalent to concentration on the constant board.
* If trial-null reflection holds for a prognostic but spreadability fails, then almost surely some column violates (1) infinitely often. Indeed II, Theorem 1.5, implies that the foregoing sufficient condition for spreadability fails. The probability $u$ that no column belongs to $D_p$ satisfies $u=u^2$ by splitting into two copies of the entire family of columns. Thus failure forces $u=0$. Each fixed column is still good almost surely. Almost surely the bad columns meet every member of any prescribed well-ordered list of subsets of size $|S|$ and avoid any prescribed well-orderable subset. Apply the same splitting argument to each large subset and the well-ordered union lemma of II to the exceptional events.
* In particular, for a fair law the column test itself is equivalent to this one frequency condition. Necessity uses the pair of reports given by the indicator of $D_{1/2}$ and the constant zero. For sufficiency apply the preceding characterization with $p=1/2$. Since the inducing law passes the column test, its threshold at $1/2$ has exactly its own law, by comparing that coded one-bit report to the first raw bit and encoding both as constant streams.

The third condition in the theorem is stronger in appearance than testing a fixed list of procedures. It permits a completely specified different Borel code at each site. It does not cover an arbitrary family of subsets of $T$ that merely have zero measure for the full stream marginal. Nor does it assume that a family of sets each admitting some code comes with a simultaneous choice of codes. In particular this argument supplies no unrestricted autonomous completeness or unconditional assertion that (1) holds on every board.

## 6. Checks and possible variations

The change from ordinary one-stream almost sure convergence to simultaneous eventual estimates is essential to the argument. A union of individual column exceptions is exactly the event being studied. The word bound (4) used no uniform index for its eventual validity. Condition (3) is chosen before the sample, so all weight-class permutations are fixed in advance. The finite-orbit argument only needs absence of ties of priority streams simultaneously. In particular it uses no translation invariance of the input law.

The power $3/4$ can be replaced by any fixed exponent $\alpha$ with $1/2<\alpha<1$. For the ordinary null estimate use an even moment $2k$ with $k(2\alpha-1)>1$. The centered expansion has at most $k^{2k}n^k$ terms with no singleton. In (3)–(4) use $8M_r^{\alpha-1}$ in place of $8M_r^{-1/4}$. The rest is unchanged. Thus simultaneous validity for any one such exponent implies simultaneous validity for each given exponent in this range, by applying condition 2 to its coded exception. No claim about the endpoint exponent $1/2$ is made.
