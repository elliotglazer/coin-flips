# Ordinary frequency limits suffice

Mathematical addendum, 1 January 2027, to [the frequency criterion](FREQUENCIES.md), SHA-256 4348cba947c7157ee7449a1a9ef1f0c494d20b8678fef08e67256ee11fff67ff, and [the bias comparison](BRIDGE.md). The former criterion uses a prescribed numerical error bound. Here the rate of convergence can be arbitrary, different in every column, and unknown even after fixing the exceptional tests. A comparison of two samples replaces any attempted uniform choice of rate.

## 1. Comparing random sets of functions

For $u,v\in\omega^\omega$ write $u\triangleleft v$ if $u(n)<v(n)$ for all sufficiently large $n$.

**Lemma.** Let $m$ be a countably additive probability on the full power set of a set $Y$, commuting with itself on all subsets of $Y^2$. Assign to each $y$ an arbitrary subset $A_y\subseteq\omega^\omega$. Suppose that for every fixed $h\in\omega^\omega$,
\[
                 m\{y:\forall a\in A_y\quad h\triangleleft a\}=1.
                 \tag{1}
\]
Then $A_y=\varnothing$ almost surely.

**Proof.** If the set of nonempty sections is positive, restrict to it and normalize. Self-commutation passes to the restriction by inserting the two indicators and dividing by the squared mass. Equation (1) also persists. For two independent draws $y,z$ consider
\[
            R(y,z)\ \Longleftrightarrow\
             \exists b\in A_z\quad\forall a\in A_y\quad b\triangleleft a.
\]
For each fixed $z$ one member $b$ of $A_z$ suffices in (1). Hence $R$ has probability one. By self-commutation its transpose has probability one as well. On the intersection the two witnesses would be strictly eventually below each other, an impossibility. No function selecting a member of every nonempty section has been used. The same argument works with any asymmetric relation in place of $\triangleleft$.

## 2. The criterion

Keep the notation and hypotheses on the board law $\nu$ from the frequency note. Let $0<p<1$. For an array of disjoint streams $X_s$, suppose that almost surely for every $s\in S$
\[
 \lim_{n\to\infty}\frac{C_n^{ab}(X_s)}{n}=q_aq_b
                  \qquad(a,b\in\{0,1\}).                    \tag{2}
\]
Here $C_n^{ab}$ counts occurrences of the pair $ab$ in the first $n$ consecutive disjoint pairs, $q_0=1-p$, and $q_1=p$.

**Theorem.** Condition (2) is equivalent to every condition of the frequency note. It is even sufficient that simultaneously almost surely each stream have single-digit limiting frequency $p$ of ones and that the two streams formed by its even and odd positions differ somewhere.

**Necessity.** The numerical bound in the frequency note implies (2). Under (2) the two streams formed by the even and odd positions must differ, since $q_1q_0>0$. The single-digit limit follows by adding the pair counts, including twice the count of $11$, and interpolating odd prefix lengths.

**Sufficiency.** Assume the weaker condition. It supplies exactly the absence of ties for the priority argument in §2 of the frequency note. For each fixed pair of priority indices interleave the priority streams on disjoint words and take the countable union over those pairs. Hence arbitrary simultaneous permutations preserving the weight of each of a prescribed family of disjoint finite words preserve the full law.

Given a supplied family of coded ordinary null tests $(N_s)$, use the cylinder covering and two-parity strips of §3 of that note. Fix a parity. Write $E_{s,r}$ for the bad word event in its strip of length $l_{s,r}$ and $d_r=2^r$ for the target length. Its ordinary probability is below $(1-p)^{d_r}/4$. To simplify indexing we continue to use just the positive integer values $r$ in this parity. Badness of a row for the present argument means that infinitely many of these events occur.

Give each strip a separate infinite reserve of fresh raw bits. This is one placement of at most $S\times\omega$ addresses. Write $x$ for the joint sample including all reserves, with law $m$. It commutes with itself by pullback. The infinite words consisting of a strip followed by its reserve are disjoint for this parity, so simultaneously all have limiting frequency $p$ almost surely. For $u=l_{s,r}$ and $d_r$, choose a positive $\epsilon_{s,r}$ and a finite $M^0_{s,r}\ge\max(l_{s,r},d_r)$ such that
\[
      \binom u2/M^0_{s,r}+u\epsilon_{s,r}<(1-p)^{d_r}/4.
\]
First adequate rational and integer choices suffice, for example first bound the second term by $(1-p)^{d_r}/8$ strictly and then the first term by the same strict bound. Let $L_{s,r}(x)$ be the least $L\ge M^0_{s,r}$ such that for every $M\ge L$ the fraction of ones in the first $M$ bits of the enlarged word differs from $p$ by at most $\epsilon_{s,r}$. Use a default on the global null exceptional set of failure of any limit.

Now fix any function $f:\omega\to\omega$. At strip $(s,r)$ use just the word of length
\[
                  M=\max(M^0_{s,r},f(r)).
\]
These lengths are prescribed **before** the sample. At a weight $k$ with $|k/M-p|\le\epsilon_{s,r}$, within the weight class the exceptional words occupy a fraction below $(1-p)^{d_r}/2$. Words with first $d_r$ bits zero occupy a fraction above $3(1-p)^{d_r}/4$. This is exactly the without-replacement estimate in §4 of the frequency note, with error at most $\binom u2/M+u\epsilon_{s,r}$. Apply the fixed weight-preserving permutation there, using the identity at other weights. Project onto those first $d_r$ bits of each word and concatenate in each row. The result is again a raw array. Since the selected lengths increase by a factor of four, a positive limiting frequency of ones precludes infinitely many all-zero selected words in any row. Indeed the total length up to the end of such a word is at most $4d_r/3$, so the difference of the prefix counts at its ends, divided by $d_r$, tends to $p$.

If $E_{s,r}$ occurs and $L_{s,r}(x)\le f(r)$ then this word is all zero after projection. We have therefore proved, for each fixed $f$, that almost surely simultaneously in $s$,
\[
          L_{s,r}(x)>f(r)
             \quad\text{at all but finitely many bad indices }r.
             \tag{3}
\]
The exceptional set of samples can depend on $f$. The crucial next step keeps that quantifier order.

For every bad row $s$ define $r_s(n)$ to be the first bad index of the selected parity at least $n$. It exists for every $n$. Form the set of functions
\[
      A_x=\{\,n\mapsto L_{s,r_s(n)}(x):s\text{ is a bad row}\,\}.
\]
Use the empty set on the global exception. For fixed $h\in\omega^\omega$ take $f(r)=\max_{n\le r}h(n)$ in (3). For each bad row, $r_s(n)\ge n$, so eventually $L_{s,r_s(n)}(x)>f(r_s(n))\ge h(n)$. Thus (1) holds for this $A_x$ under $m$. The lemma gives emptiness almost surely. Hence there are almost surely no bad rows for the selected parity. Forget the reserves, repeat for the other parity and intersect the two conull assertions. Each original row avoids the null test assigned to it. This is condition 3 of the frequency note.

The proof never fixes a single length function working on every bad row of every sample. Choosing the actual cutoffs after inspecting the stream and treating the resulting random permutations as fixed would not be justified by position invariance. The strict eventual comparison of sets of functions is what removes that dependence.

## 3. Removing the pair test

Here is a way to obtain all the priority comparisons without assuming that the pair frequencies exist. It ultimately suffices that, simultaneously almost surely, each raw column has ordinary limiting frequency $p$ of ones.

**Extracting a fair auxiliary law.** Divide each raw stream into consecutive blocks of lengths $2,4,8,\ldots$. In any stream of limiting frequency $0<p<1$ the fraction of ones in these blocks tends to $p$, by subtracting the counts at consecutive boundary lengths. In particular there is a first nonconstant block. On a nonconstant block of length $2^k$ the orbit size under cyclic rotation divides $2^k$ and is greater than one, hence is even. Read the parity of the least nonnegative rotation taking that word to its lexicographically first cyclic shift. Rotating the word by one toggles this parity. Indeed the two exponents differ by one modulo the even orbit size.

In each row use the parity of the first nonconstant block, assigning zero in the absence of such a block. Rotating *every* block of the row by one preserves which is the first nonconstant block. Performing these rotations in any prescribed subset of rows is a fixed position permutation. Almost surely every row has a first eligible block, so the output board law $\lambda$ is translation invariant. Permutations of the rows and both section identities lift to the disjoint streams of the original array. This supplies a fair law on $S$ from $\nu$, and all mixed integration orders on disjoint copies are available.

**No all-zero priority stream.** Let $U_s$ be an array of disjoint $\lambda$-streams. Write $q$ for the probability that some $U_s$ is all zero. Translation invariance shows that for every fixed array of targets $t_s\in T$,
\[
                   \Pr\{\exists s\quad U_s=t_s\}=q.
\]
Take independent $\nu$-streams $X_s$ from another raw block. At a fixed $X$ satisfying the simultaneous frequency condition, encode in $t_s=t_s(X)$ the increasing enumeration of the zeros in $X_s$. There are infinitely many. For example encode the successive gaps by runs of ones each terminated by a zero. This has a fixed decoder $e:T\to\omega^\omega$ whose values are strictly increasing, using the identity sequence for a failed code. Use any fixed code at rows having too few zeros. At fixed $U$ the array
\[
                       Z_s(n)=X_s(e(U_s)(n))
\]
has exactly the original raw $\nu$-array law, since the combined choice is a coordinate injection. Thus almost surely no $Z_s$ is all zero. On the other hand for almost every fixed $X$, a hit of the targets by $U$ produces an all-zero $Z_s$. Reversing the two integrations gives $q=0$.

Now for two disjoint independent arrays of $\lambda$-streams their termwise sum also has the raw law, by translation conditionally on the first array. Hence simultaneously no corresponding priorities tie. The same holds on any prescribed subarray and for countably many pairs of priority indices, as in the frequency note. Use these $\lambda$-priorities, independent of the enlarged $\nu$-words, in the finite-orbit argument. Their law is invariant under the required fixed reindexings. Section 2 now applies with no extra tie hypothesis.

It follows that for an interior bias **ordinary simultaneous single-digit convergence to $p$ is equivalent to the full criterion**. Conversely the criterion excludes the ordinary null exception, or simply use the pair bound of the frequency note and count the ones. This argument is specific to interior biases. At an endpoint the exact absence of every forbidden digit, as in the frequency note, is used instead.

## 4. A simpler fair criterion

If the board law itself is fair, it even suffices that, almost surely, each column have strictly positive lower density of ones. This precludes an all-zero row. By translation and the termwise sum argument it gives simultaneous absence of ties between corresponding priorities. The orbit argument can now use the entire group of binary translations on a word, since fixed translations on all the words preserve the original law. This group is transitive on the words, so arbitrary simultaneous word bijections preserve the whole array law. No conditioning on weights or padding is required.

In the strip construction of §3 of the frequency note replace $d_r$ by $2^{2^r}$, and if necessary increase each $h_{r+1}$ so that $h_{r+1}-h_{r-1}\ge d_r$. Increasing this boundary when it is chosen does not affect the previous mass estimates. For the fair law the fraction of exceptional words is below $2^{-d_r}/4$. Thus an arbitrary word permutation can put all exceptional words into the all-zero prefix of length $d_r$. Apply these permutations to one parity of strips and concatenate the projected prefixes as before. The sum of the preceding lengths divided by $d_r$ tends to zero. Infinitely many all-zero prefixes would force lower density zero in that output stream. This contradicts the hypothesis applied to the raw output array. Use both parities to finish.

Conversely the criterion gives ordinary limiting density $1/2$ in every stream simultaneously. By the bias comparison the test of positive lower density is therefore equivalent to the column test for a fair Fubini law on $S$.
