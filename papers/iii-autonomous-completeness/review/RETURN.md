# Integer substitution and one geometric return

Mathematical follow-up to *Autonomous completeness and substitution for Fubini measures*, Paper III, §§7, 12–15. The article version used here has main source SHA-256 af148e1fc650f72bcda3b3af6a55cc7d56a2e73e5eafc76d1ceba95a533836c5 and applications source SHA-256 55037f043d41942bb2c3cd37f308e9ffbb245e297386e02b209062f06499bd2c. This note is separate from that manuscript.

## The reduction

Work in ZF with a Fubini measure \(\mu\) on the full power set of \(2^T\), \(T=2^\omega\), in the sense of III. Assume autonomous completeness. Here integers are elements of \(\omega=\{0,1,\ldots\}\). Other countable labels can be used after specifying injections into \(\omega\). Laws and comparisons below are on **all subsets** of the indicated targets. All supports and the packet copies are given, with the placements as in §1 of III. Put
\[
          q_m=2^{-m-1},\qquad m=0,1,\ldots .
\]
In each row \(j\) take independent copies of its packet, on disjoint raw positions. On each packet read an arbitrary integer \(C_j\) with distribution \(q\). Observe also an integer mark \(M_j\) from that same packet, with
\[
                0\le M_j\le f_j(C_j)
\]
for a specified integer-valued function \(f_j\). The bound can vary arbitrarily with row and label. There is no approximation hypothesis on the tests on individual packets. Number the packets from zero, and put
\[
          N_j=\min\{n\ge1:C_{jn}=C_{j0}\}.
\]
Each search terminates almost surely, by conditioning inside a single row on its initial label, and all terminate simultaneously by autonomous completeness. Use index zero on failure.

**Theorem 1.** The following assertions are equivalent.

1. For all autonomous arrays of arbitrary integer reports, equality of the individual distributions implies equality of the full joint laws.
2. For all the packet systems above,
   \[
                  (M_{j0})_j\ \sim\ (M_{j,N_j})_j .
                  \tag{1}
   \]
3. For all autonomous single-packet systems \(C_j\) of this fixed geometric law, if two marks \(M_j,M'_j\) obey the displayed type of bounds and have the same ordinary conditional distribution given \(C_j=m\) for each \(j,m\), then the two mark arrays have the same law.
4. For all the packet systems above, simultaneous reversal of packets zero through \(N_j\) in each row preserves the full array of *reported pairs* \((C_{jn},M_{jn})_{j,n}\) in law.

It is enough in 2 and 3 to consider the very special labels \(C=\max(A,B)\) in the proof below. In particular they can each be obtained from one arbitrary integer report and fresh ordinary streams.

Only the first mark is tested in (1). There is no assertion in condition 2 that the transformation preserves all unreported raw data. A [stronger equivalence concerning the raw packets](RAW.md) uses the same stop.

**Proof of 1 implying 4.** Every pair of integer labels can be coded by a single integer. Under 1 replace the entire array of pairs by its ordinary interval samplers on disjoint streams. For these samplers the indicated stop is determined by the labels, and is unchanged by reversal, because its endpoints have the same \(C\)-value and the interior of the interval avoids that value. The proof of III, Theorem 12.3, applies to the samplers. In detail, every sampled pair is decided by a finite initial word almost surely, and there is a common conull set for all these individual decisions by autonomous completeness. In each row take the least square of trials and digits deciding the stopped prefix and containing it on the trial axis. It is a prefix in the shell enumeration. Its least size is preserved by reversal, since the list of deciding lengths is reversed. Apply III, Lemma 12.2, to reverse the prefix square, then Lemma 2.2 to reverse the further digits, using the stop now known from the earlier shells. Thus the whole array of pairs has its original law. This proves 4, and 4 implies 2 by projection.

**Proof of 2 implying 3.** Freeze the whole array of initial packets. Write \(c_j\) for its label vector. In the future array use the tests
\[
      W_{jn}=
       \begin{cases}
         M_{jn},& C_{jn}=c_j,\\
         *,& C_{jn}\ne c_j,
       \end{cases}
       \qquad n\ge1 .
\]
For each frozen array the range in row \(j\) is contained in \(\{*,0,\ldots,f_j(c_j)\}\). These are finite answers on disjoint supports. The analogous tests for \(M'\) have the same individual distributions and common finite answer sets after enlarging each bound if needed. III, Theorem 7.1, gives equality of the entire future \(W\) laws. The first nonstar entries are the returned marks, almost surely. Here the searches also terminate simultaneously on *each fixed* vector \(c\), by autonomy on the future rows and the strict positivity of every \(q_m\). Integrate in the first packets by the section identities and apply (1) to both systems. This proves 3. It did not require conditioning on a vector of positive probability.

In fact the future argument gives an exact formula useful even without (1). At fixed \(c\) the returned marks have the law of fresh interval samplers with probabilities
\[
             w_j(c_j,i)=\Pr(M_j=i\mid C_j=c_j).
             \tag{2}
\]
Indeed in the comparison array for \(W\), first test a fresh independent stream at threshold \(q_{c_j}\) and on success use a second independent stream to sample (2). The first success indices depend only on the first streams. At fixed such indices the chosen second streams have their full raw joint law by one coordinate injection. Integrating proves the formula.

**Proof of 3 implying 1.** Fix arbitrary autonomous integers \(K_j\). A row with a point mass can be replaced by its deterministic value simultaneously by autonomy. The other rows admit a common indexing by a subset of \(T\) by III, Lemma 1.4, applied to the event of the least answer of interior probability. Thus fresh streams and countably many packet copies fit, with no simultaneous choice from the supports. The same reasoning applies to the systems in 2–4 using the event \(C_j=0\).

Work first in one row. Let \(F(k)=\Pr(K\le k)\), \(F(-1)=0\). Replace unsupported values on the null exceptional set by the least supported value. This changes no report almost surely in the whole array by autonomy. Using a fresh uniform \(V\) in \([0,1)\), put
\[
       U=F(K-1)+(F(K)-F(K-1))V .
\]
In this one row \(U\) has ordinary uniform interval probabilities by summing the contributions of its disjoint intervals. We are not assuming any law for the whole \(U\)-array. Set
\[
 d_m=\sqrt{1-2^{-m-1}}\quad(m\ge0),\qquad d_{-1}=0,\quad
 A=\min\{m:U<d_m\},\qquad f(m)=\min\{k:F(k)\ge d_m\}.
\]
These integers exist since the two distribution functions tend to one and \(U<1\). The function \(f\) is nondecreasing and \(K\le f(A)\), since otherwise \(U\ge F(K-1)\ge d_A\).

From a new stream take \(B\) with distribution function \(d\), independently of the first row data. Then \(A,B\) are independent with that same ordinary distribution. In particular
\[
            C=\max(A,B),\qquad
            \Pr(C\le m)=d_m^2=1-2^{-m-1}.
\]
Thus \(C\) has exactly the prescribed geometric law.

Use \(M=K\) and, from a further fresh stream, sample \(M'\) with probabilities
\[
              w(B,i),\qquad w(m,i)=\Pr(K=i\mid A=m).
\]
All these probabilities are ordinary ratios at positive masses \(d_m-d_{m-1}\). The sampler at \(m\) uses only \(0,\ldots,f(m)\), so both \(M,M'\le f(C)\). Given \(A=a,B=b\), the conditional laws of \(M,M'\) are \(w(a,\cdot)\) and \(w(b,\cdot)\) respectively. The ordinary law of \((A,B)\) is symmetric and the event \(\max(A,B)=m\) is symmetric. Summing over this finite set of pairs proves that the two marks have the same law given \(C=m\).

Apply 3. The mark array \(M'\) uses only the two fresh streams for \(B\) and the mark sampler, ignoring all original inputs. It has the individual law of \(K\). Interleaved as one stream it is finitely decided almost surely, since each interval comparison is settled away from a countable set of endpoints. By III, Theorem 3.1, it has exactly the full joint law of the separate canonical interval samplers of the \(K_j\) distributions. Thus \(K\) has that law as well. Comparing two systems with the same individual laws now gives 1. This proof used 3 only for the special maxima above, and the implication from 2 to 3 kept \(C\) unchanged. \(\square\)

## What failure would look like

If integer substitution fails, 1 fails for some family against its canonical interval samplers. The construction just given produces a fixed geometric-label family \(C=\max(A,B)\) and two bounded marks for which the original full laws differ but the first-return mark laws coincide. At least one original law differs from its returned law. Thus there is a single chosen mark and test giving a positive difference in probabilities in (1).

In fact (1) then fails with probabilities **one and zero** for a test of just the marks. Repeat all rows independently in countably many disjoint panels of an enlarged array. In each panel test the separating event, and use as the new event convergence of the frequencies along lengths \(2^n\) to the original probability. For the original marks this has probability one. For the returned marks it has probability zero, by convergence to the distinct returned probability. In both cases the variance is bounded by \(2^{-n}\) by finite independence, so convergence follows by summing the probability bounds at each fixed positive rational tolerance. The amplified row set still embeds into \(T\).

Consequently 1 is also equivalent to the following very weak recurrence assertion. In each indicated geometric-label system, given any conull test of the entire reported pair array, some packet array on which all rows return passes that test both before and after simultaneous reversal. Indeed 4 gives a conull set of such arrays. Conversely after amplification take the conull event \(E\) of the original first marks whose returned probability is zero. For clarity, the latter by itself need not give a pointwise exclusion with the same mark-only test. Intersect the pre-reversal event \(E\) with the complement of its inverse image under reversal, and with the event of all returns. The result is conull, and no two arrays related by reversal can both belong to it.
