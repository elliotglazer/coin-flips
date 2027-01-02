# Replacement with noisy commands at the first limit

Research note, 1 January 2027

## Scope and results

Work in ZF. Let \(T=2^\omega\) and assume a fair Fubini measure on
the full power set of \(2^T\), with autonomous completeness (AuC),
as in Part III. Use its raw marginals throughout. All assertions
of equality in law concern every subset. This note is independent
of the model of Part IV.

A binary command can call for an arbitrary batch of sites. Its
probability may depend on the whole record of the data opened
so far. We compare two rules using the same batches at the same
histories, with different probabilities of issuing the commands.

* The part of the actual law where the finite likelihood ratios
  remain bounded agrees exactly with its law after replacement
  if the reference rule has replacement. Any discrepancy lives on
  the remaining part, singular to the reference. There is an exact
  pathwise Hellinger criterion for these two parts.
* For a fair reference, pointwise perturbations bounded by
  \(\epsilon_n\) in round \(n\) inherit replacement whenever
  \(\sum_n\epsilon_n^2<\infty\). The commands may be arbitrary
  tests of whole new pilot blocks. The proof retains all the
  pilot bits, including those revealing more than the commands.
* For **each** divergent square sum, the corresponding inheritance
  assertion is equivalent to unrestricted replacement through
  \(\omega\). Even reference rules making only finitely many
  nonempty data requests almost surely suffice for this equivalence.
  With batches specified by the binary command history alone,
  the sharp converse is equivalence to the countable-menu problem.

These results give a boundary for the perturbation principle. They
leave the unrestricted deterministic question in Part III open.

## 1. Experiments

Let \(I\hookrightarrow T\) be the data sites and write \(x\) for their
raw contents, with law \(\mu_I\). Take additional disjoint raw pilot
blocks \(V_n\), one for each \(n<\omega\), all disjoint from \(I\).
The total system of sites has a given injection into \(T\).
An optional fixed batch of data may be read at the start.

At a binary history \(s\) of length \(n\), a prescribed test
\(F_s(x,V_n)\) issues a bit \(i\). The rule then reads a fresh
subset \(B_{s,i}(x)\) of the data sites. The test as a function
of the pilot, and both proposed batches, are determined by \(s\)
and the data previously read. Specify them also at histories of
probability zero. More formally one can replay a forced command
string on any \(x\), ignoring pilots, to compute the record there.
Only the earlier commands and disclosed data enter the test and
batch specifications. Each round uses at most two ordinary
inspection rounds, so the length is at most \(\omega\).

Write \(a\in 2^\omega\) for the commands, \(U(x,a)\) for the data
left unread in this replay, and
\[
            R_a(x,z)=x[U(x,a)\gets z]
\]
for the filling from independent raw data \(z\). Replay at
\(R_a(x,z)\) gives exactly the same record along \(a\). In
particular, at all prefixes of \(a\) the pilot tests as functions
and the proposed batches agree for the two inputs.

The probabilities
\(p_s(x,i)=\Pr\{F_s(x,V_{|s|})=i\}\)
are taken on a fresh pilot block with \(x\) fixed. A reference
\(r_s(x,i)\) is any other probability vector determined by the
same history and revealed data. For fixed \(x\), generate commands
by independent stream thresholds with these probabilities. Use
one stream per round, coding all by one interleaved stream. Denote
the resulting full laws by \(P_x,Q_x\) for \(p,r\). For example,
write
\[
 P_x[s]=\prod_{j<|s|}p_{s|j}(x,s_j),
 \qquad Q_x[s]=\prod_{j<|s|}r_{s|j}(x,s_j).
\]
For each fixed \(x\) these are coded Borel samplers in the interleaved
stream. No descriptive hypothesis is placed on their dependence on \(x\).

Let \(\eta\) be the law obtained by sampling \(x\), then \(a\)
from \(P_x\). Define \(\zeta\) using \(Q_x\). The notation
\(\eta R\) denotes the law of \((R_a(x,z),a)\) from \(\eta\)
with independent \(z\), and likewise for \(\zeta R\).

**Pilot lemma.** The actual pair \((x,a)\) has law \(\eta\).
The discrepancy in total variation between the full original
and replaced boards is precisely
\(\|\eta-\eta R\|_{\rm TV}\), using the supremum over events.
This holds for any pilot tests as above realizing \(p\).

**Proof.** Fix \(x\). At level \(n\) provide a separate fresh
copy of the pilot block for every \(s\in 2^n\). Read at the address
of the earlier commands. The selected blocks have the original
joint law by Part III, the table address lemma in the section
on earlier inputs and public answers. Pad the tables to all real
addresses if necessary. Earlier commands are computed from the
earlier selected blocks with \(x\) fixed.

Now on the whole countable tree use Part III's finite-answer
substitution and reconstruction theorems. In each cell \(s\)
take the command by the interval sampler with probabilities
\(p_s(x,\cdot)\). Reconstruct the cell from its command and
an independent auxiliary block, using the row formula in the
reconstruction theorem. All cell commands and contents have
their original joint law. The formulas use just the individual
test and block, with fixed auxiliary addresses. Use the copy
formula also when two tests coincide, use a fresh block for
deterministic cells, and set a default for an impossible answer.
This makes the construction uniform in \(x\), without selecting
versions of conditional laws.

The path uses just the array of commands. It has law \(P_x\),
by the same table address lemma applied to the independent
sampling streams. With the path \(a\) fixed, the auxiliary
blocks at its successive cells have their raw joint law by
coordinate injection, independent of the command table.
Consequently the joint law of \((x,a,(V_n)_n)\) is obtained
by sampling \((x,a)\) from \(\eta\), then using a fixed fresh
auxiliary array \(w\) to output
\[
                  (x,a,G(x,a,w)).
\]
Here \(G\) reconstructs just the cells on the path. The
reconstruction along \(a\) uses only the tests there, so
\(G(x,a,w)=G(R_a(x,z),a,w)\) pointwise. The replaced law is
therefore obtained by the same randomization from \(\eta R\).
Such a common randomization cannot increase total variation,
by integrating bounded tests with values in \([0,1]\). On
both boards \(a\) can be read by running the actual rule, so
projection recovers the discrepancy of the two pair laws.
This proves the lemma. \(\square\)

A pilot bank at level \(n\) may consist of many disjoint whole
packets, with the rule actually opening just one packet there
chosen by \(s\) and the earlier disclosed data. Apply the lemma
as if the entire bank were read, with the test ignoring the other
packets. For the actual inspection one must also refresh the
unopened packets. At fixed \(x\) the pilot inspection opens one
whole packet at each step. Label each packet that can be chosen
by the least finite history selecting it in length-lexicographic
order. Group all remaining bits into one unused fiber. Thus no
enumeration of the original packet family is needed. Part III,
the corollary on opening large pieces, gives replacement of the
remaining packets with the pilot record unchanged. Integrate
in \(x\), then apply data replacement. These two operations on
disjoint groups of sites give exactly the actual replacement,
using independent fresh bits. The first preserves the original
law. Thus actual replacement and data-only replacement have
the same output law, retaining the exact discrepancy identity
also in this variant.

## 2. The regular and singular parts

Set \(L_n(x,a)=P_x[a|n]/Q_x[a|n]\), with \(0/0=0\) and
positive over zero infinite. Define
\[
 \begin{aligned}
 D_K&=\{(x,a): \sup_n L_n(x,a)\le K\},\qquad K=1,2,\ldots,\\
 D&=\bigcup_K D_K,\qquad N=D^c,\\
 H_s(x)&=\sum_{i<2}
      \big(\sqrt{p_s(x,i)}-\sqrt{r_s(x,i)}\big)^2 .
 \end{aligned}
\]
The likelihood limits and all these tests are unchanged under
\((x,a)\mapsto(R_a(x,z),a)\).

**Theorem 1.** Suppose \(\zeta R=\zeta\). Then
\[
  \eta|D=(\eta R)|D=L\,\zeta,\qquad
  \zeta(N)=0,\qquad
  L=\mathbf1_D\lim_n L_n
\]
where the formula for \(L\) is used on \(D\) when the limit
exists and \(L=0\) elsewhere. In particular
\[
 \|\eta-\eta R\|_{\rm TV}
    =\|\eta|N-(\eta R)|N\|_{\rm TV}\le\eta(N).
\]
Up to an \(\eta\)-null event the set \(D\) consists exactly of
the paths satisfying both
\[
      Q_x[a|n]>0\quad(n<\omega),\qquad
      \sum_{n<\omega}H_{a|n}(x)<\infty .
\]
Thus the only possible obstruction relative to this reference is
a failure of replacement on the singular part. Positive singular
mass alone does not imply a failure.

**Proof.** First fix \(x\) and suppress it. In the following
calculations conditioning at a finite level means simply averaging
on each positive cylinder there.

**Likelihood comparison on every subset.** The first cylinders
at which \(L_n>K\) are disjoint and have total \(Q\)-mass at
most \(1/K\) by comparison with their \(P\)-masses. Thus
\(Q(N)=0\). Under \(Q\), \(L_n\) is a nonnegative supermartingale
since children with zero \(Q\)-mass contribute nothing. Killing
it upon exceeding \(K\) gives a bounded supermartingale
\(M_n=L_n\mathbf1_{\{\max_{j\le n}L_j\le K\}}\), defined as
zero when killed.

For clarity, a supermartingale \(M_n\in[0,K]\) converges almost
surely here by the following elementary argument. Write
\(d_n=M_n-\mathbb E_n M_{n+1}\ge0\). Then
\(\sum_n\mathbb E d_n\le K\) and
\[
 \sum_n\mathbb E(M_{n+1}-M_n)^2\le K^2+2K^2
\]
by expanding, telescoping the squares and bounding the drift
term \(2\mathbb E(M_n d_n)\). The centered increments
\(M_{n+1}-\mathbb E_n M_{n+1}\) therefore have summable second
moments. Any such sequence of martingale differences has almost
surely convergent sum. Indeed, for a finite tail the probability
of a partial sum of absolute value at least \(b\) is bounded
by \(b^{-2}\) times the sum of the second moments there. Split
by the first crossing and average the final square over that
level to obtain this bound. Take increasing finite endpoints
and then the least starting indices making the variance tails
less than \(2^{-4j}\), with \(b=2^{-j}\). Summability gives
the Cauchy property. The nonnegative drifts have finite sum
almost surely, which proves the assertion.

At any cylinder \(B\), once its length has been passed,
\[
       \int_B M_n\,dQ
           =P\big(B\cap\{\max_{j\le n}L_j\le K\}\big).
\]
An \(n\)-cylinder of zero \(Q\)-mass with positive \(P\)-mass
has already been killed. Bounded convergence gives
\(\int_B\mathbf1_{D_K} L\,dQ=P(B\cap D_K)\).

Ordinary cylinder uniqueness by itself would be insufficient
for the next step. On the \(P\) sampler keep the path only on
\(D_K\) and with an extra independent acceptance probability
\(1/K\). On the \(Q\) sampler accept with probability
\(\mathbf1_{D_K}L/K\). Use a cemetery output on rejection,
coding acceptance by an initial one followed by the path and
rejection by the zero stream. Both samplers are coded Borel maps
from one interleaved raw stream. For the fixed \(x\) all weights
form countable tables, and the likelihood tests and limits use
specified countable operations. The cylinder probabilities of
the two outputs agree by the preceding calculation, including
the rejection mass. Part III's stream observation theorem on one
row gives equality on every set of outputs. Hence
\(P|D_K=\mathbf1_{D_K} L Q\) on the full power set. Increase
\(K\) to obtain \(P|D=LQ\).

**Pathwise Hellinger test.** Work now under \(P\), discarding
the null event of ever using a zero-probability \(P\)-edge.
At prefix \(s=a|n\) put
\[
       u_n=\sqrt{r_s(a_n)/p_s(a_n)}-1,\qquad H_n=H_{a|n}.
\]
Then \(\mathbb E_n u_n=-H_n/2\) and
\(\mathbb E_n u_n^2\le H_n\), by summing over the positive
\(p_s\) terms.

For each integer \(k\) include increment \(n\) only when
\(\sum_{j\le n}H_j\le k\), a condition known at level \(n\).
The centered included increments have summable second moments
bounded in total by \(k\), so their sum converges by the same
maximal bound. The included quadratic sum of the \(u_n\)'s is
finite almost surely by expectation. Taking all \(k\), on
\(\sum H_n<\infty\) both \(\sum u_n\) converges and
\(\sum u_n^2<\infty\) almost surely. When every used edge
has positive \(r\)-probability, \(\prod_n(1+u_n)\) thus has
a strictly positive finite limit by the logarithm estimate
near one. Its partial products are the reciprocal square roots
of \(L_n\). This proves membership in \(D\).

Conversely put \(Z_n=\sqrt{Q[a|n]/P[a|n]}\). Then
\(\mathbb E_n Z_{n+1}=Z_n(1-H_n/2)\), even after an edge of
zero reference probability. Telescoping expectations shows
\(\sum Z_n H_n<\infty\) almost surely. On \(D_K\) every used
edge has positive reference probability and \(Z_n\ge K^{-1/2}\).
This proves the other implication.

**Transfer.** Integrate the fixed-\(x\) identities to obtain
\(\zeta(N)=0\) and \(\eta|D=L\zeta\). The replacement keeps
\(D,N,L\) unchanged for every \(x,a,z\). Thus on \(D\) the
law after replacement is
\[
         (\eta R)|D=(L\zeta)R=L(\zeta R)=L\zeta .
\]
The identity for the possibly unbounded weight follows by
truncation. This proves all the assertions. \(\square\)

## 3. Square-summable perturbations

When \(r_s(x,1)=1/2\), write
\(b_s(x)=p_s(x,1)-1/2\). Since
\((\sqrt u-\sqrt v)^2=(u-v)^2/(\sqrt u+\sqrt v)^2\)
for \(v>0\), one has \(H_s(x)\le4 b_s(x)^2\).
Thus if the fair reference has replacement and
\[
              \sum_n b_{a|n}(x)^2<\infty
                 \qquad\text{for }\eta\text{-almost every }(x,a),
\]
then the actual full board has replacement by Theorem 1 and
the pilot lemma. No uniform bound on the sum is required.
If both reference probabilities are uniformly bounded below
by a positive constant, the corresponding square bound holds
with a changed constant. The reference floor or the Hellinger
form matters for general comparisons.

Two useful ways to verify the reference hypothesis are as follows.

1. If the batches \(B_{s,i}\) are fixed sets depending only on
   the public commands, any reference probabilities independent
   of \(x\) work. Fix the entire reference path and fill a fixed
   subset of the data from fresh bits.
2. Suppose the fair reference makes only finitely many nonempty
   data requests almost surely. Truncate its data requests after
   \(m\) stages. For each fixed fair stream of commands the
   truncated rule has replacement by the finite-round identity,
   even if the batches depend on the disclosed data. The chance
   of a later nonempty request tends to zero on the joint law.
   Couple the full and truncated fillings with the same fresh
   data and keep the same fair path. This proves
   \(\zeta R=\zeta\).

**Example.** Give each node of \(2^{<\omega}\) a disjoint
nonempty chamber of data, possibly of size \(|T|\). At stage
\(n\) take the next direction and open every chamber in the
discarded child cone. Use probability
\[
      p_s(x,1)=\tfrac12+\frac{(-1)^{f_s(x)}}{8(n+1)}
               \qquad (|s|=n),
\]
where \(f_s\) is any bit computed from previously opened chambers
and a fixed initial data batch. Fresh pilots can be stream
thresholds or arbitrary tests of the same probability. The
unopened chambers lie along the selected branch. Full replacement
holds, although the absolute deviations have divergent sum.
No finite prefix gives an atom for the final branch under fresh
continuation. Indeed the chance of any specified next \(m\)
directions is at most \((5/8)^m\) by the fresh pilots.

Even the first direction may have no finite-word approximation.
Take an initial raw stream \(u\), a bit \(f_\varnothing(u)\)
fair and independent of every finite cylinder, and an independent
uniform threshold pilot. Such a bit is obtained by a raw coloring
of \(T\) as in Part III, the discussion following the panel
corollary. When the uniform number is strictly between \(3/8\)
and \(5/8\), the direction determines that bit. At fixed pilot
in this interval any finite-coordinate predictor on the initial
stream and independent remaining inputs has error \(1/2\).
Thus every finite-coordinate predictor has error at least \(1/8\).

## 4. A sharp converse on arbitrary data sites

Fix numbers \(0\le\epsilon_n\le1/4\). Let \(\mathcal P\)
denote replacement after \(\omega\) rounds for every inspection
on sites embeddable in \(T\). Define \(\mathcal B_\epsilon\)
by the following assertion.

> In every experiment of Section 1 where the fair reference
> makes only finitely many nonempty data requests almost surely,
> full replacement holds whenever
> \(|p_s(x,1)-1/2|\le\epsilon_{|s|}\) at every history.

**Theorem 2.** If \(\sum_n\epsilon_n^2<\infty\) then
\(\mathcal B_\epsilon\) holds. If this sum diverges then
\(\mathcal B_\epsilon\) is equivalent to \(\mathcal P\).
For the implication to \(\mathcal P\) it suffices to test even
independent command bits with the fixed probabilities
\(1/2+\epsilon_n\).

**Proof.** The convergent case is Section 3. Every experiment
in the assertion is itself an inspection of length at most
\(\omega\), so \(\mathcal P\) always suffices.

Assume divergence. Partition the natural numbers into successive
finite nonempty intervals \(J_k\) by taking the first endpoints
such that \(A_k=\sum_{n\in J_k}\epsilon_n^2\ge 2^{k+2}\).
For a command path \(a\) set
\[
           S_k=\sum_{n\in J_k}\epsilon_n(2a_n-1).
\]
Call block \(k\) a success if \(S_k>A_k\). With independent
fair commands the mean is zero and the variance is \(A_k\).
With independent commands of probabilities \(1/2+\epsilon_n\)
the mean is \(2A_k\) and the variance at most \(A_k\).
Chebyshev's inequality bounds the fair success probability
and the perturbed failure probability by \(1/A_k\). Hence
almost surely there are just finitely many successes in the
first experiment and all but finitely many blocks succeed in
the second.

Now take an arbitrary inspection on the data board. Make no
data requests except at the end of a successful block. At such
a time run exactly the next round of that inspection, counting
even an empty request as a round. The fair reference satisfies
the required hypothesis. On the perturbed law, every original
round is run at a finite time almost surely and the unread data
are exactly those of the original inspection. Apply
\(\mathcal B_\epsilon\) using fresh stream pilots and project to
the data. This proves \(\mathcal P\). \(\square\)

The clock in this argument separates two laws of the public
commands. The next version prevents a command from triggering
an arbitrary data-dependent batch.

## 5. When every proposed batch is fixed by public commands

A countable menu inspection has at each round a fixed numbered
list of proposed subsets of \(I\), from which it picks a proposal
by any function of its previous record. Only the fresh part is
opened. Equivalently the list may depend on earlier menu indices,
since finite lists of integer indices have given codes. Write
\(\mathcal M\) for replacement in all such inspections. Write
\(\mathcal C_\epsilon\) for the conclusion of
\(\mathcal B_\epsilon\) for fixed public batches \(B_{s,i}\),
dropping the condition on the number of reference requests.

**Theorem 3.** If \(\sum_n\epsilon_n^2<\infty\) then
\(\mathcal C_\epsilon\) holds. For every divergent square sum
\(\mathcal C_\epsilon\) is equivalent to \(\mathcal M\). Here
one may restrict to one fixed pilot stream at each stage,
always opened, with ordinary threshold tests conditional on
the earlier data, in the implication to \(\mathcal M\).

**Proof.** Section 3 gives the first claim. For the implication
from \(\mathcal M\), read each whole pilot bank in one round
and use the next round to read the indicated data. At each
fixed level this gives a finite menu of data batches and a
fixed pilot request. The optional one-packet convention follows
afterwards by the last paragraph of the pilot lemma.

Conversely let a countable-menu inspection be given. Encode an
intended menu index \(j\) by \(j\) ones followed by a zero.
Fix \(\delta>0\) and partition the command stages into finite
blocks as before, now requiring
\(A_k\ge 2^{k+2}/\delta\). In a block transmit one intended bit
\(b\) by the probabilities
\[
           p_s(x,1)=\tfrac12+(2b-1)\epsilon_n
                  \qquad (n\in J_k).
\]
Keep the intended bit fixed throughout the block. Decode a one
if \(S_k>0\), and a zero otherwise. Conditional on the whole
data board and all preceding pilot blocks, the sign-adjusted
sum has mean \(2A_k\) and variance at most \(A_k\).
Thus the conditional error probability is at most \(1/(4A_k)\).

At the end of each block append the decoded bit to the public
word. Whenever a zero completes a code, open the indicated
fresh part of its menu proposal. This request set is a function
of the public commands alone. Compute the intended bits from
the original rule and the data returned so far, proceeding
through a code in order. At any previous decoding mistake,
detectable by replay on the disclosed data, use arbitrary
default intended bits thereafter. The public decoder continues
without consulting this error flag. In particular even at
erroneous histories the requests remain fixed by the public
commands.

Except with probability at most \(\sum_k 1/(4A_k)<\delta\),
every bit is decoded correctly. On that event each original
round is performed after finitely many pilot stages, and the
two unread sets agree. Apply \(\mathcal C_\epsilon\) and use
the same fresh data in both replacements. The discrepancy
for any data event in the original inspection is at most
\(\delta\). Let \(\delta\) tend to zero. \(\square\)

Even a countable board may admit uncountably many different
proposals at one round. The countable-menu theorem makes no
reduction of those inspections to countable menus.

## Dependencies and limits

The probabilistic inputs from Part III are the finite-answer
substitution and reconstruction theorems, the table address lemma,
the one-row stream observation theorem, and the finite-round
replacement identity. The optional pilot-packet statement also
uses the corollary on opening large pieces. The likelihood
calculation is on binary prefix cylinders. The use of the
stream theorem is what extends the calculation to all subsets.
No tail event, regular conditional distribution on a full power
set, or choice of a strategy witness for each possible parameter
is needed.
