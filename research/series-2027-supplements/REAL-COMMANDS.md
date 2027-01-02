# Likelihoods on the full power set for successive real observations

Research note, 1 January 2027

## 1. Statement

Assume ZF and a fair Fubini measure on \(2^T\), \(T=2^\omega\),
with autonomous completeness (AuC), as in Part III. A raw array
means a marginal of this law. Write \(\tau\) for the raw stream
law. In particular, the law on a countable sequence of raw
streams is obtained by interleaving. Equality in law below always
means equality on all subsets.

Consider two systems of successive observations. At a finite
history \(h\in T^{<\omega}\), the next observation is a real
in \(T\), obtained by applying a supplied coded Borel map \(F_h\)
or \(G_h\) to a fresh raw stream. The two systems give laws
\(P,Q\) on \(T^\omega\). The maps may depend **arbitrarily**
on \(h\). Even a two-step observation can use a non-Borel test
of the first real to choose the second map, so the sampler of
the entire path need not be Borel. Use the raw sequence of input
streams in each system. For \(s\in T^\omega\) the history through
\(n\) observations is denoted by \(s|n\).

Write \(p_h,q_h\) for the one-step laws and
\(\alpha_h=(p_h+q_h)/2\). We use Borel densities
\(f_h=dp_h/d\alpha_h\), \(g_h=dq_h/d\alpha_h\) constructed
below. Define
\[
\begin{aligned}
 H(h)&=\int_T(\sqrt{f_h}-\sqrt{g_h})^2\,d\alpha_h,\\
 p_n(s)&=\prod_{j<n} f_{s|j}(s_j),\qquad
 q_n(s)=\prod_{j<n} g_{s|j}(s_j),\\
 L_n(s)&=p_n(s)/q_n(s),\qquad
 D=\{s:\sup_n L_n(s)<\infty\}.
\end{aligned}
\]
Use \(0/0=0\) and positive over zero infinite.

**Theorem.** On the full power set of the path space,
\[
           Q(D^c)=0,\qquad P|D=LQ,
 \qquad   L=\mathbf1_D\lim_n L_n .
\]
Use zero off \(D\) and where the limit does not exist. Up to
a \(P\)-null event, \(D\) is exactly
\[
       \{s:(\forall n)\ q_n(s)>0,\quad
                       \sum_{n<\omega}H(s|n)<\infty\}.
\]
In particular only locally forbidden observations or divergent
Hellinger sums can carry the part singular to \(Q\). Section 6
applies the assertion to replacement with real commands.

The main issue is passing from finite likelihoods to arbitrary
path tests. Even an identity on all finite histories need not by
itself identify two probabilities on all subsets of a path space.
Our proof constructs coupled samples in blocks of increasing
finite lengths. No uniform bound on those lengths and no
regularity in the earlier observations are needed.

## 2. Single steps and tables

We recall three inputs from Part III.

* The stream observation theorem identifies the full laws of
  simultaneous rowwise coded Borel maps from disjoint raw
  streams whenever the corresponding cylinder output
  probabilities agree in each row. The row set may be any
  set with a given injection into \(T\). Finite tuples of
  streams can be interleaved.
* Finite-answer substitution identifies the full law of
  arbitrary binary reports on disjoint raw blocks with the
  law of the corresponding independent threshold samplers.
  Tests within a block need no Borel hypothesis.
* The table address lemma gives the raw joint law for a
  recursively selected entry of each of disjoint raw tables,
  where the address is a function of the selected contents in
  a specified countable set of earlier tables. The dependency
  order is well-founded, with the predecessor enumerations
  supplied. Addresses are reals.

We will use the following consequences.

**Densities.** For two given maps \(F,G\) as at one history,
omit the history subscript. On positive \(\alpha\)-mass
length-\(m\) cylinders \(B\), use \(f_m=p(B)/\alpha(B)\)
there and put \(f_m=1\) on the others. These bounded cylinder
functions satisfy the averaging identities of a martingale.
Take their pointwise limit where it exists and use one otherwise.
The limit exists almost surely by the bounded martingale argument
in Section 5. The result \(f\) satisfies \(0\le f\le2\) and
\(\int_B f\,d\alpha=p(B)\) on cylinders. Set \(g=2-f\).

In fact these are densities on all subsets. From the mixture
sampler for \(\alpha\) accept the point \(t\) with probability
\(f(t)/2\), returning a cemetery symbol on rejection. Compare
with the sampler for \(p\) accepted with independent probability
\(1/2\). Use a first bit to distinguish the cemetery symbol.
The resulting maps on interleaved streams are coded Borel and
match on cylinders. The stream theorem gives equality on all
subsets. This proves the assertion for \(f\), hence for \(g\).

**A diagonal coupling.** At a common history generate the pair
\(A,B\) in two ways. Starting with \(A\) from the first sampler,
use \(B=A\) with probability
\(\min(f(A),g(A))/f(A)\) when \(f(A)>0\). Otherwise use an
independent sample from the residual density \((g-f)_+\)
normalized against \(\alpha\). Use fresh mixture trials with
acceptance probability \((g-f)_+/2\) and take the first success.
Use fixed defaults on null cases, including the unused residual
when the two laws agree. In reverse start with \(B\) from the
second sampler and interchange \(f,g\). Both constructions give
the same diagonal measure with density \(\min(f,g)\) against
\(\alpha\), and the same off-diagonal product of the two
normalized residuals multiplied by their common mass.

Indeed the residuals are on disjoint sets. The formulas use
Borel maps of independent streams at this fixed history.
At different histories of the two processes simply use the
independent pair of their respective next laws.

**Iterating a pair coupling.** Given a real-indexed family of
paths, each of a specified finite or countable length, use a raw
array of streams for their inputs. At each step, the two methods
of drawing the next pair above give identical *full joint laws*
of the arrays of pairs, even when the next one-step maps in each
method depend arbitrarily on the earlier observed pairs in that
path. Here we require the two methods to give the same pair law
at every fixed pair history.

To see this, supply a separate table for each path and step,
with separate cells indexed by all pairs of finite histories
there. These fit in \(T\), padding as necessary. A cell contains
all the streams used at one step, interleaved. Apply the stream
theorem to every cell at once, with its history fixed by its
address. This gives the same full array law for the two output
tables. Recursively read the entry for the pair history reached.
On either side this gives the desired process by the address
lemma applied to the *input* tables, since previous output
pairs are computed from earlier selected inputs. This argument
also permits constant parameters, varying from path to path.
It does not assert that either map producing a whole path is
Borel.

In particular the full law of a single process and of a
real-indexed array of such processes is unchanged upon
replacing any one-step sampler with another coded Borel sampler
having the same cylinder probabilities at each history. The same
table proof works with single histories.

## 3. A coupling of many finite blocks

Take a family indexed by \(j\in J\) with a given injection
\(J\hookrightarrow T\). At \(j\) compare
two processes as above for \(m_j\) steps from a common specified
starting history, with \(m_j<\omega\). Within the block use
\(p_*,q_*\) for the products of the two one-step densities,
and \(\alpha_*\) for the path law of the successive mixtures.
These products are the block densities on **all** sets by
finite repeated Fubini and the single-step calculation. Write
\[
     M=\min(p_*,q_*),\qquad
     D_*=\prod_{\text{steps}}\min(f_h,g_h)
\]
along a candidate common continuation. Use the total variation
convention \(\sup_E|P(E)-Q(E)|\), which in this block is
\(d_j=1-\int M\,d\alpha_*\) by the density formulas.

**Block lemma.** For any specified \(\delta_j>0\) there is a
coupling of the two **full arrays** of block outputs such that
the chance of disagreement at a given \(j\) is at most
\(2(d_j+\delta_j)\). Each coupled block is a function of its own
disjoint raw inputs. In particular we can group the coupled
blocks into independent tables.

**Proof.** All parameters in the following construction are
chosen separately by formulas in the block in question. Suppress
\(j\). Choose \(c=2^{-k}\), using the least \(k\ge1\) such that
\[
              \int\min(M,D_*/c)\,d\alpha_*
                         \ge \int M\,d\alpha_*-\delta .
\]
Such \(k\) exists since \(M>0\) implies \(D_*>0\) on a
finite block. Set \(t=\min(cM,D_*)\).

For a trial run the successive pair coupling of Section 2.
The law of a common continuation on the event of agreement
throughout has density \(D_*\) against \(\alpha_*\), by finite
iteration. On such agreement retain the pair with probability
\(t/D_*\), using zero when the denominator is zero. Call the
event of retention \(C\).

There is a useful conditional identity. In the implementation
starting each step from the first process, the first path \(u\)
is a function of its own raw inputs alone. Fix all those inputs.
At any \(u\) with \(p_*(u)>0\) the remaining randomness gives
\[
                    \Pr(C)=d_P(u):=t(u)/p_*(u)\le c .
\]
Indeed, until a disagreement each successive chance of matching
is \(\min(f_h,g_h)/f_h\) at the given next value, so multiply
and then thin. The residual after declining a match cannot
produce that same value, since it is then supported on the
opposite strict inequality. A null failure of a residual
sampler can be discarded even at these fixed inputs. If
\(p_*(u)=0\), \(D_*(u)=0\) as well and \(C\) is impossible
by the specified thinning. Use \(d_P(u)=0\) there.
With the reverse implementation and the second inputs fixed
the corresponding formula is \(d_Q(v)=t(v)/q_*(v)\), with
the same convention. The two implementations agree in law
even on all the trials and all the blocks together, by the
iterated pair calculation.

On \(C\) mark this trial on both sides. Otherwise mark it on
the first side with probability
\[
                     \frac{c-d_P(u)}{1-d_P(u)}
\]
and on the second with probability \((c-d_Q(v))/(1-d_Q(v))\).
Use separate fresh streams. These probabilities lie in
\([0,1]\) since both \(d\)'s are at most \(c\le1/2\).
Each side has probability \(c\) of a mark conditional on the
entire input to that side in its respective implementation.

Provide countably many trials in each block. Take the output
at the first mark on each side. To check the first marginal,
use the first implementation and fix the entire array of first
inputs of all the trials. The marks on the first side are
arbitrary binary tests of disjoint remaining raw blocks. Their
probabilities are the prescribed \(c_j\)'s for all trials.
Finite-answer substitution shows that the whole mark array has
a law independent of these fixed first inputs. The first mark
exists almost surely for each block by independence of finitely
many trials, and simultaneously by AuC on the threshold
representation. Fixing the mark array now selects a fixed copy
of the first raw inputs in each block, with the original joint
law by coordinate injection. By Fubini the selected outputs
have exactly the required first full array law. For the second
law use the reverse implementation. This use of binary
substitution avoids assuming a substitution theorem for
unrestricted integer reports on uncountably many blocks.

Finally, in one trial
\(\Pr(C)\ge c(1-d_j-\delta_j)\).
If the earliest trial marked on either side satisfies \(C\),
the outputs agree. Since finitely many trials are independent,
the probability that this happens is
\[
      \frac{\Pr(C)}{\Pr(\text{at least one side marked})}
            \ \ge\ \frac{\Pr(C)}{2c-\Pr(C)} .
\]
The complementary probability is at most
\(2(1-\Pr(C)/c)\le2(d_j+\delta_j)\). This proves the lemma.
\(\square\)

## 4. The finite-energy comparison

First we give a finite path estimate. With the two processes
started at the same given history, let
\(A=\mathbb E_P\sum_{n<m}H(s|n)\) over its next \(m\) steps,
suppressing the given history in the notation. Then
\[
                  d_{\rm TV}(P_m,Q_m)\le 2\sqrt A+9A ,
\]
where \(P_m,Q_m\) are the laws of that block.

Indeed, on the first process put \(u_n=\sqrt{g_h(s_n)/f_h(s_n)}-1\)
where \(h=s|n\) and the denominators are positive almost surely.
With \(\mathbb E_n\) denoting the next average at the history,
\[
       \mathbb E_n u_n=-H(h)/2,\qquad
       \mathbb E_n u_n^2\le H(h).
\]
The centered increments have orthogonal sums by Fubini. Hence
\(\mathbb E_P|\sum u_n|\le\sqrt A+A/2\), and
\(\Pr_P(\max|u_n|>1/2)\le4A\). The variation is
\(\mathbb E_P(1-\prod(1+u_n)^2)_+\) by the finite densities.
Off the indicated exception, use
\(\log(1+u)\ge u-2u^2\) and \(1-e^v\le-v\), bounding the
positive part by \(2|\sum u_n|+4\sum u_n^2\). This gives the
claimed estimate.

**Finite-energy lemma.** If \(A=\mathbb E_P\sum_n H(s|n)\)
is finite, then
\[
                    d_{\rm TV}(P,Q)\le4\sqrt A+18A
\]
on the full path space.

**Proof.** Partition the time axis into successive nonempty
finite blocks \(I_k\). For each block and every possible
history \(h\) at its beginning, apply the block lemma, with
an error \(\delta_k>0\) independent of \(h\). Use all tables
at once. In the first array read the cell for the actual
first-side history so far. In the second array do likewise
for its own actual history.

By the full marginal statement of the block lemma, each
side separately can be evaluated from a table of ordinary
block simulations on raw streams. Selecting cells recursively
in that representation gives exactly \(P\), respectively
\(Q\), by the address lemma on the raw block inputs. The
length of \(I_k\) is fixed within that table. All histories
at the start of a block have real codes.

A first discrepancy in block \(k\) requires disagreement in
the cell designated by the first-side history. The entire
table for that block is independent of the earlier tables.
The conditional finite path estimate in that cell and
Cauchy–Schwarz therefore bound the discrepancy probability
over all blocks by
\[
            \sum_k(4\sqrt{A_k}+18 A_k+2\delta_k),
      \qquad
       A_k=\mathbb E_P\sum_{n\in I_k}H(s|n).
\]
Suppose \(\epsilon>0\). Choose the first and successive
block endpoints as the first integers strictly increasing
with the energy tail after block \(k\) at most
\(\epsilon^2 4^{-k-1}\). Use positive \(\delta_k\) summing
to at most \(\epsilon\). Then
\(\sum_k\sqrt{A_k}\le\sqrt A+\epsilon\). Let \(\epsilon\)
decrease to zero to obtain the result. \(\square\)

In particular, replace the transitions of \(P\) from time
\(m\) onward by those of \(Q\), retaining the dependence of
the latter on the actual earlier history. Denote the resulting
law by \(P^{[m]}\). Under the finite-energy hypothesis
\[
               d_{\rm TV}(P,P^{[m]})\longrightarrow0.
\]
The relevant energy is just the tail under \(P\). For
identical kernels we use densities one, which also follows
directly from the construction.

## 5. Passage to the full likelihood

We spell out the convergence facts to keep the argument in
ZF. For each finite history use its prescribed continuation
sampler to average the next increment. All uses of conditional
averages below are justified by integrating the disjoint raw
streams in the indicated order. No simultaneous choices of
conditional distributions are required.

A sequence of martingale differences with summable second
moments has an almost surely convergent sum in this setting.
For a finite tail, the probability of any partial sum of
absolute value at least \(b\) is at most the sum of the second
moments in that tail divided by \(b^2\). Split by the first
crossing and average the final square from that level to prove
the inequality, using orthogonality of the remaining increments.
Pass to increasing endpoints and take the least starting
indices making the variance tails less than \(2^{-4j}\), with
\(b=2^{-j}\). Summability gives the Cauchy condition. A bounded
supermartingale \(0\le M_n\le K\) consequently converges
almost surely. Its nonnegative drifts
\(d_n=M_n-\mathbb E_n M_{n+1}\) have total expectation at
most \(K\), and expanding and telescoping gives
\[
     \sum_n\mathbb E(M_{n+1}-M_n)^2
       \le K^2+2K\sum_n\mathbb E d_n\le3K^2.
\]
The centered increments have no larger second moments and
the accumulated drift is finite almost surely.

Put \(D_K^m=\{\max_{j\le m}L_j\le K\}\) and
\(D_K=\bigcap_m D_K^m\), \(K=1,2,\ldots\). Under \(Q\),
every prefix has \(q_m>0\) almost surely. The first crossings
of \(K\) have total \(Q\)-mass at most \(1/K\) by the finite
densities, so \(Q(D^c)=0\).

The process \(L_m\) is a \(Q\)-supermartingale since the
outcomes with \(g_h=0\) can only lower the next average.
Hence \(L_m\mathbf1_{D_K^m}\), zero after the first crossing,
is a bounded supermartingale and converges \(Q\)-almost
surely to \(L\mathbf1_{D_K}\).

Suppose first that the energy under \(P\) is finite. For any
set \(E\) of complete paths, finite likelihood comparison on
the first \(m\) steps followed by the common \(Q\)-continuation
gives
\[
       P^{[m]}(E\cap D_K^m)=\int_E L_m\mathbf1_{D_K^m}\,dQ .
\]
Indeed fix the history through \(m\) and integrate the
indicator of \(E\) over the raw tail, using the same tail
sampler at each fixed history on both sides. Prefixes of
zero \(q_m\) and positive \(p_m\) have already been excluded.
The finite-energy lemma permits replacing \(P^{[m]}\)
by \(P\) with an error tending to zero. Take limits, using
bounded convergence on the right. This gives
\(P|D_K=\mathbf1_{D_K}LQ\) on all sets. Increase \(K\).

For general \(P\), the pathwise identification of \(D\) in
Section 1 follows as follows. Use the variables \(u_n\) of
Section 4 under \(P\). Include the \(n\)-th increment only
if \(\sum_{i\le n}H(s|i)\le k\), a condition known before
reading \(s_n\). The included centered differences have
summable second moments, bounded in total by \(k\), and
the included \(u_n^2\) have summable expectations. Also
the included drifts have absolutely summable values. Thus
on paths with finite Hellinger sum, \(\sum u_n\) converges
and \(\sum u_n^2<\infty\) almost surely, by using all
positive integers \(k\).

When every \(q_n>0\), the partial products of the \(1+u_n\)
therefore converge to a positive limit, by the logarithm
estimate near one. This gives bounded likelihoods. Conversely
\(Z_n=\sqrt{q_n/p_n}\) under \(P\) satisfies
\[
        \mathbb E_n Z_{n+1}=Z_n(1-H(s|n)/2).
\]
Every \(p_n>0\) almost surely. Telescoping expectations shows
that \(\sum_n Z_n H(s|n)<\infty\) almost surely.
On \(D_K\) the \(Z_n\) are at least \(K^{-1/2}\), proving
the converse.

Finally switch from \(P\) to \(Q\) just before the first step
for which the running Hellinger sum including that step would
exceed \(k\), and stay with \(Q\) thereafter. The resulting
process has energy at most \(k\) against \(Q\) on every path.
On the set \(A_k=\{\sum_n H(s|n)\le k\}\) all the original
likelihoods agree with the switched ones. Its restriction
to \(A_k\) also agrees with that of \(P\) on all sets, by
running both processes from the same streams up to any switch.
The finite-energy result thus gives \(P|_{D\cap A_k}=
\mathbf1_{D\cap A_k}LQ\), with the restriction on the left
taken on \(D\cap A_k\).

In increasing \(k\), this accounts for \(P\)-almost all of
\(D\). It also accounts for \(LQ\)-almost all of \(D\).
Indeed on \(D\) where \(L>0\), \(Q\)-almost surely all \(p_n\)
are positive (a zero would persist), and \(q_n/p_n\) remains
bounded by convergence to \(1/L\). The already proved pathwise
criterion with \(P,Q\) interchanged gives finite Hellinger sum
there. This proves the theorem.

## 6. Real commands for an inspection

Take a raw data board \(x\) on \(I\hookrightarrow T\) and
additional disjoint raw pilot streams \(V_n\). At finite
command history \(h\), issue a real command from a Borel
map \(F_{x,h}(V_{|h|})\) and read the proposed fresh data
batch. The map with its code, and the assignment of a batch
to each possible command, are prescribed by \(h\) and the
previously disclosed data. Thus one can replay any forced
command sequence on any data, including at zero-probability
histories. Allow an arbitrary fixed initial data batch. A
reference rule uses \(G_{x,h}\) specified in the same way,
with exactly the same assignments of batches.

Write \(s\) for the command sequence,
\(R_s(x,z)\) for refreshing the unread data from fresh \(z\),
and \(\eta,\zeta\) for the laws of \((x,s)\) in the two
experiments. Let \(R\) act on pairs by retaining \(s\).
The replacement question concerns the law of the full board
\((x,(V_n)_n)\), with **all** pilot bits retained.

**Corollary.** Assume the reference experiment has replacement.
Use \(D,L\) above for the command processes at each fixed \(x\).
Then
\[
        \eta|D=(\eta R)|D=L\zeta,\qquad\zeta(D^c)=0 .
\]
The full board discrepancy in total variation is exactly
\[
             \|\eta|D^c-(\eta R)|D^c\|_{\rm TV}
                       \le \eta(D^c).
\]
In particular replacement holds if the actual observation is
locally dominated by the reference and the realized Hellinger
sum is finite almost surely. It suffices for local domination
that \(p_{x,h}\ll q_{x,h}\) at every fixed \(x,h\).

**Proof.** For a single coded Borel \(F\) on streams one
can reconstruct a pilot from its output and a fresh stream by
a coded Borel formula \(J_F\) so that
\[
    (F(V),J_F(F(V),W))\ \sim\ (F(V),V).
\]
Here \(V,W\) are independent raw streams. For clarity, for each
input cylinder \([u]\) take the ratio
\(\Pr(V\in[u],F(V)\in B)/\Pr(F(V)\in B)\) on successive
positive output cylinders \(B\), with any fixed conditional
probabilities on null cylinders. Take bounded martingale limits
as in Section 5. Almost surely in the output the resulting
weights are nonnegative, have weight one at the root and each
weight is the sum of its two child weights. Use fair weights in
case of failure. Split a unit interval accordingly at successive
levels and use the uniform number from \(W\) to generate the
input branch, with half-open intervals and a default at one.
For each \([u]\) and output cylinder the probabilities now
agree by the ratio identities and bounded convergence. This
gives the displayed identity on cylinders, hence on all sets
by the stream theorem. All these formulas are specified by
the given map.

Fix \(x\). Apply the iterated pair comparison of Section 2
to the pairs consisting of a command and its pilot. The next
test uses the earlier commands only at this fixed \(x\). In
one construction sample a pilot and output its command and
itself. In the other, sample that same command and use
\(J_{F_{x,h}}\) with independent auxiliary randomness for the
second component. Hence the actual law including pilots is
reconstructed by sampling \((x,s)\) from \(\eta\) and using
the indicated row formulas on a fresh array. This argument
works for all joint tests even when the maps vary in a
non-Borel way with the command history.

Replay at \(R_s(x,z)\) keeps the entire record, all maps
along the path, the likelihoods and the reconstruction
formula unchanged. Thus the full replaced law has the same
reconstruction from \(\eta R\). A common randomization
cannot increase variation, and running the rule on either
full board recovers the corresponding pair. This proves
equality of the full discrepancy with
\(\|\eta-\eta R\|_{\rm TV}\). The reference hypothesis gives
\(\zeta R=\zeta\) by projection.

Integrate the theorem at fixed \(x\) to get
\(\eta|D=L\zeta\) and \(\zeta(D^c)=0\).
Since \(D,L\) are unchanged by replay,
\[
              (\eta R)|D=(L\zeta)R=L(\zeta R)=L\zeta .
\]
Truncation justifies the identity for unbounded densities.
Subtracting the common part proves the corollary. \(\square\)

**Example.** At each step a stream \(t\) names any proposed
subset \(B_{h,t}\) of the data board. Read its still fresh
part. The assignment of subsets is arbitrary and may have
continuum many distinct values at every step. The reference
draws independent raw streams. At each fixed command sequence
the unread set is fixed, so reference replacement follows
by Fubini.

The actual draw may use a Borel density \(1+b_{x,h}(t)\)
against \(\tau\), with \(\int b_{x,h}\,d\tau=0\) and
\(|b_{x,h}|\le\epsilon_{|h|}\le1/2\). Its dependence on
all earlier command values and all disclosed data may be
arbitrary. A fresh stream of interleaved trials and an
acceptance test with probability \((1+b_{x,h})/2\) implement
the kernel. The squared Hellinger distance is at most
\(\int b_{x,h}^2\,d\tau\). Thus \(\sum_n\epsilon_n^2<\infty\)
gives replacement, including preservation of every joint
test with the original pilot streams.

The common-history hypotheses here include binary commands
coded as two reals with Borel pilot implementations.
The separate binary note also treats non-Borel pilot tests
on arbitrary fresh raw blocks via Part III's finite-answer
reconstruction theorem. The present argument requires a Borel
implementation in the fresh stream at each fixed history.
It does not identify arbitrary real-valued tests by their
cylinder probabilities, nor does it prove unrestricted
deterministic replacement at the first limit.
