# Successive real observations. Independent mathematical review

This review concerns the follow-on research to Part III and is separate from the frozen papers. The assumptions are ZF, the full-domain Fubini probability of Part III and autonomous completeness. All total variation distances use the supremum over events. The real-command note is reviewed directly, without assuming that a theorem for a binary tree already applies to histories of real observations.

| Source | Lines | SHA-256 |
| --- | --- | --- |
| REAL-COMMANDS.md | 557 | 01e74c36cc7175ba04606ee7406f6a3a1f951204632935bcf00ff3bd7c109300 |
| Part III main.tex | 3335 | af148e1fc650f72bcda3b3af6a55cc7d56a2e73e5eafc76d1ceba95a533836c5 |
| FIRST-LIMIT.md, for comparison | 484 | 4edae0bc917384922c20a3697e9f257ead490af5c4755d34e62e86fc6039e519 |

## RC-R1. Densities, residuals and tables, lines 14–150

For each fixed history, the ratios on length-\(m\) cylinders of positive mixture mass form a martingale bounded by two. Null cylinders and all their extensions have zero mixture mass. The bounded convergence argument gives the density identities on each cylinder. The pointwise limits with the specified defaults are Borel. Their codes use countable tables obtained by a uniform formula. In particular there is no choice of one version per history. The mixture sampler accepted at \(f/2\) and the first sampler accepted at \(1/2\) give the same probabilities on the tagged output cylinders, including the cemetery outcome. Both use coded Borel maps of interleaved streams. Part III 2852–2873 and 2967–2977 therefore identify their measures on every subset. This proves the density assertion for \(f\). The identity \(g=2-f\) gives the second one.

The two residuals have the same mass since the densities have equal integrals. If this mass is positive, each trial for the required residual succeeds with half that mass. The first accepted sample has the intended law by the geometric sum, valid for any tested subset. The residuals are carried by disjoint strict-inequality regions. If the laws coincide, all the displayed cylinder ratios equal one, so no residual is needed. In either orientation the diagonal part has density \(\min(f,g)\). The two implementations of the remaining product agree for all joint tests by the two Fubini orders on the independent raw inputs.

For an array of processes, index the cells by path, time, and the pair of finite histories. Fixed starting parameters need only be attached to each path. These indices inject into \(T\) by the given injection, finite tagging and interleaving. The countably many streams used inside one step fit in one cell. At a fixed address the two pair samplers are coded Borel, including the first-success test, so the stream theorem gives equality for the complete output tables. Reading a path from the table is a specified function of that table. For either implementation its selected **inputs** have the prescribed raw law by Part III 1374–1414, with the finitely many earlier steps in the same path as predecessors. The two arguments have different roles. The stream theorem compares the filled tables, and the address lemma identifies each readout with its intended process. No Borel dependence on the history is needed.

## RC-R2. Acceptance on a finite block, lines 152–225

For any fixed finite length the product densities on all sets follow by integrating the last step first. The integral at the preceding history may be an arbitrary function of that history, admissible by the full-domain induction hypothesis. The diagonal probability on an event of common paths has density \(D_*\) by the same induction. Since \(M>0\) entails positivity of each factor of \(D_*\), the increasing truncations \(\min(M,2^kD_*)\) converge to \(M\). The least acceptable \(k\) thus exists separately in each cell. The argument includes length zero, with all products equal to one.

Use the forward orientation. Reserve the first sampler's input at each step solely for the first path, whether or not the histories have already separated. At different histories use independent inputs for the other path. Fix every one of these reserved inputs. This determines \(u\). When \(p_*(u)>0\), before the first discrepancy, at each step the probability of a match is exactly the local minimum divided by the first density at the prescribed value. If this probability is below one, the rejected case samples from the opposite strict-inequality region, which cannot return that value except on a null failure. There are just finitely many steps at these fixed inputs. Multiplication and thinning give \(t(u)/p_*(u)\). If \(D_*(u)=0\), the retention probability is zero by convention, including when \(p_*(u)=0\). This proves the stated identity at fixed sampler inputs without conditioning on a possibly null singleton in path space.

Write \(d=t/p_*\) with that zero convention. Then \(0\le d\le c\le1/2\) and the conditional marking probability is
\[
                    d+(1-d)\frac{c-d}{1-d}=c .
\]
The reverse orientation gives the same calculation with \(q_*\). The equality of full pair-path laws in RC-R1 extends to the retained and marked arrays by adjoining independent fresh threshold streams and applying the same functions on each side. The functions used after a block may depend arbitrarily on its outputs. The reserved raw inputs in the two orientations need never be identified with one another.

## RC-R3. Marginals for the entire array, lines 226–255

Fix the full array of reserved first inputs, including every trial in every block. At this fixed value, each first-side mark is a binary test of the disjoint remaining inputs of its own trial. Each has the prescribed probability \(c_j\), including on atypical fixed first inputs. Part III 137–147 and 977–989 give the same full threshold law for the mark array at every such value. Applying both Fubini orders to the reserved and remaining arrays proves independence for arbitrary joint tests.

Under the threshold law the absence of a first mark at a given block is null by the finite product formula and countable additivity. These exceptional events use disjoint supports over the blocks, so autonomous completeness excludes their union. At any fixed successful mark array the selected copies of the reserved inputs are found by a fixed coordinate injection. Their full law is the desired raw law. Applying the individual first path formulas establishes the first marginal for the entire table of outputs, even when the lengths are unbounded across cells. Repeat in the reverse orientation and use the equality with marks proved in RC-R2. This proves the second marginal for the same coupling. There is no appeal to a substitution theorem for unrestricted integer reports.

For a given block let \(a=\Pr(C)\) and \(b=\Pr(\text{at least one mark})\). Then \(c\le b\le2c-a\) and \(a\ge c(1-d_j-\delta_j)\). The first trial with a mark of either kind has event \(C\) with probability \(a/b\) by summing the finite first-occurrence probabilities. On that event the two selected paths coincide. Hence the disagreement probability is bounded by
\[
           1-\frac{a}{2c-a}=\frac{2(c-a)}{2c-a}
                       \le2(1-a/c)\le2(d_j+\delta_j).
\]
Using the forward implementation throughout realizes the coupling locally on the disjoint raw inputs of its cells. The reverse implementation is needed only to verify the law. This distinction justifies the table independence used in the next step.

## RC-R4. Energy estimate and adaptive tables, lines 257–335

The two conditional moment identities for \(u_n\) use \(f>0\) under the first law. The drift is \(-H/2\), and the second moment can omit only the part of the Hellinger integral at \(f=0\). The centered fluctuations are orthogonal by integration of the later fresh input first. Cauchy–Schwarz and the drift bound thus give \(\sqrt A+A/2\) for the expected absolute sum. The chance of an increment exceeding \(1/2\) in absolute value is at most \(4A\) over the block.

The variation is the expected positive deficit of the second density divided by the first, under the first law, including the case where the second density vanishes. On the good event the logarithm bound gives at most \(2|\sum u_n|+4\sum u_n^2\). Adding the error event yields \(2\sqrt A+9A\). No bound away from zero on nonzero densities is used.

Use the family of couplings indexed by block and possible history at its start. Its complete first marginal may be represented by ordinary block simulations on raw streams, and likewise for the second. Recursive history selection on each of those representations has the intended marginal by the address lemma. It is immaterial that the actual coupled block outputs need not themselves be raw. At a first discrepancy both sides visit the cell designated by the first history. Fixing all earlier tables leaves the current table independent. Its probability bound applies to this fixed, possibly exceptional, history. Integrating first-history energies gives \(A_k\) by the first marginal and the fresh continuation formula. Concavity of the square root bounds the integrated square root by \(\sqrt{A_k}\). These steps yield precisely the sum in the note by the union bound.

For the proposed endpoints, \(A_0\le A\) and \(A_k\le\epsilon^2 4^{-k}\) for \(k\ge1\). The sum of square roots is at most \(\sqrt A+\epsilon\). Letting the tolerance decrease proves the stated variation estimate. In the comparison with the hybrid process retaining the first \(m\) kernels, only the energy tail under \(P\) is charged. Finite expected energy makes this tail tend to zero.

## RC-R5. Limit and localization, lines 337–437

The finite-tail maximal inequality follows by averaging the final square after each first crossing, and hence by orthogonality of the subsequent centered increments. Taking least starting indices with summably small tail bounds gives almost sure convergence. For a bounded supermartingale the drift has summable expectation by telescoping. Expanding the increment squares then yields the stated \(3K^2\) bound. These calculations work for the prescribed fresh-input averages and for the cylinder averages used to define the one-step densities.

Under \(Q\) the finite denominators are positive almost surely. On this event the loss of numerator mass at outcomes with zero next denominator gives the supermartingale inequality. First crossings of the bound \(K\) are disjoint as events of the whole path, and their individual \(Q\)-masses are at most \(1/K\) times their respective \(P\)-masses by the finite densities. Thus \(Q(D)=1\). Zeroing the process permanently at an overshoot gives the bounded process required for convergence.

The hybrid comparison at lines 379–393 is on arbitrary complete-path events. At a fixed history, the two extensions under comparison use exactly the same raw tail simulation. Its probability for an arbitrary event is an admissible test of the finite history. The finite density identity therefore applies after restriction to the surviving prefixes. Total variation convergence from RC-R4 controls the left side uniformly, even for the changing restriction. Bounded convergence on the right and continuity of probability on decreasing sets on the left give the restricted identity. This is stronger than identifying finite-dimensional distributions.

For the pathwise test, the indicator that the running energy including the next step is at most \(k\) depends only on the preceding history. The included centered differences thus have total variance at most \(k\), while the included drifts are absolutely summable and the included uncentered squares have summable expectations. On finite-energy paths with no forbidden edge the logarithm series then converges and the reciprocal square-root likelihood has a finite positive limit. Conversely \(Z_n=\sqrt{q_n/p_n}\) loses conditional mean \(Z_nH/2\), also after it has become zero. Telescoping shows \(\sum Z_nH<\infty\) almost surely, and \(Z_n\ge1/\sqrt K\) on surviving paths under \(P\).

Switching before the first excess gives energy at most \(k\) on every path. Using the original streams until the switch makes the unswitched event identical in both runs, since the first excess is determined before reading that step. On this event all likelihoods also agree. Increasing \(k\) accounts for the required \(P\)-mass by the preceding test. For \(Q\)-almost every path in \(D\) with \(L>0\), no numerator has vanished and \(q_n/p_n\) tends to \(1/L\), so it is bounded. The swapped pathwise test accounts for the required \(LQ\)-mass. This closes the argument without a global integrability assumption on the Hellinger sum.

## RC-R6. The actual pilot bits, lines 439–557

At fixed \(F\), each input cylinder has the displayed bounded martingale of conditional weights at output cylinders. The ratio formula gives its integral on every older output cylinder. Countably many limits suffice to obtain simultaneously a consistent system of nonnegative weights of total mass one. Splitting the unit interval recursively gives the required distribution of each finite input prefix. This works also for atoms, since selecting an infinite branch needs no assertion that the interval lengths tend to zero. All Borel operations here are specified by the given map and countably many numerical weights. The stream theorem on the two interleaved outputs upgrades the joint cylinder calculation to all sets of the pair.

Fix the data \(x\) before indexing by finite command histories. No coding of the entire data board by one real is required. Apply the table comparison to the pairs of commands and pilots. The second implementation uses independently reconstructed pilots, and its subsequent maps depend only on the command history at fixed \(x\). This produces the stated reconstruction from the pair law and an independent array. Replay after refreshing preserves every map along the path. It therefore preserves the reconstruction formulas and the likelihoods. Common randomized reconstruction cannot increase the supremum of event discrepancies, by integrating tests with values in the unit interval. Running the command rule on either full output recovers the pair and gives the reverse inequality.

The reference hypothesis yields \(\zeta R=\zeta\) by projection. Weighting by the replay-invariant \(L\), first boundedly and then by truncation, proves equality of the regular parts. The two restrictions to the singular part have the same mass since its indicator is replay-invariant. This gives the stated bound. Pointwise one-step absolute continuity excludes a forbidden observation on the actual process by integrating the fresh stream at each fixed history and taking a countable union. In the example, rejection sampling succeeds with probability \(1/2\) per trial, and
\[
  \big(\sqrt{1+b}-1\big)^2
      =\frac{b^2}{(\sqrt{1+b}+1)^2}\le b^2.
\]
With the identity map as the reference sampler, fixing the reference pilot streams fixes the unread set. Replacing that fixed portion of the independent data preserves the full reference law.

## Additional consequence of the proof

For these two systems let \(P_m,Q_m\) denote the first \(m\) observation laws. The result implies
\[
   d_{\rm TV}(P,Q)=\lim_{m\to\infty}d_{\rm TV}(P_m,Q_m).
\]
Indeed the common mass on the full power set is \(\int\min(1,L)\,dQ\), since \(P|D=LQ\) and \(Q(D^c)=0\). The positive part of the difference is witnessed by \(D^c\cup\{s\in D:L(s)>1\}\), so the distance is one minus this common mass. The finite density calculation gives finite common mass \(\int\min(1,L_m)\,dQ\), where any \(P_m\)-mass at a zero denominator is singular and contributes zero to the common mass. The killed supermartingale limits and \(Q(D)=1\) give \(L_m\to L\) almost surely under \(Q\). Bounded convergence proves the claim. This deduction uses the full likelihood theorem and cannot replace its coupling proof.

I found no outstanding proof gap for the specified systems. The one-step coded Borel hypothesis is used at fixed histories. The argument allows the subsequent choice of codes to depend arbitrarily on earlier observed reals. It does not establish unrestricted replacement at the first limit or identify arbitrary real-valued maps from their cylinder probabilities.
