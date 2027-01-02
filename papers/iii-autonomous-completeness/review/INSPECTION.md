# Review of replacement with noisy commands

This is an independent mathematical review of the follow-on research to Part III. It is outside the Paper IV manuscript review. The base assumptions are ZF and a fair Fubini probability on the full power set of the board indexed by the reals, with autonomous completeness. No strong coin-flipping axiom, ordinary choice, or additional regularity assumption enters the arguments below.

| Source | Lines | SHA-256 |
| --- | --- | --- |
| Part III main.tex | 3335 | af148e1fc650f72bcda3b3af6a55cc7d56a2e73e5eafc76d1ceba95a533836c5 |
| FIRST-LIMIT.md, first checked draft | 479 | bb5d8fdee1b4d3d19387e6c52fd834ed107cb22363a627dee82ff8f0c661fb47 |

Line references below are to the first draft.

## FL-R1. Retaining the complete pilot board, lines 38–148

At fixed data \(x\), the addresses of the visited pilot cells at level \(n\) are determined by the contents selected at the strictly earlier levels. The predecessors have the given finite enumeration. Padding a table by all real addresses fits in the board by interleaving, using the specified injection of the total system of sites. Part III lines 1374–1414 therefore give the full law of the selected inputs. The same argument applies to the table of threshold streams.

The tests in all cells are now a fixed family on disjoint blocks. Lines 993–1016 and 1227–1296 of Part III apply, including the copying rule for a deterministic answer. The formula in a given cell uses only its individual test, block and fixed auxiliary addresses. This locality is important. Merely having an unspecified choice of reconstructions for each data board would be insufficient. A fresh, independent auxiliary array permits the choice of its cells by the command path. At a fixed command table this is an ordinary injection. Thus the conditional simulation with \(G(x,a,w)\) indeed gives the full joint law, by the two Fubini orders.

Replay preserves all tests on the path even if the off-path tests change completely. With fixed defaults for impossible answers, the same decoder therefore produces both laws from their respective pairs and a common randomization. Integrating a test in \([0,1]\) against each pair law cannot increase the supremum of event discrepancies, by approximation with averages of threshold indicators. Conversely running the rule on either output recovers the command path and one retains the data. This proves equality of total variations.

FL-F1. For optional packets, Part III 1926–1957 uses real labels for the fibers. An arbitrary family of disjoint subsets of the reals is not supplied with such labels in the hypotheses. Here the required labels exist after fixing \(x\). Each possible packet is selected at a finite word \(s\), so label it by the least word code selecting it. Give all permanently unused sites one additional label. Empty packets need no site label. This uses the condition that earlier pilot contents affect the choice only through earlier commands. The packet-only inspection now meets the corollary's hypotheses. At every fixed \(x\), refreshing just the unopened packets preserves the entire pilot law. It also preserves the record. Composing with data-only refresh produces the true replacement, so even the exact total variation equality carries over. This observation supplies the missing explicit labeling in the first draft.

## FL-R2. Comparing the whole laws, lines 150–244

Fix \(x\). The first crossing cylinders for \(L_n>K\) are disjoint and have total \(Q\)-mass at most \(1/K\), including a cylinder where the denominator is zero. The numerator can lose mass on edges of zero reference weight. This explains the supermartingale inequality. Killing on the entire crossing history makes the process bounded and retains that inequality, since the values are nonnegative.

For \(d_n=M_n-E_nM_{n+1}\), summing the expectations of \(d_n\) telescopes. Expanding the square of the increment gives the difference of second moments plus \(2E(M_nd_n)\). The stated bound \(3K^2\) follows. Centering the increments can only reduce the second moments. On each first crossing of a finite tail sum the expected final square dominates the current square by orthogonality of subsequent increments. This proves the maximal estimate. The summable deterministic tail bounds prove convergence using only countable additivity.

At a finite level each surviving positive \(P\)-cylinder has positive \(Q\)-mass. This gives exactly the integral of the killed likelihood on each older cylinder. Bounded convergence gives the identity on cylinders restricted to \(D_K\).

The next step is essential. The path is sampled by thresholds from the countable sequence of fresh streams. At fixed \(x\), the countable table of transition weights at the finite words is specified. Each path digit, likelihood comparison, countable supremum and limiting test is measurable in the cylinder sigma algebra. The acceptance bit on the \(Q\) side has probability \(\mathbf1_{D_K} L/K\), bounded by one. Both cemetery outputs therefore have digits approximable by finite tables by Part III 2852–2873. Their cylinders agree, since on acceptance the \(P\) side is thinned by the same factor \(1/K\), and the rejection mass is the complementary probability. The one-row stream theorem, Part III 2967–2977, applies and gives equality on all subsets of the coded outputs. Pull back tests of accepted paths and multiply by \(K\). Increase \(K\) by monotone convergence. This step avoids extending cylinder uniqueness beyond its valid domain. No regular conditional probability on the full power set is assumed.

## FL-R3. Hellinger criterion and transfer, lines 246–318

The factor \(1/2\) is correct for the manuscript's normalization \(H=\sum(\sqrt p-\sqrt r)^2\). Averaging \(\sqrt{r/p}-1\) over the positive \(p\)-edges gives \(-H/2\), and the second moment omits at most the terms for \(p=0\). Stopping just before the cumulative \(H\) would exceed a fixed integer is predictable. The included centered increments therefore have a summable variance bound, and the sum of the uncentered squares is finite almost surely. On paths with finite total \(H\), some such bound includes all increments. With all used reference edges positive, the logarithm estimate gives a finite positive limit for the product of the square roots, so the prefix likelihoods are bounded. The separate prefix-positivity test is needed, since a single forbidden edge can have finite Hellinger cost.

In the reverse direction the predictable drift of \(Z_n=\sqrt{Q[a|n]/P[a|n]}\) is \(Z_nH_n/2\). Its total expected sum is at most one. The lower bound \(Z_n\ge K^{-1/2}\) on \(D_K\) under \(P\) gives the required finite sum there. The proof handles zero masses on either side.

Integrating in the data is legitimate because the two conditional samplers are specified functions of the data and fresh raw streams. Replay keeps \(D,N,L\) fixed pointwise. Thus replacement transports the portion \(L\zeta\) to itself by truncation whenever \(\zeta R=\zeta\). The discrepancy of the two pair laws is supported on \(N\), whose mass agrees under both. For the fair reference \(H\le4(p(1)-1/2)^2\), and with a floor \(c>0\) on both reference probabilities the analogous bound is \(2(p(1)-r(1))^2/c\). The square sum need hold only on almost every actual path. With fixed public batches and a data-independent reference one may fix the path by Fubini. For a fair reference making finitely many requests almost surely one first uses the finite-round lemma of Part III 1635–1653 on each fixed finite truncation, then couples the two fillings outside the shrinking event of a later request.

The example at 320–346 has summable squared biases and divergent absolute deviations. The probability bound \((5/8)^m\) uses only fresh pilots and finite iteration. In the variant using the coloring bit, fixing a pilot value in the middle interval leaves conditional error \(1/2\) for every finite-cylinder predictor of the first direction. Multiplication by the interval length \(1/4\) gives the asserted lower bound \(1/8\).

## FL-R4. Divergent perturbations, lines 348–396

Each prescribed budget with divergent square sum admits the successive finite blocks by least endpoints. In a block of squared mass \(A\), the signed weighted sum has mean and variance \(0,A\) under fair commands, and mean \(2A\) and variance at most \(A\) under the stated independent perturbation. The threshold at \(A\) makes both errors at most \(1/A\). Summability implies that the fair clock advances only finitely often almost surely while the perturbed clock advances cofinitely often almost surely. No choice of an unbounded hitting time with positive probability is required. Advancing the original inspection one round per success preserves even empty rounds. On the perturbed full-measure event, every original round occurs at a finite time. The resulting data filling is exactly the original one. Projection proves the converse. The direct implication uses that infinitely many successive finite groups of inspection rounds still fit into length \(\omega\).

## FL-R5. Fixed public batches, lines 402–466

A countable menu suffices to run the pilot experiment by reading the whole bank and then one of finitely many data requests at each level. For the reverse implication the command blocks transmit successive bits of the unary menu codes. Given the full data and earlier pilots, the intended bit is fixed before its block starts. The sign-adjusted sum has mean \(2A\) and variance at most \(A\), so the probability of a wrong decoded bit is at most \(1/(4A)\), including either convention for a tie. The sum of these bounds is below the arbitrary tolerance.

At a first decoding error the preceding public word agrees with the intended word. All data required to detect the discrepancy have therefore already been disclosed. The default subsequently chosen for the encoder has no effect on the definition of the public requests, which use only the decoded word. Thus all histories are legal, including paths where a code never finishes. On the event of no error each intended index uses finitely many bits and each original round is reached in finite time. The common fresh data couple both fillings, so taking the tolerance to zero proves the claim for every event.

The two converse theorems have different scopes. Even for a countable data board a single round may have uncountably many possible batches. No passage from arbitrary inspections to countable menus is supplied by the coding argument.

## Revision and conclusion

I compared the revised FIRST-LIMIT.md, 484 lines, SHA-256 4edae0bc917384922c20a3697e9f257ead490af5c4755d34e62e86fc6039e519. Substituting the original text at lines 142–148 for the revised lines 142–153 recovers exactly the first digest above. The revision labels selectable packets by the first history selecting them and makes explicit the equality of the two output laws. This resolves FL-F1 and justifies retention of the exact discrepancy identity.

I found no outstanding proof gap in these results. For every divergent square budget the unrestricted inheritance assertion tested against the almost surely finite reference is equivalent to unrestricted replacement through the first limit. This is a reduction. Neither it nor the countable-menu equivalence establishes unrestricted replacement or gives a counterexample. The reviewed work belongs with the research notes.
