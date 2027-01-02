# Independent audit of uniformly tight conditional laws

## Sources checked

| Source | SHA-256 |
|---|---|
| TIGHTNESS.md | af67ecb2e778c3326b3537d81ac05bfca543aad8fd6a9427494c478390d68fca |
| RETURN.md | 421e612b12326061ddbae9c7c97837b1a5a5e2d1215e79893add16f91da70556 |
| RAW.md | eae1e4300e0aa82fb5bc2be9ca0f76612fdbb2d3464d791b10316ffd1c8dff6f |
| Paper III main.tex | af148e1fc650f72bcda3b3af6a55cc7d56a2e73e5eafc76d1ceba95a533836c5 |
| Paper III applications.tex | 55037f043d41942bb2c3cd37f308e9ffbb245e297386e02b209062f06499bd2c |

**Finding.** Theorem 3, Proposition 4 and Theorem 5 hold with the specified raw placements, section identities and autonomous completeness (AuC). The criteria in the two return notes remain conditional. The reduction to stream packets does not reduce the number of rows or give regularity of the stream tests.

**T1. Choice and copies, §§1–2.** The copy requirement in III (8) is essential. At a fixed supported target vector each first-hit search succeeds almost surely, jointly by AuC. With the trial labels fixed, the selected auxiliary blocks are obtained by one fixed injection. This identifies the first-hit kernel at every such target. The same argument works on the enlarged array of copies. Thus one can use a specified first-hit formula at every parameter value without choosing decoders from an indexed family of existence proofs.

**T2. Conditional reconstruction, §3.** The countably many essential upper bounds can be enforced simultaneously after a null correction in each row. Fixing $X$ first permits III 7.1 and 8.2 for finite positive supports, or 14.3 for the alternative on streams. At fixed $U$ the strict inequality $e_{jm}<1-\beta(U_j)$ gives one finite bound for all $x$ in that row. The two section integrations therefore identify the law including $X$ and the new labels before the independent reserved decoder for $Y$ is applied.

The cumulative probabilities $Q_m(b)=\Pr(F_m(X)>b)$ are nonincreasing, so their strict rational cuts have explicit interval codes. The Borel argument is sufficient. In fact the final sampler is almost surely finitely decided. Exclude the all-ones streams, the countable list of boundary points of those cuts for $\beta(U)$, and all equalities $\beta(V)=Q_m(\beta(U))$, null by integration. A rational strictly between the two sides then certifies either inequality on a neighborhood by continuity of the binary value and avoidance of cut boundaries. Two adjacent comparisons decide the sampled integer, one at zero. Interleaving preserves finite decision.

**T3. Examples and cutoffs, §§3–4.** Every fixed second input has positive failure probability against a proposed second-input bound, by taking the next integer and the matching word. The hidden fair bit on every cylinder gives conditional error at least one half on the event of matching first bits, of probability one half. For the cutoff catalog, on each assigned copy some $n>0$ has infinitely many overflow probabilities at least $1/n$. Otherwise the lexicographically sorted finite levels would enumerate a copy of $T$. Arbitrarily long finite samples give zero probability of no overflow. AuC applies once to the disjoint copies indexed by $(t,z)$.

**T4. Stream reduction, §5.** Distinct fixed addresses select independent entries. The diagonal of two stream addresses has probability zero, so the table frequency has variance zero for every integer. Intersect within a row first, then apply AuC across the row tables. For reconstruction at good tables, T1 returns both the requested labels and recovered addresses in the original joint law. Evaluation at these addresses and integration recover the original raw packets. Copies can have different realized tables, since the first-hit formula itself is identical.

**T5. Adaptive histories, §6.** The supplied predecessor injections code the earlier pairs of streams and reports at real addresses. Replacing bad cells by public samplers leaves the realized recursion unchanged on the common conull event. First-hit packages of the same countable shape allow III 9.2 both on the original inputs and on the reconstructed packages. For arbitrary blocks, fix lower data at each rank. The variance argument for the second table applies separately at each fixed $x$. Integrating over the first table and address yields the required identities at almost every address on good table pairs. For the joint fresh law both first and second addresses must differ between trials, which holds almost surely. The within-rank failures now have disjoint supports. AuC, integration, and III 1.3 in that order give a common conull event. Intersecting with (6) and taking sections gives the stream hypothesis at almost every fixed table, without requiring a common good table for every earlier history.

## Two further consequences of the checks

For Theorem 3 the same proof works if (T) holds separately on each positive-mass level of a specified integer observation $D_j(X_j)$ whose family has (8). Discard the countably many levelwise exceptions and use zero on unsupported levels. At fixed $U$ the bound in T2 is now a function of $D_j$, obtained by the same least-cutoff rule on each level. The observation following III 14.1 and then III 14.1 itself give (8) for the test of $X$ at this fixed $U$. T1 makes the decoders uniform again. The monotonicity calculation is unchanged.

For Theorem 5 the simultaneous almost sure qualification on realized histories suffices even with arbitrary blocks. At each rank count only failures of transfer at histories where the original local hypotheses hold. This modified failure event still has a null section at every fixed lower input. After the union over ranks, intersect with the assumed common conull event on selected original inputs for the local hypotheses and (6).
