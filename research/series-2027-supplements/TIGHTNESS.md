# Integer observations with uniformly tight conditional laws

Post-release research note on Paper III, *Autonomous completeness and substitution for Fubini measures*, v1.0.0. The statements below extend the scope of III, §14, and reduce both questions of [the return note](RETURN.md) and [the raw reconstruction note](RAW.md) to countable packets. The assumptions for the positive result matter. This note does not establish unrestricted integer substitution.

## 1. Setting and claim

Work in ZF. As in III, write \(T=2^\omega\), and assume a Fubini measure on the full power set of \(2^T\) satisfying autonomous completeness. Use the conventions of III, §§1 and 14, concerning marginals, raw copies and the representation (8). A full law comparison is on arbitrary sets, not only cylinder events. The index set \(J\) comes with an injection into \(T\). All integer values below belong to \(\omega\). A stream means an element of \(T\) with the raw countable marginal. The uniform number \(\beta(U)\in[0,1)\) of a stream \(U\) uses the all-ones default of III. A distribution \(p\) on \(\omega\) is sampled by the least \(m\) with \(\sum_{i\le m}p_i>\beta(U)\), written \(\sigma(p,U)\).

In row \(j\) take independent raw inputs \(X_j,Y_j\), on two specified disjoint blocks of arbitrary sizes. The blocks throughout the family are disjoint. Fix an arbitrary test \(K_j=K_j(X_j,Y_j)\). For every parameter \(x\) put
\[
       p_{ji}(x)=\Pr_{Y_j}\{K_j(x,Y_j)=i\},\qquad
       F_{jm}(x)=\sum_{i=0}^m p_{ji}(x).
\]

**Theorem 3.** Suppose in each row the following conditions hold.

* For almost every \(x\), \(p_j(x)\) is supported on a finite set. The support and its size can depend on \(x\).
* The conditional laws are uniformly tight outside a null set. Explicitly,
  \[
       \lim_{m\to\infty}\operatorname*{ess\,sup}_{x}
                        (1-F_{jm}(x))=0.                 \tag{T}
  \]

Then the family \(K\) has representation (8) of III, including the assertion about copies. In particular its full array law is that of the separate canonical interval samplers of its individual distributions. There is no uniformity requirement over \(j\).

More explicitly, there are disjoint auxiliary inputs \(r_j\) and maps \(G_j\), each using just its own label and auxiliary input, such that for fresh streams \(W_j\) on other positions, and \(\ell_j=\sigma(\operatorname{law}(K_j),W_j)\), we have
\[
  \big(K,(X_j,Y_j)_j\big)
           \sim \big(\ell,(G_j(\ell_j,r_j))_j\big)
\]
on all events, with the very same maps on all countably many copies.

The first condition can also be replaced by the following explicit alternative. The \(Y_j\) are streams and for almost every \(x\) the test on \(Y_j\) is approximable in probability by finite-word tests as in III, Theorem 14.3. The two alternatives may be used on different specified groups of rows.

## 2. A convention for decoders

We use a consequence of III, §§13–14, to avoid choosing decoders simultaneously over arbitrary parameters. Whenever a family has (8), its joint law with the inputs can be sampled as follows. First use the canonical label streams. Independently of them, supply a sequence of fresh copies of the input of each row. In that row use the first copy having the requested label, with copy zero as the fallback on failure.

Indeed, generate all the copies by (8) for the original family, using the same decoding maps on the copies. At every fixed vector of requested labels of positive individual probabilities the searches succeed almost surely, by autonomy on the disjoint rows and geometric decay of failure in each row. Once the labels of the copies are fixed, choosing the auxiliary input from each first matching copy is a fixed coordinate injection. It has the original joint raw law. Integrating proves equality of the first-hit law at this fixed vector with that of the decoders in (8). The same argument applies on the enlarged set of rows used for countably many copies. Unsupported requests have zero probability simultaneously under the sampled law by autonomy.

Consequently a uniformly specified first-hit formula is available even when the existence of some decoders was proved at each parameter separately. Its input shape is always countably many copies of the raw row. A finite-support test on arbitrary blocks has (8) by III, Theorems 7.1 and 8.2, using the increasing enumeration of its finite positive support. A stream test approximable in probability has (8) by III, Theorem 14.3, taking the raw digits as the sequence of public reports.

## 3. Proof of Theorem 3

Discard exceptional parameter values first. For example, let \(e_{jm}\) be the essential supremum in (T). Outside a null set in \(X_j\) we have \(1-F_{jm}(x)\le e_{jm}\) for every \(m\), by countably many rational upper bounds and a countable intersection. Where this fails, or the first condition fails, replace the test identically by zero. The discarded events have a simultaneous null union by autonomy, also on copies. Thus all conditional laws now satisfy the same tail bound at every parameter. Unsupported values of integer observations can always be changed to the first supported value before finite reconstruction. At fixed parameter arrays the changed events are autonomous and null. Under the stream alternative the exceptional parameter set is defined by the existence of the stated approximation, requiring no selection of approximating sequences.

**First fix \(X\).** For each fixed vector \(x\) the observation on the \(Y\) inputs is covered by §2. Use disjoint fresh streams \(U_j\) to sample
\[
        H_j(x_j,U_j)=\min\{m:F_{jm}(x_j)>\beta(U_j)\}.
\]
Decode the \(Y_j\) by the first-hit formula with \(x_j\) and the corresponding label fixed, using fresh data \(D^Y_j\). This gives the full joint law of the labels and \(Y\) for the fixed \(x\). If two different types of rows occur, apply §2 on each group independently and combine by the two section identities on the disjoint groups. Now unfix \(X\), obtaining the desired joint law with \(X\) included. The data \(D^Y\) may be kept in reserve, since they are independent of \(X,U\).

**Next fix \(U\).** For fixed streams \(u\), write \(b_j=\beta(u_j)\), which is strictly less than one even under the endpoint convention. Take the least \(m\) with \(e_{jm}<1-b_j\). Then \(H_j(x,u_j)\le m\) for **all** \(x\). Thus the observation \(H_j\) of \(X_j\), with \(u_j\) fixed, is again an arbitrary finite test. Write its probabilities as \(q_{ji}(b_j)\). Use separate streams \(V_j\) to sample the new labels
\[
          L_j=\sigma\big(q_j(\beta(U_j)),V_j\big)
\]
and independent fresh data \(D^X_j\) to decode \(X_j\) by first hits at these labels, with \(u_j\) fixed. Integrate over \(U\). The joint law of \((U,L,X_{\rm decoded})\) is precisely that of \((U,H(X,U),X)\). Applying the reserved \(Y\) decoders with these decoded \(X\) and the same labels therefore recovers the original joint law of \(K,X,Y\).

**Recover the streams.** Each cumulative distribution of the new labels is
\[
       \sum_{i\le m}q_{ji}(b)=\Pr_{X_j}\{F_{jm}(X_j)>b\}
                               \qquad(0\le b<1).
\]
This is nonincreasing in \(b\) irrespective of the original dependence on \(x\). Each strict rational level set is an initial interval with endpoint inclusion fixed by the inequality. The endpoints and inclusion bits specify all these countably many intervals directly. In particular
\[
       \{L_j\le m\}=
       \left\{\beta(V_j)<\Pr_{X_j}
                     [F_{jm}(X_j)>\beta(U_j)]\right\}
\]
is coded Borel on the two streams, by inserting a rational strictly between the two sides. The probability on the right treats \(U_j\) as a parameter. Interleave \(U_j,V_j\) into one stream. III, Theorem 14.3, now recovers their joint inputs with \(L\) from the canonical label samplers and further independent data. Compose with the \(X\) and \(Y\) decoders in that order. Every formula is local to its row. The argument works on countably many copies with identical formulas, by the first-hit convention in §2. This proves (8). \(\square\)

### A distinction from two independent bounds

Take a first input specifying a positive integer \(n\) and a word \(w\) of length \(n\), where every pair has positive probability. For instance take \(n\) one plus the number of zeros before a first one, with a default at the zero stream, and read \(w\) from another stream. Take a fresh second stream \(Y\). Put
\[
          K((n,w),Y)= n\,\mathbf 1_{\{Y\upharpoonright n=w\}} .
\]
The conditional range is \(\{0,n\}\), and the tail at cutoff \(m\) is at most \(2^{-m-1}\) uniformly in the first input.

There cannot be any almost sure upper bound \(B(Y)\) by a finite integer of the second input. For each fixed \(y\) choose \(n=B(y)+1\) and \(w=y\upharpoonright n\). This pair has positive probability. The section of the failure event at each \(y\) has positive probability, hence the whole event has positive probability by integration. In particular the test is not dominated by the minimum of separate bounds for this split, even though those bounds are allowed to be arbitrary functions. Conversely domination by a minimum of separate bounds implies both hypotheses of Theorem 3 by fixing the first input and using the tail of the second bound.

The first integer \(n\) can also be any arbitrary function on a raw block having all positive integer values with positive mass, followed by an independent word. One can even arrange failure of approximation from the raw digits when both inputs are streams. Read a bit \(b\) from one substream with probability \(1/2\) on every prefix cylinder, as constructed at the end of III, §15. Set \(n=1\) when \(b=1\), and otherwise let \(n\) have full support on \(2,3,\ldots\) using a separate substream. Read the word from a third substream. On the event that its first bit equals the first bit of \(Y\), the test \(K=1\) is exactly \(b=1\). Every finite word prediction therefore has error at least \(1/4\), by independence and the cylinder identities. These examples distinguish specific hypotheses, not the entire class of integers obtainable by every other change of variables in III.

## 4. Limitations of truncation

Taking \(K(x,y)=K_0(x)\) with \(K_0\) arbitrary shows why finiteness of the conditional supports alone would give the whole open problem. Conversely \(K(x,y)=K_0(y)\) satisfies (T) for any such \(K_0\). Each half of the argument has a separate role. Neither hypothesis alone can currently be dropped by this proof.

Even allowing a whole real-indexed family of deterministic cutoff vectors and choosing the vector after seeing the data cannot give a general cutoff proof. Let \(J=T\), let the reports have unbounded distributions at **every** row, and prescribe \(b_{t,j}\in\omega\) for all \(t,j\in T\). Almost surely, simultaneously for every \(t\), the set
\[
                      \{j:K_j>b_{t,j}\}
\]
maps onto \(T\). Indeed partition \(J\) into one copy of \(T\) for each \((t,z)\in T^2\) by interleaving. On this copy all the individual overflow probabilities for \(t\) are positive. For some \(n\ge1\) infinitely many are at least \(1/n\), since otherwise the copy would be a countable union of finite sets, each sortable in the lexicographic order on \(T\). For every \(m\), take any \(m\) of those indices. The chance that the copy has no overflow is at most \((1-1/n)^m\). Thus this chance is zero, without choosing an infinite sequence of indices. The failures for different pairs \((t,z)\) use disjoint supports. By autonomy they are all absent simultaneously. Projection to \(z\) on the copies for \(t\) gives the desired surjection. The same conclusion holds with a catalog sampled independently of the reports, by the two section identities.

This obstruction applies already to geometric labels computed by the first one of a stream, for which the desired substitution does hold. It limits the use of simultaneous cutoffs and gives no negative answer to substitution itself.

## 5. Only countable packets are needed for an obstruction

**Proposition 4.** In each of the two geometric return criteria in [Theorem 1](RETURN.md) and [Theorem 2](RAW.md), it suffices to test the stated conclusion on packets consisting of one countable stream. The geometric-label test itself may be an arbitrary full-domain integer observation of that stream, with the required individual distribution. The assertion remains true with the special maximum restriction in those theorems, using substreams for all auxiliary randomness.

**Proof.** Within the proofs of those theorems, an integer observer on a stream and its extra independent streams still fit into one stream by interleaving. All comparison packets on different trials still have identical shape in each row. Therefore the restricted criteria give, respectively, substitution and reconstruction for arbitrary integers of single streams.

Now let \(K_j\) be arbitrary integer tests of disjoint raw blocks on \(B_j\subseteq T\). Use \(J\hookrightarrow T\) as before, after ignoring deterministic rows for the plain substitution assertion. Supply a table \(Z_j(u)\) of independent copies of each raw block at addresses \(u\in T\) and fresh stream addresses \(U_j\) on independent positions. This fits since \(T\times T\) embeds in \(T\). For every fixed list of addresses the selected blocks have the original full law by a fixed coordinate injection.

For a given row and integer \(i\) write
\[
        P_{ji}(Z)=\int_T \mathbf 1_{\{K_j(Z_j(u))=i\}}\,d\tau(u),
              \qquad p_{ji}=\Pr(K_j=i),
\]
where \(\tau\) is the stream marginal. By the two section identities the mean of \(P_{ji}\) is \(p_{ji}\), and its second moment is \(p_{ji}^2\), since two independent addresses agree with probability zero and the corresponding entries at any two distinct addresses are independent. Intersect over the integers and then use autonomy on the disjoint row tables. Thus almost surely all the single-stream tests \(u\mapsto K_j(Z_j(u))\) have their prescribed distributions.

At any fixed good array of tables, substitution for single-stream tests gives the canonical label law. Integrating in the tables proves the desired unrestricted substitution.

If the stronger criterion is assumed, apply the first-hit formula in §2 for the single-stream tests, at the same fixed tables. Given an independent canonical label \(\ell_j\), take fresh independent stream addresses until one, say \(u\), satisfies \(K_j(Z_j(u))=\ell_j\). The joint law at fixed tables of the sampled labels and these selected addresses is that of the actual reports and the original addresses. Evaluate each table at the recovered address and integrate over the tables. This proves (8) for the original raw blocks. The table itself and the sequence of fresh address attempts are the auxiliary input of its row. The construction is uniform in the table by first hits and applies unchanged on all copies. This avoids choosing a family of conditional decoders for all possible real-indexed tables. The converse to each assertion follows by restriction to stream packets. \(\square\)

Thus the uncountable size of an individual packet is unnecessary for a possible obstruction. The number of rows has not been reduced to a countable set. Nor can the stream tests be assumed to be measurable on the cylinder \(\sigma\)-algebra, which would put the problem within the previous results of III.

## 6. Adaptive consequence

**Theorem 5.** Use the well-founded order and specified countable predecessor injections of III, Theorem 9.1, and allow answers in \(\omega\). Keep the simultaneous transition hypothesis (6). Split the fixed fresh block in row \(j\) into \(X_j,Y_j\) as above. Suppose for each fixed earlier raw input \(w\), the test
\[
                    (x,y)\longmapsto A_j(w,x,y)
\]
has almost surely finite support in \(y\) for each \(x\) outside a null set, and satisfies (T) in \(x\). The cutoff for any given tolerance may depend on \(j,w\). Then the full law of the answer array is that of the public interval recursion in III, Theorem 9.1. There is no restriction on the support size of the public transition probabilities.

**Proof.** First suppose the two inputs in each row are streams. In this case it is enough that simultaneously almost surely at the realized earlier histories the two conditional hypotheses hold and the fresh distribution is the public probability vector for that history. Give the pair consisting of the predecessor streams and predecessor answers a real address, using the specified injections of the predecessor sets into \(\omega\).

At each address put the original test if both of the conditional hypotheses hold and the fresh law agrees with the public one. Otherwise use the public interval sampler on the first stream. At unused addresses use a constant. No correction is encountered on the original histories on the common conull set, by well-founded induction. Give all addresses disjoint pairs of streams. The tests on all valid addresses admit the representation of Theorem 3. For the replaced cells the ordinary interval tests are finitely decided almost surely and have representation (8) by III, Theorem 13.1. Use §2 on both groups, which occupy disjoint positions. All the packages consisting of a label stream and fresh decoder data can be padded to the same countable shape. In particular the potentially varying number of answers at the addresses imposes no bound on that shape.

On the original table, recursively select the addresses using earlier selected inputs and their answers. These choices depend just on earlier selected contents. By III, Lemma 9.2, the selected inputs have their original raw law. Replacing the whole table and its answers by the reconstructed table preserves this joint law. Now apply the same lemma to the raw *packages*, since the previous reconstructed inputs and answers are functions of the earlier selected packages. The selected label streams are consequently raw. The answer on each selected package is the prescribed public interval sampler. This proves the stream case.

For arbitrary blocks use tables \(C_j(u),D_j(v)\) of copies of \(X_j,Y_j\) with distinct independent raw stream addresses \(U_j,V_j\), as in §5. Here distinct refers to separate coordinate sets, with no restriction on the sampled values. At fixed addresses the selected inputs have the original joint law.

Fix a row and freeze the earlier tables and addresses, so its earlier data \(w\) are fixed. For every fixed \(x\), the variance argument of §5 on \(D_j\) gives
\[
 \tau\{v:A_j(w,x,D_j(v))=i\}=
              \Pr_{Y_j}\{A_j(w,x,Y_j)=i\}
                          \quad (i\in\omega)
\]
almost surely in the table. Integrate this assertion over \(x=C_j(u)\) at a fresh \(u\), using the two orders of integration. Thus almost surely in \(C_j,D_j\), these identities hold at \(\tau\)-almost every \(u\). The exceptional \(x\) for the conditional support and tail hypotheses are also avoided for almost every \(u\), by the same integration. Hence the two hypotheses pass to the pair of address streams with the original tail bounds.

The fresh joint distribution also passes to the stream tests almost surely over the two tables. Apply the variance calculation to \(A_j(w,C_j(u),D_j(v))\) using two independent pairs of addresses. Two pairs have distinct first coordinates and distinct second coordinates almost surely. At fixed such pairs the tested inputs are independent, giving the squared mean as required.

Group the rows by rank. At fixed lower tables and streams the failures just considered concern disjoint current table pairs, so their union is null by autonomous completeness. Integrate and take a well-ordered union over the ranks by III, Lemma 1.3. Combine this with (6) for the original inputs evaluated at the selected addresses, whose law is the original law. By the two section identities, for almost every fixed full table the stream version applies along the realized histories simultaneously almost surely. Its answer law is the same public recursion law for each such table. Integrate to obtain the assertion. \(\square\)

The order of the two uses of the table argument is relevant. One almost sure assertion for each fixed raw \(x\) does not imply an assertion for all \(x\) on a common good table. The theorem needs only almost every \(u\) for the conditional tail and support requirements. The union over the row indices is taken only after the lower inputs have been frozen within a single rank.

This argument does not replace the criterion of III, Theorem 9.4. That criterion allows unreconstructed arbitrary fresh tests when the overflow probability can be made small in the whole system. Here the extra condition concerns the internal structure of each fresh experiment, and the example of §4 shows why simultaneous cutoff bounds need not follow.
