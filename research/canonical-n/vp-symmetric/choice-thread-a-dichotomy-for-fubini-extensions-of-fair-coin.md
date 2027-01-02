# A dichotomy for total extensions of fair coin with independent coordinate blocks

30 December 2026. This generalizes the almost disjoint calculation for classifiers (earlier study outside this selection). Here there is no invariance under finite changes of the tested event. The needed independence will instead hold *conditionally* on the ordinary Borel input.

Let \(T=2^\omega\), with fair coin \(m\). Work in ZF with a countably additive total probability \(m^*\) on \(T\) extending \(m\). Suppose that on finitely many disjoint infinite position lists, the streams have independent \(m^*\) laws on rectangles of arbitrary real sets. Include in this hypothesis independence of additional finitely many disjoint digits with their usual fair laws. One may obtain this last clause by taking subsets of larger infinite blocks when there are infinitely many unused positions. These assumptions hold in particular for the real restriction of a total spreadable Fubini probability on \(2^T\), as proved in the cited note.

## 1. Dichotomy

Exactly one of the following holds.

* Every set of reals is equal to a Borel set modulo \(m^*\)-null sets.
* There is a function \(W:T\times T\to T\) such that, for \(x\) distributed by \(m^*\), the input \(x\) and all the streams \(W(x,y)\), \(y\in T\), have the joint ordinary fair product law on every countable list of distinct labels.

The second assertion is stronger than nonseparability of the probability algebra. It supplies real-indexed independent fair bits jointly independent of the entire Borel input. It concerns ordinary Borel tests on each given list. The first assertion refers to the null ideal of the total extension, not necessarily the ordinary outer-null ideal.

For exclusivity, a single fair bit independent of every Borel input test cannot agree modulo \(m^*\)-null sets with a Borel event. Equivalently, its intersection with such a representative would have to have probability both \(1/2\) and \(1/4\). In the first case the countable algebra of clopens is dense for the measure metric. In the second, choose one bit on each stream to obtain a family indexed injectively by all reals at pairwise distance \(1/2\), precluding a countable dense set.

## 2. The ordinary conditional probability

Suppose \(A\subseteq T\) has no Borel representative modulo \(m^*\). There is an ordinary Borel \(p:T\to[0,1]\) such that
\[
                   m^*(A\cap B)=\int_B p\,dm                         \tag{1}
\]
for every Borel \(B\). To see this, on the cylinder of \(x\restriction n\) put \(p_n(x)=2^n m^*(A\cap[x\restriction n])\). For \(k\ge n\) the squared \(L^2(m)\) distance of \(p_n,p_k\) is the difference of their squared norms, by the finite cylinder identity. The squared norms increase to a limit at most one. Take the first successive indices approaching this limit within \(2^{-4j}\). The successive differences along this subsequence are summable in \(L^1\), so it converges almost everywhere. Use its Borel limit with default zero. The cylinder identity passes to the limit and gives (1) by Borel uniqueness. This uses only the one countable table of cylinder values of \(A\).

If \(p\) were zero or one almost everywhere, (1) applied to the two regions would give a Borel representative. Thus for some \(0<\epsilon<1/2\),
\[
                        m\{\epsilon\le p\le 1-\epsilon\}>0.           \tag{2}
\]

## 3. Many conditionally independent trials

For \(y\in T\) and integers \(n,j\), use the infinite list of positions
\[
           e_{ynj}(k)=\langle n,j,\mathrm{code}(y\restriction k)\rangle
\]
with fixed recursive injective encodings. Lists for different triples meet only finitely, and for fixed \(y\) the lists for distinct pairs \(n,j\) are disjoint. Write \(i=(y,n,j)\), \(X_i=x\circ e_i\),
\[
                    B_i=\mathbf1_A(X_i),\qquad P_i=p(X_i).
\]
For each countable list of distinct \(i\)'s, the joint **Borel** law of \(x,(B_i)_i\) is given by first taking \(x\) fair, then independent Bernoulli trials with probabilities \(P_i\) at that \(x\).

It suffices to verify the assertion on finite cylinder tests. Fix a finite list of distinct triples and the inspected digits of \(x\). In each argument stream take a prefix long enough to pass every intersection with the other streams and every inspected digit. Condition on all the bits of these prefixes and on the inspected digits. No remaining tail meets any of those bits, and the tails are disjoint. The assumed independence now gives a product of the conditional probabilities for the prescribed signs of \(A\). For an individual prescribed prefix \(s\), the probability of a positive sign on that stream is \(2^{|s|}m^*(A\cap[s])\). Indeed the tail is distributed by \(m^*\) and independent of the prefix, so this identity follows from the same splitting on a single stream. By (1) this is exactly the average of \(p\) under fair coin with that prefix. Use \(1-p\) for the opposite sign. Since the tails are also independent in the ordinary fair law, the product agrees with the proposed conditional law integrated over the tails for this fixed prefix assignment. Summing over the finitely many assignments proves the cylinder calculation.

All further Borel calculations with countably many such variables can now be made in an ordinary product space, by simulating the Bernoulli trials with independent uniform variables and comparing them with the \(P_i\). This avoids invoking a disintegration theorem for the total measure on arbitrary sets.

## 4. Extracting uniform outputs

For a fixed pair \(y,n\), the probabilities \(P_{ynj}\) as \(j\) varies lie in the interval of (2) infinitely often for almost every ordinary \(x\), by independence of the argument streams under the ordinary law. The same holds for any specified countable list of such pairs. Given \(x\) with this property, the conditional Bernoulli law on the trial word for the pair is nonatomic.

An explicit uniform output uses nested subintervals of \([0,1]\). Split the current interval from left to right in proportions \(1-P_{ynj},P_{ynj}\) and keep the subinterval indicated by \(B_{ynj}\). The maximum length after \(k\) trials is at most the product of the first \(k\) larger proportions, which tends to zero by (2) along this input. The limiting left endpoint is uniform under the conditional trial law, since after each stage the probability of each prefix equals the length of its interval. Approximating a fixed initial interval by these finite partitions gives its probability exactly in the limit. Use the test that this endpoint is less than \(1/2\) as bit \(n\) of \(W(x,y)\). The endpoint formula is Borel in the probabilities and trial bits, with a harmless fixed convention on endpoints.

For any countable list of output pairs, the bits so obtained are independent fair bits conditional on almost every \(x\) in the ordinary simulation of §3. They use disjoint trial indices there. Their joint law with \(x\) is therefore the required product, and the Borel law identity of §3 transfers it to the original \(m^*\). This proves the dichotomy. The construction of \(W\) uses only the board \(A\) and the real coding its cylinder values, besides fixed recursive coding conventions.

## 5. Smaller choice grounds

If \(m^*\) is closed under wellordered null unions, every wellordered challenge of countable-support null tests for \((x,W(x,\cdot))\) can be avoided simultaneously, with any one positive countable-support Borel requirement imposed as well. In particular in a same-real inner \(S\) with such an \(m^*\), if \(Y=\mathbb R^K\) for a choice ground \(K\) and \(Y\) is wellorderable in \(S\), the second case gives a \(K\)-random \(Y\)-array in \(L(T,Y,A)\). The cylinder code needed above belongs to \(T\). See the classifier application, §4 (earlier study outside this selection) for the test argument.

Consequently if the surrounding universe admits no such product, **every** such total extension has the countable clopen algebra dense. In particular every invariant real predicate under finite changes has value zero or one, since its Borel representative is invariant modulo null sets under finite flips. For this last implication assume finite flips preserve \(m^*\), as they do for the translated Fubini restriction, or deduce their invariance directly from the prefix splitting in §3. Then all finite cylinders are independent of the representative by comparing equally long prefixes, which proves the zero-one assertion. This rules out an \(E_0\)-classifier under the same hypotheses, since each bit would be almost surely constant, whereas fibers are countable.
