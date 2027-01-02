# Recovering probabilities from “almost all”

2 January 2027. Internal coin flipping. This is a direct qualitative axiomatization. No real-valued probability on infinite boards occurs in the axioms. Use the base theory and parameter conventions of [Comparison](comparison.md).

## 1. Axioms

Write \(N_Y E\) for nullity of a formula of a variable subset of \(Y\). Equivalently take the quantifier asserting that its complement holds for almost all subsets. Require extensionality and the following schemes.

1. A proper ideal, closed under uniformly definable countable unions.
2. Translations preserve nullity. Pullback along any injection of positions preserves and reflects nullity.
3. On \(Y\sqcup Z\), a test is null exactly when for almost every \(z\subseteq Z\) its section on \(Y\) is null. Apply also in the other order.
4. On the countable coin board, if a sequence of finite cylinder events has summable fair finite fractions, almost surely only finitely many occur. A cylinder here is any test on a specified finite set of positions, presented by its finite truth table.
5. If \(E\) on \(Y\) is nonnull, then almost every board on \(\omega\times Y\) has a row in \(E\).

The fourth scheme calibrates the countable coin experiment. The fifth connects a test to its repeated trials. Both follow immediately for numerical Fubini laws, by the union bound on tails and the finite independent trials formula. We make no claim of minimality of this list. A general ideal with a Fubini rule should not simply be identified with a probability.

**Theorem.** These schemes are mutually definable with the coherent numerical Fubini laws of [Comparison](comparison.md). More specifically they entail a unique real \(p_Y(E)\) such that almost surely the frequencies of \(E\) along successive independent rows tend to this real. Nullity is equivalent to \(p_Y(E)=0\).

## 2. Two samples and a random swap

Use successive disjoint blocks of row indices \(B_n\) of length \(2^n\), starting at zero. For any definable natural-valued label \(D\) of one board and any array \(z\) of boards let
\[
       F_n(z,t)=2^{-n}|\{i\in B_n:D(z_i)\le t\}|\qquad(t\in\omega).
\]
We claim that for almost every pair \(z,w\) of arrays,
\[
               \sup_{t\in\omega}|F_n(z,t)-F_n(w,t)|
                                      \longrightarrow 0.            \tag{1}
\]
Fix two arrays and exchange their \(i\)-th rows when an auxiliary fair bit \(r_i\) is one. At each threshold the new difference is an average of independent signs times fixed coefficients in \(\{0,1,-1\}\) in the finite coin experiment. For \(m=2^n\), the fourth moment is at most \(3/m^2\), by expanding and keeping only paired indices. There are at most \(2m+1\) distinct coefficient lists as the threshold varies. The fair fraction where the supremum exceeds a fixed rational \(\epsilon>0\) is at most
\[
                   \frac{3(2m+1)}{m^2\epsilon^4}.
\]
These fractions are summable in \(n\). By (4) of §1 and countable closure, the swapped pair has (1) for almost every \(r\). Change the order by (3) of §1. For almost every fixed \(r\), almost every pair has (1) after the swap. For any one such \(r\), the swap is a permutation of positions, proving (1).

In particular, for each \(D\) there is one reference array \(w\) such that (1) holds at almost every \(z\). We do not choose such arrays simultaneously for different labels.

## 3. Comparing lengths

For a definable event \(E\), let \(b_n(z)\) be its proportion on \(B_n\). Apply §2 to its indicator. There are fixed numbers \(c_n\) such that \(b_n(z)-c_n\to0\) almost surely. We show \(c_n\) converges.

Let \(k\mapsto n_k\) be any strictly increasing sequence. Partition \(B_{n_k}\) into \(2^k\) consecutive intervals of equal size \(2^{n_k-k}\). Use disjoint groups of fair bits to take one uniform index in each interval. For each fixed \(z\), in this finite experiment the sampled proportion at stage \(k\) has mean \(b_{n_k}(z)\) and variance at most \(1/(4\cdot2^k)\). The difference tends to zero for almost every string of choices by the finite calibration and countably many rational tolerances.

For each fixed string the choices specify a single injection of row indices taking \(B_k\) to the selected entries of \(B_{n_k}\). Thus the sampled proportion differs from \(c_k\) by a sequence tending to zero for almost every \(z\). Using qualitative Fubini and properness, take one pair realizing both limits and the original reference comparison. It follows that \(c_{n_k}-c_k\to0\). Two subsequences tending to the lower and upper limits now show these limits equal.

Define \(p(E)\) as the unique almost sure limit of the block proportions. This defines the graph of the number in the almost-all language. The reference arrays were only used in the existence proof. Invariance under translations and marginal coherence follow by applying the axiom to all rows together. Intersect the specified conull events for two disjoint events and their union to obtain finite additivity, and similarly for normalization. A null event has cut zero by countable closure across the rows.

## 4. No mass escapes

Let \(D\) be any total definable label in \(\omega\). Write \(s=\lim_t p(D\le t)\). Take \(w\) from §2. For each \(t\), \(F_n(w,t)\to p(D\le t)\), by (1) and §3. If \(\eta=1-s>0\), take \(l\) with \(p(D\le l)>s-\eta/8\). Starting with \(r_{-1}=l\), choose increasing \(n_j\) so that
\[
       F_{n_j}(w,r_{j-1})\le s+\eta/8 .
\]
Then take \(r_j>r_{j-1}\) at least the maximum label of \(w\) on \(B_{n_j}\). All choices can be least choices. Set
\[
                     A=\bigcup_{j\ \mathrm{even}}(r_{j-1},r_j].
\]
At any \(z\) satisfying (1) with \(w\), each of these successive intervals, even or odd, contains a proportion at least \(7\eta/8-o(1)\) on its own block. The proportion with label at most \(l\) tends to \(p(D\le l)\). Along even blocks the \(A\)-proportion has lower limit at least \(7\eta/8\), and along odd blocks it has upper limit at most \(\eta/4\). This contradicts §3 applied to \(D\in A\). Hence \(s=1\).

Applying this result to the labels of any uniformly definable countable partition gives countable additivity, including a complement cell if necessary. The argument uses the uniform threshold estimate in (1) only for the fixed reference \(w\) and one new predicate \(D\in A\).

If \(p(E)=0\), the event that some row lies in \(E\) has mass zero by countable additivity. If \(E\) were nonnull, the same event would be conull by the last axiom of §1 and hence have mass one. This identifies the given null operator with numerical zero.

## 5. Fubini and the ordinary limit

For a definable \(D(x,y)\), take a single \(y\) and an array \(z\) of \(x\)'s. For every \(y\), almost surely in \(z\) the block proportions of \(D(z_i,y)\) converge to \(p(D_y)\). By the section axiom the assertion holds almost surely on the combined board. Its exceptional class has numerical mass zero. Integrate the block proportions with respect to the combined law. Every summand has integral \(p(D)\) by coherence. The limit has integral \(\int p(D_y)\,dp(y)\) by coherence for simple dyadic functions and approximation. This proves the section formula by bounded convergence, and the other order follows by the same argument. Bounded convergence here needs only continuity of a supplied decreasing sequence of sets of exceptions for each rational tolerance.

We now have the finite independent laws. The variance estimate along square lengths followed by interpolation gives the ordinary frequency assertion in §1 and also uniqueness for any other coherent system inducing the same nullity. All definitions use graphs of individual real cuts. Translation of nested expressions proceeds recursively, as in [Comparison](comparison.md) §5.

No appeal to countable choice is made. In particular the reference array in §2 is fixed once per argument, and \(A\) in §4 is a set of integers obtained from this one array by recurrence and Separation.
