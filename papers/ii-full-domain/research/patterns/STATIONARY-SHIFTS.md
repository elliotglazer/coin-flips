# A uniform family of translations for stationary patterns

Research note ST0, 1 January 2027. All arguments here are in ZF. Use the Part II hypotheses of a full fair Fubini law on the real sites \(T=2^\omega\) and the given **single family** of injections \(j_\alpha:\alpha\to T\) for \(\alpha<\Theta\), where \(\Theta\) is the least positive ordinal which is not a surjective image of \(T\). We take \(\Theta=\lambda^+\), \(\kappa=\operatorname{cf}\lambda\). The ordinal assumption can equivalently be obtained from the simultaneous injection family by the joint range argument below.

This is a variant of the eventual-difference proof. It uses one fixed list of clopen-valued shifts. For every board the list gives successful simultaneous tests at **all sufficiently late indices**, with no probability exception in this assertion. Consequently the field law gives simultaneous success almost surely.

## 1. Cardinal details

Order all pairs \((\alpha,\xi)\) with \(\xi<\alpha<\Theta\) lexicographically. Their image \(J\) by \((\alpha,\xi)\mapsto j_\alpha(\xi)\) is wellorderable by first occurrences. Its cardinal \(\lambda\) is strictly below \(\Theta\) since an injection of \(\Theta\) into \(T\) would give a surjection in the opposite direction. Every \(\alpha<\Theta\) injects into \(J\), so \(\Theta=\lambda^+\). Fix one bijection \(J\to\lambda\). We obtain simultaneously injections \(e_\alpha:\alpha\to\lambda\), and the inverse bijection gives an injection \(\lambda\hookrightarrow T\).

The cardinal \(\Theta\) is regular. If \(b:\delta\to\Theta\) is cofinal with \(\delta<\Theta\), send each \(\beta<\Theta\) to the pair consisting of the least \(i\) with \(b(i)>\beta\) and the value \(e_{b(i)}(\beta)\). This injects \(\Theta\) into \(\delta\times\lambda\), which injects into \(\lambda\), a contradiction.

Take one increasing cofinal sequence \((\gamma_i)_{i<\kappa}\) in \(\lambda\). Define \(g_\alpha:\kappa\to\lambda\) successively by taking \(g_\alpha(i)\) to be the least ordinal in \(\lambda\) outside
\[
              \{g_\beta(i):\beta<\alpha,\ e_\alpha(\beta)<\gamma_i\}.
\]
At most \(|\gamma_i|<\lambda\) ordinals are forbidden. For \(\beta<\alpha\), once \(\gamma_i>e_\alpha(\beta)\) the two values differ, so the functions are eventually different in pairs. If \(\kappa=\omega\), this would inject \(\Theta\) into \(\lambda^\omega\hookrightarrow T^\omega\cong T\), impossible. Thus \(\kappa\) is regular uncountable. Here regularity of the cofinality uses just composition of cofinal maps between ordinals. No ordinal choice principle was used. Also \(T\times\kappa\cong T\) by pairing and Cantor–Bernstein.

## 2. A stationary list of finite tables

Fix a stationary \(D\subseteq\kappa\). Let \((h_n:n<\omega)\) enumerate all functions \(T\to 2\) given by a finite initial segment and a finite bit table. These include all possible assignments on any prescribed finite list of distinct inputs, by separating them with finite prefixes.

There is a sequence of maps \(d_\alpha:\kappa\to\omega\), \(\alpha<\Theta\), such that for every finite list of distinct \(\alpha_j\) and every finite list of integers \(n_j\) of the same length,
\[
                 D\cap\bigcap_j\{i:d_{\alpha_j}(i)=n_j\}
                          \quad\text{is stationary}.                    \tag{1}
\]

To see this, read bits \(U(a,i,k)\), \(a<\lambda,i<\kappa,k<\omega\), on distinct sites. The index set injects into \(T\). Take \(d_\alpha(i)\) to be the first \(k\) with \(U(g_\alpha(i),i,k)=1\), using zero if none. For each fixed choice in (1), on a tail the different \(g_{\alpha_j}\) have pairwise distinct values by §1. Specify just the finite lists of bits \(0^{n_j}1\). The resulting finitely many columns on the tail use disjoint sites, so they have the full finite product law of fair fields on that tail by the section identities and spreadability. This includes all subsets as tests.

Successive splitting by Theorem 14.2 gives a stationary intersection with \(D\) almost surely. More explicitly, one may pad columns on the missing initial segment by distinct unused sites, reserving them in advance. Over the stationary tail of \(D\), a first prescribed bit retains a stationary set almost surely. For each fixed successful earlier selection, apply 14.2 to the stationary set retained at that selection. Interchange at each finite step, without any simultaneous choices of clubs. This proves (1) almost surely for the specified lists. All such lists are wellorderably indexed by finite products of ordinals. Lemma 4.1 therefore gives one \(U\) successful for all of them. Fix it. The same argument can include a fixed wellorderable list of stationary sets.

## 3. A deterministic bound on bad shifts

Set
\[
                         C_\alpha(t,i)=h_{d_\alpha(i)}(t).
\]
Fix arbitrary data indexed by a subset of \(T\). At index \(s\) specify a positive integer \(r_s\), a list \(t_1,\ldots,t_{r_s}\) of distinct real sites, and **any** target \(w_s:D\to 2^{r_s}\), which can vary with \(i\). Lists can repeat at different indices with different targets. Write \(B_\alpha=b+C_\alpha\) for a fixed arbitrary board \(b\).

For this board and any one index \(s\), at most \(2^{r_s}-1\) shifts fail the test
\[
          \{i\in D:(B_\alpha(t_j,i):1\le j\le r_s)=w_s(i)\}
                             \quad\text{is stationary}.                \tag{2}
\]
Indeed suppose \(2^{r_s}\) different shifts fail. Assign the \(2^{r_s}\) vectors in fixed order to these shifts. For each shift take the first \(h_n\) inducing its assigned vector on the tuple. By (1) there is a stationary set in \(D\) on which the vectors of the shifts exhaust all possibilities. Intersect with the finitely many clubs witnessing the failures. This is possible in ZF because finite choice suffices and any finite intersection of clubs is club at regular uncountable \(\kappa\). At any index in this intersection the discrepancy between \(b\)'s answers and \(w_s\) occurs among the shift vectors, contradicting one failure. This proves the bound. It also works with the \(2^{r_s}\) replaced by any finite number of selected covering vectors which always correct the answer to some allowed target.

At a fixed board \(b\), enumerate the bad shifts at each \(s\) in increasing order. Their union is thus a partial image of \(T\times\omega\cong T\). It is bounded in \(\Theta\), since an unbounded subset would have order type \(\Theta\) by regularity. The union is formed directly, with no choice of clubs. Consequently all sufficiently late shifts pass (2) simultaneously for the entire list.

## 4. The probability statement

For a random board let \(\delta(b)<\Theta\) be the supremum of the successors of all its bad shifts, taking zero for the empty set. Its law is concentrated on a countable set of ordinals by Lemma 4.1. Indeed each positive point of mass at least \(1/k\) belongs to a finite list in increasing order, and the remaining zero-mass points have null union.

By regularity there is one \(\alpha<\Theta\) above all these ordinals. The board \(b+C_\alpha\) therefore passes every test almost surely. Translation invariance gives the result for the original board. In particular take as tests all finite tuples and all fixed bit patterns, coded together by reals. For a wellorderable family of \(D\)'s the final probability-one assertions can be intersected by Lemma 4.1. There is no simultaneous assertion for all stationary sets chosen after the board.

The same proof works with any proper ideal containing the bounded sets in place of the nonstationary ideal, reading “stationary” as “positive,” provided each nonzero quotient interval is infinite. This condition makes each fixed positive set split into two positive sets almost surely by the translation argument of 14.2, so it supplies (1). With the hypotheses here on \(\kappa,T\) the no-free-ultrafilter consequence of the Part II law rules out any atom in such a quotient as in 14.2.

## Inputs and scope

This version uses the Part II v1.1.0 source below and the ordinal construction of the proposed extension. The conclusion on \(\kappa=\operatorname{cf}\lambda\) is separate from a possible statement at the least regular \(\kappa\) with no surjection \(T\to\mathcal P(\kappa)\). No equality of these two parameters is used.

    eac1c7d9b2815a50f4df8b17569ca690a8a062a9458baa49acb250585f983424  subsets.tex
    f633f811aa377d67249e3a098d3547eab824777846d551ed2833db3e3d5013c6  reflection.tex
    e5cea27ca49f17917e1e1b665361bed7fa6fc6d24ac56259a35645d7960a3ef0  statements.tex
