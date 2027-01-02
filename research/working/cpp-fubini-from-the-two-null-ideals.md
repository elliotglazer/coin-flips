# Fubini from the two iterated null ideals

Work in ZF. Let \(T=2^\omega\) with addition modulo two and let \(m\) be a translation-invariant, countably additive probability on \(\mathcal P(T)\). For \(D\subseteq G=T^2\) write
\[
 L(D)=\int m\{y:(x,y)\in D\}\,dm(x),\qquad
 R(D)=\int m\{x:(x,y)\in D\}\,dm(y).
\]
Write \(J\) for the law of the even and odd bits of an \(m\)-sample.

**Theorem.** If \(L(D)=0\) implies \(R(D)=0\) for every \(D\), then \(J=L=R\). Every surjective group endomorphism of \(T\) preserves \(m\). The conclusion holds also for \(T=2^I\) given a bijection \(I\cong I\times\omega\), using the corresponding split.

The earlier split criterion (earlier study outside this selection) compares an iterated experiment with a split experiment under address symmetry. This criterion compares just the two iterated orders. The proof of the implication uses finite Fourier sums.

**Proof.** Transposing \(D\) gives the reverse null implication. For a bounded nonnegative test, an integral vanishes exactly when the set on which the test is positive is null. Thus interchanging two adjacent integrations against \(m\) preserves vanishing in any finite order. Fix the preceding arguments and integrate out all the later ones to obtain the required two-variable test.

Transport \(m\) to a law \(q\) on \(G^\omega\) by a fixed reindexing of the bits. This makes \(q\) invariant under every translation of the sequence, including translations on any finite selection of entries. Fix \(D\) and define
\[
 A_n(s,x)=2^{-n}\sum_{e\in 2^n}
  1_D\left(x+\sum_{i<n}e_i s_i\right).
\]
This is the average over the span of the first \(n\) entries, since each point in that span has the same number of preimages.

Fix \(x\in G\), put \(v(z)=1_D(z+x)-1_D(z)\), and observe \(v(z+x)=-v(z)\). For \(\delta\in2^n\), replace \(s_i\) by \(s_i+\delta_i x\) for \(i<n\). The difference \(A_n(s,x)-A_n(s,0)\) becomes
\[
 2^{-n}\sum_{e\in2^n}(-1)^{e\cdot\delta}
       v\left(\sum_{i<n}e_i s_i\right).
\]
Averaging the square over \(\delta\) kills the off-diagonal terms and leaves at most \(2^{-n}\). Integrating in \(s\) and using translation invariance gives
\[
 \int |A_n(s,x)-A_n(s,0)|^2\,dq(s)\le 2^{-n}.
\]
For every fixed \(x\), the difference tends to zero for \(q\)-almost every \(s\), by summability.

For each \(\lambda\in\{J,L,R\}\), integrate the indicator of failure first in \(s\) and then in \(x\) with law \(\lambda\). The result is zero. The variable \(s\) uses one copy of \(m\), and \(x\) uses one or two. The adjacent exchanges above give zero in the opposite order. Take a single \(s\) on the intersection of these three conull sets. For each \(\lambda\), bounded convergence and invariance now give
\[
 0=\lim_n\int(A_n(s,x)-A_n(s,0))\,d\lambda(x)
   =\lim_n(\lambda(D)-A_n(s,0)).
\]
All three laws are translation invariant, since the split is a group isomorphism and translations in an iterated integral act separately. Hence they agree.

For a surjective endomorphism \(\rho\), the laws \(m\) and \(\rho_*m\) commute on every test by pulling back to \(m,m\), whose commutation was just proved. Both laws are translation invariant. The two integrals of \(1_A(x+y)\) give their respective values on \(A\), proving equality. Coordinate permutations are a special case. No family of conditional probabilities or choices of good sequences has to be selected. \(\square\)

## Application to the games

Use one reindexed sample to fill countably many boxes. For each fixed target, its value and the array of all other values have the two-order section identity by the theorem. A player who guesses that target without opening it makes exactly the same guess upon every modification of its value. Induct through the player's observation history to see this, including limit stages. The section of success at that target is empty or contained in a single guess. Arbitrarily many disjoint translates force that guess to have mass zero. Integrating the sections and taking the countable union over players and targets gives zero chance of any success. This conclusion also applies to two fixed boxes.

For the private limit (earlier study outside this selection) the game argument needs only a law of this kind on each finite dependency list. For a single law at the limit one still needs coherent values on old sets and a supported name for the graph. The theorem does not establish the null comparison for the forcing construction.
