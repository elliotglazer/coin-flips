# Wellorderable positive hits of an arbitrary self-Fubini probability

30 December 2026. The first argument uses only ZF with dependent choice, total probabilities and the indicated split law. In the second part we apply it in the full classifier using the classifier construction and simultaneous thin sections, §4.

Let \(\mu\) be a countably additive probability on **all** subsets of any set \(X\), with self-Fubini on every subset of \(X^2\). No small presentation, sampler or commutation with another probability is assumed.

## 1. The null-union threshold

Call an index set \(I\) small for \(\mu\) if every \(I\)-indexed union of \(\mu\)-null subsets of \(X\) is null. This property passes to subsets, images, countable unions, and restriction of \(\mu\) to any positive event with normalization. For subsets use empty entries elsewhere. For images pull back the family. For countable unions take the union on each piece first. For a restriction view all the null subsets as sets on the original space. Every wellorderable set is small, by self-Fubini applied to the first-hit order on a least positive initial union.

Let \(T=2^\omega\) and \(\tau\) be a total translation-invariant fair stream probability with split Fubini. We use a sequence of independent streams encoded by one stream, with the finite independent laws on all tests. These properties hold for the ordinary stream in the board experiment. The proof also works on any group with a translation-invariant probability having self-Fubini and a supply of such independent samples.

**Lemma.** Suppose \(x\mapsto A_x\subseteq T\) is any family with each \(A_x\) null under \(\tau\) and small for \(\mu\). Then
\[
                        \mu\{x:t\in A_x\}=0
                                    \quad\text{for }\tau\text{-a.e. }t.   \tag{1}
\]
In particular this holds if each \(A_x\) is wellorderable, without a simultaneous choice of wellorderings. Wellordered null closure for \(\tau\) and point-nullity give the other hypothesis in this case.

**Proof.** Write \(B_t=\{x:t\in A_x\}\). Suppose (1) fails. The formula
\[
                        \rho(E)=\int \mu(E\cap B_t)\,d\tau(t)
\]
gives a nonzero measure dominated by \(\mu\), by monotone convergence. Choose \(H\) of positive \(\mu\)-mass and \(\delta>0\) such that
\[
                          \rho(E)\ge\delta\mu(E)\qquad(E\subseteq H).
\]
For instance use a positive set for \(\rho-\delta\mu\) of strictly positive signed mass for sufficiently small \(\delta\). One may obtain it by successively removing negative pieces of at least half the largest remaining negative magnitude. The magnitudes are summable, so the final remainder has no negative subset and retains positive signed mass.

For independent streams \(t_i\), integrate the last stream first. On each fixed past the current remainder \(E\subseteq H\) loses expected mass \(\rho(E)\) on the next trial. Thus
\[
                  \mathbb E\mu\left(H\setminus\bigcup_{i<n}B_{t_i}\right)
                         \le (1-\delta)^n\mu(H).
\]
No interchange of \(\mu\) and \(\tau\) has been made. The expectation of the mass of the infinite remainder is zero.

For any fixed \(t\) the shifts \(t_i=t\oplus r_i\) of independent fair streams \(r_i\) work in the same calculation. By self-Fubini of \(\tau\) between \(t\) and the stream encoding the \(r_i\), fix a sequence \(r_i\) for which the infinite remainder is null for all \(t\) in a conull set \(C\). Put
\[
                      L_x=C\cap\bigcup_i (r_i\oplus A_x).
\]
Every \(L_x\) is \(\tau\)-null and small for \(\mu_H\), the normalized restriction. For **every** \(t\in C\), almost every \(x\) for \(\mu_H\) has \(t\in L_x\).

Now consider \(L_x\subseteq L_y\). For fixed \(x\), almost all \(y\) satisfy it, by smallness of \(L_x\) applied to the missing-point events. For fixed \(y\), take one \(t\in C\setminus L_y\). Almost no \(x\) satisfies the inclusion. The normalized restriction still has self-Fubini, a contradiction.

## 2. Positive hits

For any set \(Y\) suppose \(L_x\subseteq Y\) is wellorderable for every \(x\). Then
\[
                        P=\{y\in Y:\mu\{x:y\in L_x\}>0\}             \tag{2}
\]
contains **no copy of \(T\)**. Otherwise use an injection \(j:T\to P\) and apply §1 to \(A_x=j^{-1}L_x\). Every stream would have positive hit probability.

This already rules out, for any self-Fubini probability, almost sure membership of each prescribed real in a random wellorderable set of reals. The proof also excludes a positive probability of membership separately at each real, even if the probabilities have no common positive lower bound.

