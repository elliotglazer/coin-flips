# Wellorderable positive hits of an arbitrary self-Fubini probability

30 December 2026. The first argument uses only ZF with dependent choice, total probabilities and the indicated split law. In the second part we apply it in the full classifier using [the classifier construction](../../consistency-parts/construction.tex) and simultaneous thin sections (earlier study outside this selection), §4.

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

## 3. A size dichotomy in the full classifier

In \(M\) let \(Y\) be any image of a subset of \(\alpha\times 2^\theta\) for any two ordinals \(\alpha,\theta\). Then every subset \(P\subseteq Y\) is wellorderable or contains a copy of \(T\). In particular **the positive-hit set (2) is wellorderable**. This applies to the space of all wellorderable subsets of the reals, using a \(\kappa\)-list with activation bits and its active range, with \(\kappa\) the ground continuum.

For the dichotomy pass to a surjection onto the nonempty set \(P\), defaulting at one point where necessary. Choose a common support \(D,Q\) for this map and its parameters. Take an old list of \(\kappa\) addresses leaving \(\kappa\) old addresses unused. Write \(\tau_\kappa\) for the resulting word marginal. The following detection assertion is the part of [the shorter-word sampling theorem](choice-thread-universal-sampling-in-the-full-classifier.md), §2, that still works at and above the endpoint.

There is a wellordered list, supported on \(D,Q\), of samplers
\[
                              f_j:2^\kappa\longrightarrow P
\]
such that each nonempty subset of \(P\) supported there has positive probability under at least one of them. In detail, use the old ordinals below \(\alpha\) for the first argument of the surjection, and for the second argument use all lists of \(\theta\) ground terms with at most \(\kappa\) distinct terms, using the \(D\)-graphs, \(Q\)-bits and input word. Every word name has at most \(\kappa\) distinct Boolean entries by the word-name bound (earlier study outside this selection), §2. A preimage predicate on words supported by \(D,Q\) has full stabilizer equivariance by the invariant small hull of C §7, using just these distinct entries at any one input.

If detection failed on a positive Boolean part, incorporate failure of all the listed tests into the supported preimage predicate. Take a witnessing ordinal index on a positive piece and a witnessing word name. In the presentation retaining just \(D\), the at most \(\kappa\) different bit terms use at most \(\kappa\) more raw slots. Permute them into the designated old-address replies of a fresh sample at its first service, fixing \(Q\), as in the shorter-word argument. This gives a positive success on a supported null test of that sample, contrary to C §9. This proves detection without an assumption on the cofinality of \(\theta\).

The union \(U\) of all the point atoms of all these laws is wellorderable. To see this, use a single board to get countably many independent \(\tau_\kappa\)-words, with the ordinary finite independent laws by splitting and reindexing the old addresses. For each fixed \(j\) the outputs hit every atom of its law almost surely, since there are only finitely many of mass at least \(1/n\) for each \(n\). By wellordered null closure of the board law this holds simultaneously for all \(j\). One successful list therefore gives a wellordered enumeration covering \(U\). No uniform choice of orderings of the individual atom sets was used.

The set \(U\) itself is supported on \(D,Q\), by definition from the list of samplers. If \(P\) is not wellorderable, detection on \(P\setminus U\) gives one sampler with positive probability there. Repeating this sampler independently until it hits that set gives a board-valued-input function into \(P\) with point-null output law, using a default on the null failure event.

Finally take \(T\) independent board fields on one board and evaluate that function on each. The simultaneous thin-section theorem for two distinct indices excludes all pair collisions almost surely. Indeed each collision has zero product probability by point-nullity, and this is a fixed two-field test. A successful board provides an injection \(T\to P\). This proves the dichotomy.

## 4. Limits of the conclusion

For \(Y=T\) the size dichotomy alone transfers by elementary strong coin flipping, since both wellorderability of a given set of reals and existence of a real injection into it are lower-sort assertions. Thus (2) is wellorderable there as well, even for self-Fubini probabilities on unpresented domains. CPP gives the same for every real image. For larger word domains §3 is a statement in the full classifier.

The conclusion concerns the points hit with positive probability. It is consistent with every draw producing a new singleton outside that set. It does not say that two arbitrary self-Fubini probabilities commute. The proof shows how wellorderable sections obstruct a failure of commutation, without selecting a point of each section.
