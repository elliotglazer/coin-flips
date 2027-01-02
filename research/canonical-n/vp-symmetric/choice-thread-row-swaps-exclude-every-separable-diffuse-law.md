# Row swaps exclude every separable diffuse law

30 December 2026. This is a strengthening of the complement obstruction for the independent-rectangle example (earlier study outside this selection). No invariance is required of the diffuse law being excluded. The board need not satisfy Fubini, splitting independence or even a fixed finite marginal law. The row-swapping calculation also gives a way to transfer arbitrarily many wellorderable independent bits into an unrelated total law.

## 1. A vanishing discrepancy

Let \(T=2^\omega\). Work in ZF with a countably additive total law \(\rho\) on the boards \(2^T\), invariant under all permutations of the addresses. Let \(\mu\) be **any** countably additive total probability on \(T\) vanishing on singletons. For disjoint injections \(p,q:T\to T\), and each fixed \(A\subseteq T\), one has
\[
                       \int_A b(p(t))\,d\mu(t)
                       =\int_A b(q(t))\,d\mu(t)
                                          \quad\rho\text{-a.s.}       \tag{1}
\]
The exception can depend on the test \(A\).

Indeed partition \(A\) by the cylinders of length \(n\). Let \(Z_s(b)\) be the difference in (1) on the cell \(A\cap[s]\). Exchanging the two addresses \(p(t),q(t)\) throughout this cell is a fixed permutation. It reverses \(Z_s\) and fixes every other cell difference. Thus the mixed second moments between distinct cells vanish. For the full difference \(Z\),
\[
              \mathbb E_\rho Z^2
                       =\sum_{|s|=n}\mathbb E_\rho Z_s^2
                       \le \sum_{|s|=n}\mu(A\cap[s])^2
                       \le \max_{|s|=n}\mu([s]).
\]
The last quantity tends to zero. Otherwise there is a fixed positive threshold and an infinite finitely branching tree of cylinders of mass at least that threshold, giving a point of positive mass by choosing a leftmost infinite branch. This proves (1). In particular only fixed address swaps were used. There was no interchange of \(\mu,\rho\).

## 2. A weak autonomous test

Fix disjoint injections \(p_n:T\to T\) for \(n<\omega\). Suppose
\[
             \rho\{b:\forall t\quad (b(p_n(t)))_{n<\omega}
                                      \text{ is nonconstant}\}>0.    \tag{2}
\]
A fair board law with autonomous completeness (AuC) implies (2) with value one, by the single countable-coordinate null test of a constant row.

Then **no** diffuse total law on \(T\) can have a countable family of events distinguishing its measure algebra by intersection masses. In particular there is no such law with a countable dense family of events. There is also no such law with separable probability algebra: if only the equivalence classes of a dense family are supplied, one may formulate (1) directly on a class by taking its unique intersection mass independent of the representative. Each individual almost sure equality on a class follows by choosing that one representative, without any simultaneous choice.

For the proof take in (1) the countably many distinguishing events and all pairs \(p_n,p_j\). On one conull set of boards all the rows regarded as functions of \(t\) have identical classes in \(L^1(\mu)\). Thus for each such board, for \(\mu\)-almost every \(t\) the stream is constant, contradicting (2). Density is sufficient since agreement against a dense family gives agreement against every event by continuity in symmetric difference distance.

More generally, if \(\rho\)-nullity is preserved under wellordered unions, the same proof excludes **any wellorderable distinguishing family or dense subset**. Every positive part of a diffuse total law is itself diffuse after normalization, so the assertions hold locally on every positive part. The result applies even to laws not obtained as board marginals. In particular the symmetric limit in the separation theorem (earlier study outside this selection) admits no permutation-invariant board law satisfying (2), because it has a separable diffuse total law on the reals.

## 3. Exact averaging against an unrelated law

Now impose ordinary fair bit marginals and the standard independent rectangle conditions. Pullback along every address injection preserves \(\rho\), and disjoint copies are independent for arbitrary rectangles. Also impose AuC for real-indexed full board rows, with one null test per row. Write \(X=2^T\). Read the field \((g_t:t\in T)\) of disjoint full board rows from one random board. For every fixed \(F:T\times X\to[0,1]\),
\[
       \boxed{\quad
        \int F(t,g_t)\,d\mu(t)
                  =\int\!\left(\int F(t,z)\,d\rho(z)\right)d\mu(t)
                                         \quad\rho\text{-a.s.}\quad} \tag{3}
\]
Here \(\mu\) is again any diffuse total probability on \(T\). No self-Fubini assumption on either law or Fubini hypothesis between the laws is required.

Read countably many disjoint copies \(g^n_t\) in a single board with free space. This is possible by explicit pairings on \(T\). For each \(t\), the sequence \(F(t,g^n_t)\) has the ordinary Borel law of independent copies of \(F(t,z)\), by independence on arbitrary rectangles. Its averages converge to the indicated right inner integral by the bounded independent law of large numbers. The failure is a null test on the board consisting of the countable stack at \(t\). AuC gives the convergence simultaneously for all \(t\). For each such sample integrate the averages in \(t\) by bounded convergence.

On the other hand the individual numbers \(\int F(t,g^n_t)\,d\mu(t)\) are all equal almost surely. To see this repeat §1, exchanging the two entire rows at each \(t\) of one cell for each comparison. The discrepancy still changes sign on exactly that cell and its absolute contribution is bounded by the cell mass. This proves (3) for one copy inside the larger board, hence for the originally specified field by invariance under injections. The use of spare positions in this proof therefore imposes no restriction on the original field.

For a lower-input version take any fixed finite number of bits or a countable stream per \(t\), and \(F(t,\cdot)\) Borel on these bits. The convergence test then needs only ordinary independent bit marginals and the corresponding simultaneous row test, with reindexing of the original field as above. In particular an ordinary fair row-normality test as in the independent streams note (earlier study outside this selection) suffices when \(F\) is the indicator of a fixed pattern in a finite string, multiplied by a fixed indicator in \(t\).

## 4. Testing given families in the measure algebra

Assume also that \(\rho\)-nullity is preserved under wellordered unions, as follows from self-Fubini. In (3) one may impose a wellordered list of challenges \(F\) simultaneously, even with varying diffuse laws. For example let \(\mathcal D\) be any wellordered collection of event classes for a fixed diffuse \(\mu\), and let \(I\subseteq T\) be wellorderable. Using the assignment \(t\mapsto g_t\), there is a family \((E_i:i\in I)\) of \(\mu\)-events giving independent fair bits, jointly independent of all the events in \(\mathcal D\) and the sigma algebra they generate. Take
\[
                         E_i=\{t:g_t(i)=1\}
\]
and impose (3) for all finite patterns and their intersections with finite Boolean combinations of \(\mathcal D\). These tests are unaffected by changes of representatives on null sets. Thus no simultaneous choice of representatives is required. The identity for the generated sigma algebra follows by probability uniqueness. More generally any specified wellordered family of board events can be tested in place of the individual bits, reproducing all its finite probabilities inside \(\mu\), independently of \(\mathcal D\).

This gives the wellorderable portions of a product algebra inside **every** diffuse total real law, independently of any preassigned wellorderable subalgebra. On the actual input points the map \(t\mapsto g_t\) simultaneously reproduces all the prescribed distributional tests. It is not claimed to preserve all board events at once.
