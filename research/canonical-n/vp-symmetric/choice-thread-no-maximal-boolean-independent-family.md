# No maximal Boolean independent family in any atomless quotient of the board

30 December 2026. This concerns **Boolean** independence, requiring only that every finite pattern be nonzero. It is separate from [probability independence](choice-thread-no-maximal-orthonormal-or-independent-family.md). There is no probability on the quotient in the hypotheses. The proof uses finite patterns on the index set of the given family and translations of a random board.

## 1. Statement

Work in ZF with dependent choice. Put \(T=2^\omega\). Assume the total translation- and permutation-invariant Fubini probability \(\rho\) on boards \(2^T\), with autonomous completeness. Let \(\mathcal J\) be any proper ideal of subsets of \(T\). Put \(B=\mathcal P(T)/\mathcal J\), and write \([b]\in B\) for the class of a board.

Let \((a_i:i\in I)\) be a Boolean independent family in \(B\). Thus for every finite partial map \(p:I\rightharpoonup 2\),
\[
                     c_p=\bigwedge_{i\in\operatorname{dom}p}a_i^{p(i)}
                            \ne0,\qquad a^1=a,\quad a^0=\neg a .
\]
If \(I\) is infinite or \(B\) is atomless, then almost surely
\[
       \forall p\qquad c_p\wedge[b]\ne0
                       \quad\text{and}\quad c_p\wedge\neg[b]\ne0.   \tag{1}
\]
In fact the given family can be extended by **a full real-indexed new family**. In particular no atomless quotient has a maximal Boolean independent family. Neither representatives of the \(a_i\)'s nor an ordering of \(I\) are required.

## 2. Small index sets

Call an index set small if it has no surjection onto \(T\). Use [the small-union theorem](../../orderable-images/finite-changes-and-null-subgroups.tex), which gives completeness of board nullity under unions over any such set and closure of these sets under finite words and subsets.

For each fixed \(p\), the relative Boolean algebra below \(c_p\) is infinite. Indeed every remaining label gives a distinct nonzero element \(a_i\wedge c_p\) if \(I\) is infinite, and atomlessness gives the assertion directly otherwise. For every natural number \(n\) take \(n\) distinct elements of this relative algebra and choose representatives. Translation by them maps the event \(c_p\wedge[b]=0\) to \(n\) disjoint events of equal probability. Hence this event is null. Its complement-side analogue is also null. This proves (1) for small \(I\).

## 3. A countable set of significant indices for each board

Suppose now that \(I\) surjects onto \(T\). Use the auxiliary topological space \(2^I\) with basic cylinders \(U_p\) for the patterns. It has nothing to do with the probability \(\rho\) on the original board. Define two disjoint open sets there,
\[
      O_b^1=\bigcup_{c_p\le[b]}U_p,\qquad
      O_b^0=\bigcup_{c_p\le\neg[b]}U_p .
\]
Indeed compatible conditions have a common nonzero refinement \(c_{p\cup q}\). Put \(V_b^j=\operatorname{int}\overline{O_b^j}\). These regular open sets are still disjoint, since two dense open subsets of a common nonempty open set must intersect. Failure of (1) means exactly that some \(V_b^j\) is nonempty.

Every regular open subset \(V\) of this cube is invariant under each single-coordinate flip outside a countable set of indices. To see this choose a countable disjoint family of basic cylinders in \(V\) whose union is dense there. Here are details avoiding any use of a maximality principle. Assign \(U_p\) the weight \(2^{-|\operatorname{dom}p|}\) and finite unions their ordinary weights by passing to a common finite set of coordinates. Let \(q\) be the supremum of the weights of finite unions contained in \(V\). Choose countably many such finite families with weights approaching \(q\). Their joint union is dense in \(V\), since a nonempty basic cylinder in \(V\) disjoint from it could be added to all those finite unions. If desired disjointify by subtracting earlier cylinders at each finite step. All coordinates used form a countable set. Flips outside it preserve the union, hence preserve its interior of closure, which is \(V\).

Define canonically
\[
           S(b)=\{i:\text{flipping }i\text{ changes }V_b^0
                                      \text{ or }V_b^1\}.
\]
This is countable for every \(b\). The cylinder choices in the proof are only for one fixed open set, with no choice across boards.

## 4. The translation test

Fix \(i\in I\) and take one representative \(a\subseteq T\) of \(a_i\), only for this calculation. Write \(b'=b\triangle a\) and \(H_i^\ell=\{z\in2^I:z(i)=\ell\}\). Then
\[
            V_{b'}^j\cap H_i^\ell
                     =V_b^{j\mathbin{\mathrm{xor}}\ell}\cap H_i^\ell .
                                                                    \tag{2}
\]
For the original open sets this follows by refining any witnessing pattern to include \(i\): on \(c_p\) with \(p(i)=\ell\), membership in the translated board is the old membership toggled by \(\ell\). Passing to interior of closure commutes with restriction to these clopen halves.

If (1) fails at \(b\), then
\[
                             i\in S(b)\cup S(b').
\]
Otherwise choose a nonempty \(V_b^j\). It contains two points differing just at \(i\), by its assumed flip invariance. The point on side zero belongs also to \(V_{b'}^j\) by (2). So does the point on side one by invariance there. But on side one (2) puts that point in \(V_b^{1-j}\), contradicting disjointness.

Let \(p_*\) be the probability of failure of (1). Translation invariance in the **original** board law now gives
\[
                          \Pr_b[i\in S(b)]\ge p_*/2
                                \qquad(i\in I).                  \tag{3}
\]
Take a surjection \(q:I\to T\). For each fixed real \(t\), taking any one \(i\) over it shows \(\Pr_b[t\in q[S(b)]]\ge p_*/2\). For each fixed board, on the other hand, \(q[S(b)]\) is countable and has probability zero under the fair stream marginal. Integrate in those two orders using the Fubini law on independent boards. It follows that \(p_*=0\). This proves (1) in the remaining case.

## 5. Simultaneous extension

For each fixed finite \(k\), \(k\) independent boards almost surely augment the family to another Boolean independent family, by (1) inductively and Fubini. The resulting failure is a single fixed null test on \(k\) boards. By [the simultaneous fixed-test lemma, §2](choice-thread-independent-real-indexed-bits-in-every-diffuse-law.md) a field of boards indexed by all reals avoids this test on all distinct \(k\)-tuples almost surely. Intersect over \(k\). The resulting real-indexed family of classes works, and in particular its members are distinct.

Examples include \(\mathcal P(\omega)/\mathrm{Fin}\), by restricting to a fixed countably infinite subset of the board, and the probability algebra of any diffuse total real law. The assertion for the latter requires no invariance of the real law. Unlike ordinary independence of events, the initial finite pattern probabilities can be arbitrarily small, subject only to positivity. The finite family case can fail without atomlessness, for instance if one pattern is an atom.
