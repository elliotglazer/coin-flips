# The numerical prescription in an extension with the same boards

30 December 2026. Use the prescription and real-classifier theorem of [A universal sentence for the real classifier model](../../orderable-images/a-universal-sentence-for-the-real-classifier-model.tex), abbreviated U. Suppose \(M\subseteq N\) are transitive ZF universes with the **same reals and boards** \(T=2^\omega,\ K=2^T\). Assume \(M\) is the ordinary full classifier in U over a choice ground \(V\), with frequency probability \(\mu\). Assume \(N\) has dependent choice for relations on subsets of \(K\). We do not assume it has any board probability.

For \(E\subseteq K\) in \(N\) put
\[
     \mu_*(E)=\sup\{\mu(A):A\in M,\ A\subseteq E\},\qquad
     \mu^*(E)=1-\mu_*(K\setminus E).
\]
The old sets here are taken from the set \(\mathcal P(K)^M\in M\).

**Theorem.** On all events of \(N\), the prescribed number \(v\) of U is **exactly** \(\mu_*\). Consequently mere complementation \(v(E)+v(K\setminus E)=1\) on all events is equivalent to
\[
 \forall E\in\mathcal P(K)^N\ \exists A,B\in\mathcal P(K)^M
 \quad A\subseteq E\subseteq B\quad\land\quad\mu(B\setminus A)=0.       \tag{1}
\]
Under (1), \(v\) is countably additive, invariant, self-Fubini and uniquely determined among finitely additive extensions of \(\mu\). The remaining test for \(\Phi\) is autonomous completeness on the new families.

## 1. Reading a new event

Use a correct record computed in \(M\). Its tests have only the three common sorts as quantified domains, so it is correct in \(N\). The lower-sort readings, including the candidate test on \(r\), agree in the two models. For the final universal formula in \(N\) one may use this record because all correct records agree. In particular \(v\) agrees with \(\mu\) on old events. The requirement that the actual predicate of a successful section imply membership in \(E\) makes \(v\) monotone. It follows that \(v(E)\ge\mu_*(E)\).

Conversely consider any rational \(q\) passing U's final test for \(E\) via the wellorderable \(b\subseteq T\). Use \(b'=b\cup (T\cap V)\). Both the board and its wellorderability are old. The winning data for this \(b'\) include \(r\), the finite list \(i\), and a parameter pair \(d\), with
\[
       \chi_{i,q}(d)\qquad\text{and}\qquad
       A=\{x:\psi_i(d,x)\}\subseteq E.
\]
All these data are old by the rank convention in U. U's ground identification and small intermediate ground theorem apply to **this** \(r\) in \(M\), giving \(\mu(A)>q\). The implication into \(E\) is needed only in \(N\). This proves the reverse bound. In particular, if the extension adds a set splitting every old positive event, both that set and its complement receive prescribed number zero.

## 2. Attaining the bounds

Fix one old correct candidate \(r_0\) over \(b_0=T\cap V\). For every old event \(A\), the old finite basis sections for this one candidate contained in \(A\) have measures with supremum \(\mu(A)\), by U's representation and finite-subunion calculation. They have **board codes**, the finite list and the parameter pair. Thus the supremum for \(\mu_*(E)\) can be taken just over the old basis sections contained in \(E\).

Choose countably many such sections approaching the supremum, using dependent choice on boards in \(N\) and the empty section if needed. Their whole code sequence is one board and hence belongs to \(M\). The union is an old subset of \(E\) and has measure \(\mu_*(E)\). Apply the same argument to the complement. This gives (1) from equality of the two bounds, with the converse immediate. For any countable list of events in \(N\), perform the countably many choices on basis codes together. The resulting upper and lower approximants are sequences in \(M\). These details avoid assuming that arbitrary countable sequences of old events are old.

## 3. The extension properties

Every finitely additive probability in \(N\) extending \(\mu\) must take values between the two bounds. Under (1) they agree. A disjoint sequence has simultaneous old lower approximants, again disjoint, and old upper approximants differing from them by a countable union of old null sets in \(M\). Countable additivity follows from the old law. All translations and permutations of addresses are old, so invariance follows by transporting the bounds.

For a new relation on \(K^2\) pack it on a fixed split board and apply (1). Its old upper and lower relations differ on a product-null set. By old Fubini their sections have the same old measure for almost every first board, and the analogous assertion holds in reverse. Off these old exceptional sets the new section measure equals the common old one. Thus both integrals agree with the measure on the split board. The same argument works in any fixed finite dimension.

In particular a new function \(f:K^m\to T\) agrees almost everywhere with one in \(M\). Take simultaneous old approximants to the countably many digit events, and use the lower approximants for the output. The discrepancy is covered by one old null set. This conclusion on real-valued functions does not assert an analogous result for arbitrary functions taking values in \(K\).

## 4. A useful invariant form of the obstruction

Let \(D\) be an old equivalence relation on \(K\) such that every old saturated event is null or conull under \(\mu\). If (1) holds, every new saturated event either contains an old saturated conull event or misses such an event. Indeed take an old positive subset on a positive side and then its old \(D\)-saturation. This saturation is unchanged because the board domain is unchanged. Thus the old zero-one law on the quotient lifts exactly as the filter generated by its old measure-one sets.

For example the criterion detects any generic colouring of that quotient with both colours meeting every old positive saturated set. No definability of the colouring is needed. For the separate case of the unary marked model see [the relabelling obstruction](scfa-homogeneity-transfer-the-marked-extension-excludes-the-prescribed-law.md), which does not assume the old unary model is the full classifier in U.

The use of the full classifier hypothesis above can be localized. It suffices to have in the old model a cofinal tail of anchors on which every legal candidate's finite lower tests are sound for the same \(\mu\), and one such candidate's basis that approximates every old event from below. The same numerical conclusion need not follow just by postulating an invariant extension of a law between arbitrary same-board models.
