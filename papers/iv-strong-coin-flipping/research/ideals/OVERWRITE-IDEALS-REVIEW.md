# Review of the overwrite ideals in Paper IV

Independent proof check, 1 January 2027. The proposed result for every infinite size embeddable in the real sites passes subject to the Paper IV inputs below. It needs neither ground CH nor regularity of the selected size. Allow a fixed finite enlargement of the ground fragment for elementary transfer.

## 1. Statement checked

Write \(T=2^\omega,\ K=2^T\), and identify boards with subsets of \(T\). Let \(v\) be the prescribed full-domain probability. For an infinite \(L\subseteq T\), call a partial bit assignment \(p\) allowed if its domain \(W\subseteq T\) injects into \(L\). Its overwrite on \(x\in K\) is denoted by \(x[p]\). Define
\[
   \mathcal I_L=\{E\subseteq K: v\{x:x[p]\in E\}=0
                                      \text{ for every allowed }p\}.
\]
The check is for the following **single joint assertion**. For every such \(L\) and every family of events \((E_i:i\subseteq L)\),
\[
  (\forall i\subseteq L\ E_i\in\mathcal I_L)
     \quad\Longrightarrow\quad
  v\{x:\exists i\subseteq L\ \exists p\text{ allowed }\
                                  x[p]\in E_i\}=0.                   \tag{1}
\]
An infinite set of size \(\lambda\) injecting into \(T\) is represented by its image \(L\). Section 5 obtains the greatest ideal in ZF from (1).

## 2. The output size and the membership table

Work first in one symmetric real classifier \(M\) of IV over an arbitrary choice ground \(V\). Write \(\kappa=(2^{\aleph_0})^V,\ \delta=(\kappa^+)^V\). By IV model.tex, lines 1094–1119 and Lemma h2 at line 2212, either \(L\cong T\), or \(L\cong\lambda\) for an infinite initial ordinal \(\lambda\le\kappa\). In the former case full-site overwrites imply \(\mathcal I_L=\{\varnothing\}\). For the latter, fix **one** bijection \(e:\lambda\to L\) in \(M\). Work below a condition deciding the ordinal and named bijection as needed, defaulting away from that condition. Ground cardinals are preserved by the full ccc extension and hence by the intermediate symmetric model. We may use \(\lambda\) as a ground ordinal. There is no dependence here on \(\kappa=\omega_1\).

Use one \(T^\lambda\)-tuple to encode an index \(i\subseteq L\) by its bits along \(e\), an allowed assignment \(p\) by a partial list of real sites and values on \(\lambda\), and a success flag. Finite tags fit in reals. Any one assignment has such a code by an injection of its domain into \(L\). Off the hit event in (1) allow a distinguished failure code. This defines a total relation of the input board to a tuple, without choosing any enumerations simultaneously.

Here are the required details of P0 §§2,4. Support the relation, parameters and condition by a small closed diagram \(D\) and raw set \(P\). Take a fresh distinguished sample graph \(f\) of empty memory, so \(D'=D\cup\{f\}\) is closed. At \(f\) choose by ground mixing a tuple name satisfying the relation with Boolean value one. All \(\lambda\)-lists of canonical real names denote tuples in \(M\) by short closure (model.tex 1035–1059). The membership table
\[
             r\longmapsto \|R(f,r)\|
\]
has a **ground list of \(\lambda\) real arguments**. It is equivariant under the supporting subgroup for \(D',P\). Lemma c:lem:tables (consequences.tex 62–84) extends this equivariance to every probability automorphism fixing these graphs and raw parameters. Its proof uses \(\kappa^{\aleph_0}=\kappa\), valid for every ground continuum, and no fixed point property of \(\lambda\). In particular the table does not require a free argument enumerating all possible boards or the whole event family.

Use the forgotten presentation over \(D'\) (model.tex Lemma a4). Write all output coefficients in countable terms over these graphs and raw positions. Simultaneously move the at most \(\kappa\) extra raw slots to fresh **original** raw slots outside \(P\) and the slots of the terms. The raw renaming over this diagram is permitted even if it does not preserve every high name. Table equivariance preserves success at \(f\). Thus we have terms with only \(D'\), original raw positions and ground syntax. This step prevents any auxiliary tag whose memory requires \(f\) from being protected in the next step.

## 3. Inspection and replacement

Substitute a variable board \(x\) for \(f\) in every such term and call the output tuple \(a(x)\). Recursion on the ground syntax computes the actual bits, with the fixed graph defaults of IV. The fixed parameters and the output function are supported away from \(f\), since one can protect \(D\) and the original raw positions used. At \(f\) the computed tuple equals the moved name. The failure event of the proposed selector therefore has zero probability in \(M\) by the fresh-sample calculation (model.tex 1241–1253). This is almost-everywhere selection, sufficient for (1).

There are \(\lambda\) many bits' worth of output terms, **each countable**, in a ground list. Their disjoint union of nodes has ground cardinal at most \(\lambda\cdot\omega=\lambda\). Well-order the nodes in dependency order by rank and a ground enumeration within ranks. The order type is \(<(\lambda^+)^V\le\delta\), whether or not \(\lambda\) is regular. Compute each variable graph lookup from its already computed real address and ask only if that address has not been queried. All other operations are fixed computations from the record, including any applications of the retained graphs, and can be performed also after limits. This is one IV inspection. Empty steps may be suppressed. The final record determines \(a(x)\), and the queried set \(Q(x)\) has size at most \(\lambda\) by first occurrences in the node list.

Test the event that the output is a valid success code \((i,p)\) with \(x[p]\in E_i\). By the preceding selection this event agrees almost surely with the hit event. At fixed \(x\) replace the unqueried sites by a fresh \(z\). The new input has exactly the same record, hence the same output code. A success test is now precisely
\[
                 z[p']\in E_i,\qquad
        p'= p\ \cup\ (x\restriction(Q(x)\setminus\operatorname{dom}p)).
\]
The domain of \(p'\) has size at most \(\lambda\) by finite union for infinite well-orderable cardinals. Once \(x\) is fixed, this is **one fixed** overwrite and index, so the probability in \(z\) is zero by hypothesis. Invalid or failure codes give the empty section. The full-domain replacement theorem (adaptive.tex 12–35, proof 363–476) now gives probability zero before replacement. This proves (1) in every classifier. Finitary independence of queried bits alone would not justify the argument.

## 4. The one-sentence transfer

Universally supply a predicate \(E\subseteq K^2\) and a correct computation record for \(v\), combining the predicates by the finite tagging convention of presentations.tex 12–30. Use the implication conditioned on correctness of the record as in adaptive.tex 521–535. Universally quantify \(L\subseteq T\) in the board sort, testing infinitude by failure of all finite enumerations. An index is a board \(i\subseteq L\). Interpret \(E_i\) by the corresponding section, ignoring other codes.

Two boards code the domain and positive part of an assignment. Its domain injects into \(L\) exactly when there is a board coding such a graph in \(T^2\), by interleaving real addresses. The graph of the overwrite on a given board is tested on individual real sites. Substitute directly into the prescribed probability test (prescription.tex, equation eq:final) the two event formulas
\[
              E(i,x[p]),\qquad
              \exists i\subseteq L\ \exists p\text{ allowed }\
                                                  E(i,x[p]).
\]
Thus even the varying section in the antecedent and the existential witnesses in the final hit test use only lower-sort quantifiers once \(E\) and the record are supplied. Neither a selector nor its inspection nor an ideal is quantified in the transferred statement. This is one parameter-free \(\Pi^3_1\) sentence for **all** \(L\).

Use presentations.tex Theorem th:presentations(a), lines 117–126, together with the fixed record and probability conclusions of cor:level, lines 275–291. A single sufficiently large fixed finite fragment of ZFC suffices. This conclusion allows enlarging the fragment by a fixed finite amount. There is no inference that a previously chosen minimal fragment already proves the additional verification. Full ZFC presentations suffice as well.

## 5. Maximality, closure and sharpness

Work now in ZF with the prescribed translation-invariant full probability and (1). The empty overwrite gives nullity. The family \(\mathcal I_L\) is hereditary and closed under finite unions by taking the same overwrite throughout. For each translation \(h\),
\[
       x[p]+h=(x+h)[p+h\restriction\operatorname{dom}p],
\]
so \(\mathcal I_L\) is invariant. By (1), for any fixed allowed \(p\) the inverse overwrite of \(\bigcup_i E_i\) is contained in the null joint hit event. This proves closure under \(2^L\)-indexed unions. It also covers families indexed by subsets or images of \(2^L\) by padding or repetition. For the well-orderable sizes the joint hit event is itself invariant under allowed overwrites by composing two of them.

Conversely let \(\mathcal J\) be any translation-invariant ideal of null events closed under such unions. Take \(E\in\mathcal J\) and an allowed assignment \(p\) on \(W\). The set \(\{x:x[p]\in E\}\) is contained in
\[
                   \bigcup_{b\in 2^W}(E+\widehat b)
\]
where \(\widehat b\) is zero off \(W\). For a fixed \(x\) use \(b=(x\restriction W)+p\). The union is in \(\mathcal J\), since one injection \(W\to L\) suffices to index these translates by \(2^L\). Thus every inverse overwrite is null. This proves \(\mathcal J\subseteq\mathcal I_L\), without assuming that \(\mathcal J\) already contains arbitrary inverse overwrites.

For infinite well-orderable \(\lambda<\rho\) embedding into \(T\), the zero cylinder on a fixed \(\rho\)-set of sites lies in \(\mathcal I_\lambda\), since infinitely many specified bits remain untouched after any allowed overwrite and the finite fair probabilities tend to zero. It is outside \(\mathcal I_\rho\) by the constant-zero overwrite of all those sites. Its \(2^\rho\) translates on those sites cover the whole space. Thus inclusion of the ideals is strict and closure cannot in general be raised to \(2^\rho\)-indexed unions.

## 6. Sources checked by SHA-256

The proposal reviewed here is the general size statement in §1. The countable case was recorded in BLOCK-COVERS §2. P0 provides the tuple-selector construction, also detailed above for the relevant table. The cited IV files are the mathematical inputs for this extension.

| File | SHA-256 |
| --- | --- |
| paper4/model.tex | af3db9ac28a93a7e692ae59e0faacc69f62560c10d41c1000a9c36263e73066a |
| paper4/consequences.tex | e0583c1c78c70be28e6bbf39d389fac9ae79d2e080367ed60f61a6cf44e2231d |
| paper4/adaptive.tex | c954dc30b1c20e8e234df33fc1ebed62cdab493e3968aeef420dfcb611d9b179 |
| paper4/prescription.tex | cce5305dc9ca7286a6af600d438bcedb001e5a6bf8ede0a1fc31ea6a2b7586b8 |
| paper4/presentations.tex | 37b8e564409f8232729252d0049b2fd377fc5606ea0288f181b541c4fcb29f43 |
| agents/ii_laws/after-release/MODEL-SELECTION.md | 6313b5f00612e7c2fd1acdfe2e19f3f07cf1c3bb80190e99551416fcde2df35f |
| agents/audit_iv/BLOCK-COVERS.md | 1caab6ebce6c04777ed5c348a7d183b0fbbf39396c192ea0a6c84b07af5c764f |
