# Collection at the size of the continuum, and the arity of the universal sentence

29 December 2026. Work in ZF and put \(T=2^\omega\), \(K=\mathcal P(T)\). Write
\[
      H=\{a:\mathrm{tc}(\{a\})\text{ injects into }T\}.
\]
Here membership, injections and all cardinal comparisons are ambient. References to the two supplied sources below are by their section labels. This note separates an arity calculation from the open implication.

## 1. Exactly what must be proved

Write CPP for the assertion that for every equivalence relation on \(T\), its classes inject into \(T\). Equivalently, any image of a subset of \(T\) injects into \(T\). Restrict the class map for the relation of equal images, declaring unused inputs a separate class. Write \(B(\mathcal R)\) for the following assertion about a total relation \(\mathcal R\subseteq T\times K\):
\[
    \exists F\subseteq T\times T\quad
                \forall x\in T\ \exists s\in T\ \mathcal R(x,F_s),
        \qquad F_s=\{z:(s,z)\in F\}.
\]
The index \(s\) need not equal \(x\), and no function selecting \(s\) from \(x\) is supplied.

**Theorem in ZF.**

1. Ordinary Collection in \(H\), for formulas with set parameters of \(H\), is equivalent to CPP together with \(B(\mathcal R)\) for all total relations defined over the three sorts of integers, reals and boards with parameters in those sorts.
2. The stronger assertion in the first theorem of *hereditary.tex*, §h1, for arbitrary ambient relations from \(a\in H\) to \(H\), is equivalent to CPP together with \(B(\mathcal R)\) for all total ambient \(\mathcal R\subseteq T\times K\).

**Necessity.** Every board and every finite real-arity relation is in \(H\) by interlacing. The sets \(T,\omega\) belong to \(H\). For an equivalence relation \(E\) on \(T\), the unique class \([x]_E\) is in \(H\) and its definition is absolute there. Collection for this one formula yields a set in \(H\) containing every class. Its injection into \(T\) proves CPP. This already works with the corresponding instance of Replacement.

Every formula over the three sorts translates into one over \(H\) by interpreting a board quantifier as a quantifier restricted to the subsets of \(T\). No board sort has to be an element of \(H\) as a whole. Apply Collection to the total relation with input set \(T\) to obtain \(b\in H\) containing at least one witness at each input. In the strong case apply the ambient assertion directly. Inject \(b\) into \(T\) and use the corresponding boards as rows at those indices, defaulting to the empty board elsewhere. This proves the two versions of \(B\).

**Sufficiency.** The standard code is a board coding a subset of \(T\), an extensional well-founded relation there and a distinguished node. Well-foundedness here means existence of a minimal element in every nonempty subset, a board-quantifier test without dependent choice. Restrict to the nodes at or below the root, using finite paths, then collapse. Equality of the decoded objects is existence of an isomorphism of the restricted codes, given by a board. Membership is equality with a decoded immediate predecessor. Thus every formula on \(H\) translates to a three-sort formula on valid codes, since every member of \(H\) has such a code. This also proves that \(H\) is a set by Replacement on the set of codes.

For a relation from \(a\in H\) to \(H\) take an injection \(j:a\to T\), which belongs to \(H\) by interlacing the two presentations of the transitive closures and coding ordered pairs. Require at \(x=j(u)\) a board decoding to a witness for \(u\), using a fixed code elsewhere. The translated relation has the required three-sort definition in the ordinary case. In the strong case take the ambient relation on codes by Separation, with no definability requirement. Apply \(B\). Discard invalid rows and decoded objects witnessing no instance. The remaining objects form a set \(b\) meeting every section. The union of their rooted transitive closures is an image of a subset of \(T^2\) by sending a row and a node to that node's collapse. By CPP it injects into \(T\); adding one root shows \(b\in H\). This proves both assertions. The sufficiency argument is the abstract part of *hereditary.tex*, §§h2 and h8.

## 2. Quantifier bookkeeping

Use the convention in *A universal fourth-order sentence for the real-classifier model*, §§Statement and verification. After coding finite tuples, an arbitrary relation \(\mathcal R\subseteq T\times K\) is **one event**, e.g. represent \((x,Y)\) by a board with one tagged singleton \(\{x\}\) and another section \(Y\). A family of boards indexed by reals is **one board** by interlacing. CPP is a three-sort assertion: quantify over a board for \(E\) and a board for the graph of a real-valued classifying function. Therefore:

* Each ordinary instance uses only the three lower sorts. The ordinary scheme must not be identified with a single formula by inserting an unverified truth predicate for all these formulas.
* The strong conclusion is a single \(\Pi^3_1\) sentence in the paper's notation, using one universal event variable and only lower-order quantifiers after it. An arbitrary fifth-order function assigning witness families simultaneously to every event would be a different assertion.
* The displayed \(\Phi\) of that paper itself takes board-level dependent choice and the verification of the prescribed probability against every record and submitted test. Its statement and proof do not list CPP or either witness principle as a separate conjunct. The predicate \(\mathcal A_R\) in §anchors is used by its formula; no event providing a simultaneous graph of legal grounds is an input. The use of \(\mathrm{DC}\) for boards to verify the first-admission record in §verification handles countable sequences only.
* In *hereditary.tex* §h7, the covering-witness lemma proves \(B\) for all ambient relations in the specific symmetric model, by a simultaneous collection of \(\kappa\) terms and \(\omega_1\) copies in the choice ground. Its §h8 additionally invokes CPP there. Neither step is supplied just by the arity of \(\Phi\).

There is nevertheless a single \(\Pi^3_1\) coding of **ordinary** Collection too, if desired. A fourth-order relation records satisfaction of all three-sort formulas with finite assignments of parameters. Its entries are indexed by a natural number and a finite tuple of lower-sort values, uniformly tagged as one board. Every Tarski clause is checked with lower-sort quantifiers, including the clause for an assignment extended by one board. ZF gives existence by recursion on formula construction and uniqueness by induction. Quantify universally over proposed records, and for every correct record require \(B\) at all formula codes and finite parameter assignments where the record verifies totality, together with CPP. This coding uses an actual fourth-order variable and does not internalize truth in the three sorts. As usual the uniform internal assertion includes all internally finite formula codes if one works in a nonstandard ambient model.

## 3. What the arity does and does not transfer

Between transitive ZF models with the same reals and boards every ordinary instance agrees, by the translations above. Actual fourth-order events may differ. From a larger model to a smaller one with those lower sorts unchanged, both the universal SCFA and strong Collection descend, by universal event quantification. Thus simply passing to a same-board inner of the known classifier model cannot give a counterexample. Conversely agreement on all four sorts transfers the strong form as well, as in the finite-order comparison of *The universal sentence in the set capture extension*. None of these observations decides whether the prescribed-measure axiom itself yields CPP and the respective witness principle.

