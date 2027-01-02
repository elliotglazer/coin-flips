# The extension by arbitrary class marks excludes the prescribed law

30 December 2026. The inputs are the old static-test and closed-pair lemmas of [Autonomous completeness and one-bit changes](../../orderable-images/autonomous-completeness-and-one-bit-changes.tex), labelled `lem:rr-static` and `lem:closedpairs`, and its corollary `cor:samecube`. The proof concerns the extension by the forcing of marks in that manuscript. It uses none of the estimates for the new sampled law.

**Theorem.** In the marked extension \(M[G]\) there is no normalized finitely additive translation-invariant probability on all events of the board which is definable in \(M[G]\) from old parameters. The parameters may include ordinals, arbitrary elements of \(M\), and in particular any reals or boards of \(M[G]\).

Here \(M\) denotes the old unary symmetric model, \(T=2^\omega\), \(K=2^T\), \(\tau\) is the old stream law, and \(B=K/{=_{\tau\text{-ae}}}\). Board addition is bitwise XOR. Write \(b(x)\) for the class of \(x\in K\), a surjective homomorphism. In \(M\), \(Q\) consists of arbitrary partial maps from \(B\) to \(K\times 2\) with domain empty or a surjective image of \(T\), ordered by extension. In the extension \(u=\bigcup G\) is total, and \(T,K,B,b\) are unchanged. An event is a subset of \(K\) and can be new.

## 1. The domain of any condition is negligible

First, there is no surjection \(T\to B\) in \(M\). Given any old map \(a:T\to B\), choose an old support for its name and consider
\[
                         P(t,Y)\iff b(Y)=a(t).
\]
This predicate is invariant under the well-orderable edits of the old static-test lemma. For a fixed \(t\) take one representative \(D\) of \(a(t)\). For a random old field \(Y\), the scalar \(\tau(Y\triangle D)\) has expectation \(1/2\) and second moment \(1/4\). Indeed the bit tested at one stream is fair, and two independent streams are distinct almost surely, giving independent fair bits. These calculations use the old Fubini law. Thus \(P(t,Y)\) has probability zero. The static-test lemma applied to one fresh named field gives a class outside the range of \(a\), simultaneously for all \(t\). There is no selection of representatives for the range in this argument.

Let \(p\in Q\) and \(L=\operatorname{dom}(p)\). In \(M\) there are arbitrarily large finite families of disjoint translates of \(L\) in \(B\). For \(L\ne\emptyset\) and finitely many translates \(b_i+L\), the set of shifts conflicting with any of them is
\[
                            \bigcup_i (b_i+L+L).
\]
If nonempty this set is a surjective image of \(T\), by interleaving reals and coding a finite tag. It misses a point of \(B\). Induct and lift the finitely many shifts to \(K\). Thus \(b^{-1}(L)\) has arbitrarily many disjoint translates in \(K\), witnessed in the old model. This remains true in \(M[G]\), so every invariant finitely additive probability there gives \(b^{-1}(L)\) mass zero.

## 2. Two different actions on names

Suppose a condition forces that a fixed formula with check parameters defines a unique probability \(v\) as in the theorem. Pass to a closed pair \((S,p)\) below it with support enlarged to include all those old parameters and the quotient data. Use the manuscript's convention of working on an old Boolean gate included in the support. In particular the name for \(L=\operatorname{dom}(p)\) is supported by \(S\). Two facts will be used separately.

* The old support action fixes the canonical \(Q\)-name for its generic union. Indeed it fixes \(Q\) as a poset and permutes its conditions and their entries together. Consequently the closed-pair decision lemma applies to sentences using this name and the indicated supported old parameters. In particular \(p\) decides each such sentence. Equivalently, in the proof of that lemma, transporting either of two conflicting extensions by a frozen twin leaves the assertion about the canonical generic union unchanged.
* In \(M\), an actual automorphism of \(Q\) can change the generic union while fixing all check names. For any old bijection \(h:K\times 2\to K\times 2\), transform a condition by applying \(h\) to its values at classes outside \(L\), leaving the domain and every other value unchanged. This is an automorphism since marks on a domain are arbitrary. It fixes \(p\), and maps the generic union to the corresponding relabelled union in the transformed generic extension. The two generic extensions are equal. The definition of \(v\) gives the same law in both.

## 3. Relabelling by prefixes

Take a fixed recursive sequence of distinct addresses \(a_n\in T\). Read \(c(R,\epsilon)(n)=R(a_n)\) from a mark. For a nonempty finite binary string \(s\) put
\[
             E_s(u)=\{x:b(x)\notin L,\ s\subseteq c(u(b(x)))\},
\]
where string inclusion denotes an initial segment. For any two such strings \(s,t\) there is an old bijection of the mark space sending the \(s\)-cylinder onto the \(t\)-cylinder. On the selected stream use prefix replacement there. Its complement is the disjoint union of \(|s|\) cylinders indexed by the first disagreement with \(s\), and similarly for \(t\). Repeatedly split a cylinder in two until both finite lists have the same length and match them by prefix replacement. Leave all other coordinates and \(\epsilon\) unchanged.

For every rational \(q\), \(p\) decides the sentence \(v(E_s(u))>q\), by the first action in §2. The second action shows that the decision must be the same for \(t\). Hence \(p\) forces the four events with prefixes \(0,1,00,01\) to have equal probability. The first two partition the complement of \(b^{-1}(L)\), which has mass one by §1. The last two partition the first. This contradicts finite additivity.

## 4. Consequences

The prescription in [A universal sentence for the real classifier model](../../orderable-images/a-universal-sentence-for-the-real-classifier-model.tex), equation `eq:final`, defines its values without any new parameter. The verification record can be recovered in ZF by the specified recursions. Thus \(\Phi\) fails in the marked extension. By the [finite-fragment transfer](scfa-one-finite-fragment-and-the-three-transfers.md), §3, this also excludes the elementary axiom for the full classifier or a fragment sufficient for its proof of \(\Phi\).

This obstruction allows the existence of the manuscript's law \(\mu'\), which can use new event data. It rules out using the marked extension to satisfy just the prescribed axiom while violating the elementary one. The two models agree on all tests over \(HC\) with a fixed bounded sequence of reals as predicate, since such predicates are coded by unchanged subsets of \(T\), and hereditarily countable sets and their relations are recovered from unchanged real codes. The obstruction uses the new events on \(K\).
