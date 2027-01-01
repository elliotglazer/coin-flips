# Finite-distance bounds and common labels for noisy whole boards

30 December 2026. This is a noise lemma for the **total** law on whole boards. No approximation by finite-coordinate tests of the events on the boards is assumed. It applies to arbitrary labels and to countable sets of labels, including names for such sets in a further forcing.

## 1. Main statement

Use the ground assumptions of the finite-support theorem and the cover (K) of the intersection-number note, denoted K. The auxiliary forcing has CCC3 and (K), and may be trivial. Write \(G=2^T,\ T=2^\omega\). Finite tuples of boards are sampled by the independent reindexings of the old law \(m\).

Use a finite table applied at each address to \(k\) independent boards, with outputs \(X,Y\) in two finite alphabets. Thus \(X,Y\) themselves are whole words on \(T\). Discard unused letters and suppose that the bipartite graph of occurring pairs of letters is connected. Suppose \(S(X)\) and \(R(Y)\) are names for countable sets of labels in a common possibly new set. Assume
\[
  \text{for independent copies }X,X',\quad
          \Vdash S(X)\cap S(X')=\varnothing
                      \quad\text{almost surely}.                 \tag{1}
\]
Then
\[
                       \Vdash S(X)\cap R(Y)=\varnothing
                      \quad\text{almost surely}.                 \tag{2}
\]
All almost-sure assertions are in the old ground and exclude even a **possible** collision. For example, any countable-valued labeling having no atom in the sense of positive incidence of any fixed label, in the case of the trivial forcing, satisfies (1) by Fubini.

We prove the binary additive case first, then handle arbitrary finite connected tables. In particular the theorem applies to a sparse random mask \(u\), formed by the intersection of \(n\) independent boards, and \(u+v\) where \(v\) is an independent mask of the same form. These words are generally dependent.

A useful observation is that any fixed finite permutation of the input patterns preserves the total law, even if a different permutation is specified at each address. A switch of two patterns differing in just one bit is a translation of that bit's board by a function of the other boards. This preserves the law by translation and Fubini. The edge switches generate every permutation of the finite cube. Address-dependent permutations can be treated on the finitely many pieces where the choice is constant, performing the corresponding switches only there. Consequently two finite tables with the same dyadic frequencies give the same **whole-word** law, by padding to equal numbers of input bits and permuting the patterns. All uses of independence for new finite tables below are justified this way.

