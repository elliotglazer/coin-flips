# Rigidity from autonomous experiments

2 January 2027. Working proof, internal coin flipping. The two-board argument needs disjoint underlying supports and preservation of nullity in one direction. There is no independence hypothesis on a pair of arbitrary external laws.

## 1. Language and hypothesis

Work in a model \(M\) of set theory without Power Set, with Infinity, Foundation, full Separation and Replacement in the expanded language. We use fair Fubini probabilities of definable events on boards over each set of sites. A board on \(Y\) is a set \(b\subseteq Y\). The notation \(2^Y\) refers to this class and carries no assertion of its sethood. Invariance under injections of positions between boards means equality for pullbacks. Use the two iterated section identities on disjoint sums, and the corresponding countable additivity scheme. All events and functions mentioned below are definable with parameters, with nesting permitted.

Let \(T\) add existence of the set of reals and autonomous completeness (AuC) on every board. The latter applies to any uniformly definable set-indexed family of null events given pairwise disjoint supporting sets of positions. The union is null. By the random cut lemma every set in such a model injects into the reals. The lemma is proved in [Size bounds](size.md).

**Theorem.** Suppose \(M\models T\) and \(N\) is a definably interpreted model of \(T\) in \(M\). Use ordinary set-like interpretations so that the elements of each interpreted set are represented without repetitions by a set in \(M\), with the indicated relations definable. The formulation with an interpreted quotient is discussed below. Write \(I\in M\) for the real sort of \(N\). For a board \(b\) on the reals of \(N\), let \([b]\subseteq I\) be its trace. Let \(S\) be the definable class of such traces.

Suppose there is **one** definable family of events \((A_i:i\in I)\) on a board on \(Y\in M\), with pairwise disjoint specified supports \(P_i\subseteq Y\). Write \(A(z)=\{i:A_i(z)\}\). Assume the following two clauses.

1. The event \(A(z)\in S\) has positive probability.
2. For each definable event \(E\) on the real sites of \(N\), with arbitrary \(N\)-parameters, if \(N\) regards \(E\) as null, \(M\) regards \(A(z)\in [E]\) as null. Here \([E]=\{[b]:N\models E(b)\}\), evaluated by interpretation of that particular formula.

Then there is an \(M\)-definable isomorphism \(M\simeq N\), preserving the probabilities of all definable events. Both clauses follow from an equivalence of nullity for all the represented events with one common autonomous family, by taking the whole event in the reverse implication. The proof does not require an assumption about the biases of the \(A_i\). It is a scheme for interpreted formulas, with no internal satisfaction predicate for the universe.

## 2. Two trials

A definable null event of **two** independent interpreted boards pulls back to a null event on two external inputs, restricted to where both outputs belong to \(S\). In \(N\) the exceptional first boards with a nonnull second section form a definable null event. Use clause 2 for this event, then for each remaining section, then apply Fubini in \(M\). This argument is on fixed formulas, including all parameter instances of the section.

Fix an injection \(j:I\times\omega^N\longrightarrow I\) in \(N\), for instance by prefix coding. In \(N\), for two independent boards \(b,b'\), almost surely
\[
    \forall i\in I\quad\exists n\in\omega^N\quad
           b(j(i,n))\ne b'(j(i,n)).
\]
Each row failure has probability zero by the bounds \(2^{-k}\) for every finite \(k\) in \(N\). Their union is null by AuC on two copies, as different rows have disjoint positions. At a successful pair put \(d_i\) equal to the **internally** least successful \(n\), and put \(C(b,b')(i)=b(j(i,d_i))\). This defines an interpreted board by Separation. The choice of \(d_i\) need not be a search of standard finite duration.

For \(z,z'\) two external inputs let \(G\) mean that \(A(z),A(z')\) both lie in \(S\) and the indicated internal success holds. By the two-trial observation \(G\) has probability \(\gamma>0\), the square of the probability in clause 1. On \(G\) use \(C(z,z')\) for the trace of the resulting board. It belongs to \(S\).

## 3. Exchanging packets

For every \(x\subseteq I\) in \(M\), interchange the two inputs at all positions in
\[
                    \bigcup_{i\in x,\ n\in\omega^N}P_{j(i,n)} .
\]
This is an \(M\)-permutation of sites, denoted \(\sigma_x\). It exactly exchanges the reported bits in the indicated rows and fixes the other bits. The transformations compose by symmetric difference. At points where both the original and exchanged pairs lie in \(G\), the disagreement sets in each row coincide, including the interpreted least elements. Consequently
\[
                 C(\sigma_x(z,z'))=C(z,z')\mathbin{\triangle}x .
\]
The traces \(S\) are closed under symmetric difference. If \(x\notin S\) then \(G\) and \(\sigma_x G\) are disjoint.

Suppose there is such an \(x\). For each \(k\in\omega^M\) form the image \(x_k\) of \(x\) under \(i\mapsto j(i,\bar k)\), where \(k\mapsto\bar k\) is the unique recursion into \(\omega^N\) by interpreted successor starting at its zero. This map is injective by induction in \(M\). If \(k\ne l\) and \(x_k\triangle x_l\in S\), inverse image by the first injection in \(N\) would give \(x\in S\). Hence the events \(\sigma_{x_k}G\) are pairwise disjoint and all have probability \(\gamma\). This contradicts finite additivity in \(M\), taking \(k<r\) with \(r\gamma>1\). Thus every \(M\)-subset of \(I\) belongs to \(S\). In particular \(G\) now has probability one.

## 4. The collapse

For each \(a\in N\) choose, just for this \(a\), an interpreted injection \(e\) of the transitive closure of \(\{a\}\) into \(I\). This is possible by the size theorem in \(N\). Take its coded domain, distinguished point and coded membership relation in \(M\). These are sets by Separation on \(I\) and \(I^2\). Every \(M\)-subset of the domain is represented in \(N\) by §3. Thus the coded relation is well-founded in \(M\), by applying Foundation in \(N\) to the preimage of any nonempty subset. Extensionality follows from transitivity. The set collapse gives a value \(c(a)\) at the distinguished point. Two choices of codes give isomorphic pointed relations since the change of code in \(N\) gives an \(M\)-set of pairs. Hence \(c\) is definable in \(M\) without a uniform choice. Coding two transitive closures together shows that \(c\) is injective on interpreted elements and preserves and reflects membership. Its range is transitive.

These assertions are relative to \(M\), including well-foundedness. No external well-foundedness or standardness assumption is made. The argument works also for quotient interpretations if the index sort \(I\) has a definable presentation by an actual \(M\)-set of labels, one per interpreted real. The equations for \(c\) are invariant under changing representatives. A definable isomorphism on a quotient means a definable functional relation modulo its equivalence relation. No choice of representatives of all sets is required.

The range contains the actual natural numbers and all reals of \(M\). Indeed its least nonzero limit ordinal is \(\omega^M\) by transitivity and the absolute bounded description, and every subset of this set is represented by the injection argument. Thus \(c(\mathbb R^N)=\mathbb R^M\), and the range contains every \(M\)-subset of \(\mathbb R^M\).

Finally every \(x\in M\) has a pointed transitive-closure code on a subset of the reals, using the size theorem in \(M\). Pairing reals by interleaving bits puts all the data in the range. Well-foundedness is downward absolute and the pointed collapse there gives \(x\) by uniqueness in \(M\). This proves surjectivity.

## 5. The probabilities

In \(N\) the extracted \(C(b,b')\) has the fair board law. Swapping any specified rows preserves the pair law and translates \(C\) by their indicator. An invariant distribution obtained in this way equals the fair law on every definable test \(D\). Indeed draw another independent fair board \(v\). Integrating \(D(C+v)\) first over \(v\) gives the fair probability of \(D\). Integrating first over the pair gives the probability of \(D(C)\) by invariance. Defaults on the null exceptional set do not matter.

The same argument applies in \(M\) to \(C(z,z')\) by §3 and conullity of \(G\). Thus if \(E\) is any definable \(N\)-null event, the \(N\)-test \(E(C(b,b'))\) is null. Its two-trial pullback is null in \(M\) by §2, and hence \([E]\) is fair-null in \(M\).

Now use the collapse. Take any fixed \(N\)-definable event of probability \(p\). The event that its frequency on disjoint copies fails to converge to \(p\) is a definable null event in \(N\). After the identification of sites, the same failure is null in \(M\). Applying the frequency law to the interpreted event in \(M\) gives probability \(c(p)\) by uniqueness of the limit. Thus probabilities on all interpreted events agree. For an arbitrary set of sites use its embedding into the real sites in \(N\) and coherence.

Induction on formulas now establishes agreement in the original language, including arbitrary finite nesting of the random operators. Plain equality and membership use the collapse. At a binder use the already proved agreement on interpreted events and the induction hypothesis for its matrix. This proves the theorem.

## 6. Uniformity

The hypothesis needs one reporting family for all the tests used in the proof, including the parameterized sections. Allowing a different family for each event in isolation would not express such a simulation. For example a constant report in a nonempty event makes its pullback conull, and a constant report outside a proper event makes it null. These reports have empty supports. Merely testing the truth value of each null assertion by some separately chosen report would therefore impose no useful restriction.

Set-likeness here has a coding content. If the real sort is covered by a set of representatives with definable equality, pass to the quotient of that set by Replacement and use those classes as labels. The code argument of §4 then applies. An external assertion that individual predecessor collections happen to be small, with no internal presentation of the index sort, does not by itself supply a set of autonomous rows in the sense used above.
