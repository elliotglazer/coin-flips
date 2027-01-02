# The strong coin-flipping axiom and countably closed inners

29 December 2026. Work in ZFC. Let $T=2^\omega$. A board is a subset of $T$, and an event is a set of boards. The **strong coin-flipping axiom** (SCFA) is the specific parameter-free $\Pi^3_1$ sentence in *A universal sentence for the real classifier model*, Theorem 1.1, called $\Phi$ there and $\Psi$ in the set capture supplement. It includes dependent choice at the level of boards. Its remaining clauses say that every correct record gives a prescription satisfying the measure axioms on every submitted test. This includes autonomous completeness. CPP and the additional transport conclusion of the classifier model are separate statements.

Here $\omega$-closed means containing every ambient countable sequence of elements of the inner model. The consistency construction of a classifier extension and the stated theorem that the extension satisfies SCFA are inputs for the forcing application only.

## Why the ordinary Chang model may be too small

In fact $\mathsf{ZF}+\mathrm{SCFA}$ proves $\omega_1\hookrightarrow T$. Apply normalization to the full event. The defining supremum for $v$ gives a positive passing rational and a well-orderable anchor $b$ such that every well-orderable $b'\supseteq b$ has an admissible candidate $R\supseteq b'$ for the ground test. If $b$ were countable, enlarge it by a fixed sequence of distinct reals $a_n$, the real coding the sequence, and a Borel code of the function sending a sequence code $x$ to the real with $n$th bit $1-x_n(n)$. Use a total Borel extension on malformed codes if necessary. The enlarged $b'$ is countably infinite.

Apply the second ground test to $a=\{a_n:n<\omega\}$, which is equipotent to $b'$. There must be a surjection $u:a\to R$ such that the enumeration $\langle u(a_n):n<\omega\rangle$ has a code in $R$. The first ground test puts the diagonal real in $R$, a contradiction. Thus $b$ is uncountable and well-orderable. In particular an AD model cannot itself satisfy SCFA.

In the other direction no wellorder of all reals is possible, by applying the invariant countably additive marginal on $2^\omega$ to a selector for finite changes. Every function from this probability space into an ordinal is concentrated on countably many values. Indeed remove the countably many positive fibers. If the remainder has positive measure, comparing the two ordinal values on its square contradicts Fubini by taking the least initial segment with positive inverse image. In the latter argument restrict both variables to that segment. In particular there is a real random over $L[A]$ for every set of ordinals $A$ of a witness model. The Borel null sets with codes in $L[A]$ form a wellordered list of null sets for the marginal. The map to the first covering index on their union and the preceding argument show that the union is null. This uses the usual identification of the marginal on Borel sets with the fair coin law by uniqueness. The same applies with any extra real parameter.

## Exact reduction to a family of boards

Given $B\subseteq\mathcal P(T)$, write
$$
 C(B)=\bigcup_{\alpha\in{\rm Ord}}L(B,{}^\omega\alpha).
$$
Constructibility includes the transitive closures of the parameters. Assume $B$ contains the singleton boards and is closed under tagging ambient countable lists of its members into one board. Use a fixed recursive injection $\omega\times T\to T$ with disjoint clopen columns.

This is the least $\omega$-closed inner ZF model containing $B$. For detail one may start a continuous hierarchy at the transitive closure of $\{B,\omega\}$, adjoining definable subsets and countable sequences at successors and taking transitive closure. Its union satisfies ZF. The reflection argument for Separation and Replacement uses stages closed under the witnesses for a fixed finite list of subformulas, obtained by taking an $\omega$-sequence of bounds in the ambient ZFC. For Power Set the stages containing the individual subsets of a fixed set are bounded by ambient Replacement. The rest follows directly by closure at successor stages, including the construction of all ordinals.

Every stage lies in a sufficiently large $L(B,{}^\omega\alpha)$. Indeed such a constructible universe has every ambient countable sequence of its elements presented by ordinals below $\alpha$, finitely many parameters from the transitive closure of $\{B\}$ and finitely many words on $\alpha$. To see this, encode the presentations by one countable sequence of ordinals below $\alpha$ and one tagged sequence of boards. Use the finite definition trees for the constructible hierarchy. Parameters from $T$ can themselves be coded by singleton boards. For any fixed set length of the continuous hierarchy, bound the sizes of all its stages and their finite definition codes by taking $\alpha$ sufficiently large. More explicitly, one may present members of these stages by countable well-founded trees labelled by the stage numbers, formula indices, finite tuple indices and leaves from the transitive closure of $\{B\}$. A sequence node has countably many children. At a definability node evaluate the indicated formula over the earlier stage, already formed in the induction. The auxiliary members introduced by transitive closure of the graphs of sequences only need finite pairing and projection labels. This proves by induction that each such sequence is present when needed. Conversely the hierarchy contains every full word space by its closure and ZF. It therefore contains each displayed constructible universe.

The following statements are equivalent.

1. There is an $\omega$-closed inner model $S$ of ZF satisfying SCFA.
2. For some $B$ as above, $\mathcal P(T)^{C(B)}=B$ and all event tests of SCFA in $C(B)$ pass with this board sort.

Take $B=\mathcal P(T)^S$. The containment $C(B)\subseteq S$ gives equality on the board sort, since all members of $B$ belong to $C(B)$. The two models have the same lower sorts. Every event tuple from $C(B)$ is tested in $S$ by exactly the same formula with the same lower quantifiers. This proves downward preservation, including for the prescribed evaluation rather than an unspecified measure. The reverse implication follows from the construction. This argument works for any fixed $\Pi^3_1$ sentence in the same sorts.

## The size of a negative test

Suppose $|B|\le\mathfrak c=|T|$ in the ambient universe. Every board and every subset of $B$ belonging to $C(B)$ already belongs to
$$
 \bigcup_{\alpha,\beta<\mathfrak c^+} L_\beta(B,{}^\omega\alpha).
$$
Start with an arbitrary such presentation and take a countably closed elementary hull of a large regular $H_\theta$ of size $\mathfrak c$ containing it and every member of $\operatorname{tc}(\{B,T\})$. This is possible since $\mathfrak c^\omega=\mathfrak c$. Its collapse fixes the object, $B$ and $T$. The collapsed word space is the full word space on the collapsed ordinal, by countable closure. Construction over the collapsed parameters is absolute.

Code $B$ as the range of the sections of a single $D\subseteq T^2$. The conditions on singletons and tagging use only real quantifiers. The assertion of either a new board or a failing event tuple is $\Sigma^2_1(D)$. Supply a real-indexed copy of the required construction as above, together with its truth tables. Its size is at most $\mathfrak c$, including its word space. Extensionality, well-foundedness and fullness of that space are verified with only real quantifiers since a sequence of real indices is a real code. Require the correct base $B$ using $D$ and test the offending tuple by replacing board quantification by section indices. Thus the small-family version of existence is $\Sigma^2_2$. Under CH the bound on both ordinals is $\omega_2$. This complexity calculation does not by itself yield $\Sigma^2_1$ absoluteness.

Given the real-classifier theorem, the small-family conclusion can be forced over ZFC. Take the full classifier extension containing the $\omega$-closed symmetric inner $S$ with all reals. In the full extension collapse the size of $B=\mathcal P(T)^S$ to $\omega_1$ by a countably closed forcing. No new countable sequences of ordinals or of old sets appear. The word spaces, $B$, the class $C(B)$ and all the tests are unchanged. The extension has CH. Both forcings can be taken below a sufficiently large inaccessible if one is available.

The question is whether CH and a measurable above a limit of Woodins suffice in the **original** universe. The all-ordinal certificate (earlier study outside this selection) gives a different, $\Sigma^2_1$, sufficient assertion for a same-real inner before adjoining all countable ordinal sequences. The additional transfer to $C(B)$ needs justification. A measurable cardinal above a limit of Woodins need not itself be a measurable Woodin.
