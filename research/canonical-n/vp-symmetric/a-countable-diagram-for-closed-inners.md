# A countable diagram sufficient for an actual closed inner

29 December 2026. This note separates the descent problem from the problem of producing indiscernibles. The diagram lemma is in ZFC. In particular its proof uses no iterability or forcing absoluteness. See [the reduction to the relative Chang model](strong-coin-flipping-and-the-relative-chang-model.md) and the ambient cone (earlier study outside this selection).

Let $T=2^\omega$, $\mathfrak c=|T|$, and let $\Phi$ be a fixed sentence on numbers, reals, boards and events, universal in the event variables with no further event quantifiers. The intended example is SCFA. We give a $\Sigma^2_1$ sufficient condition for an $\omega$-closed inner ZF model satisfying $\Phi$.

The useful simplification is that **the direct limit only has to reach $\mathfrak c^+$**. There is no need to show that a proper class relation with countably supported terms is set-like.

## The indices

Call a subset $s$ of $\mathfrak c^+$ suitable for this note if it is countable, closed, contains $0$, contains the immediate predecessor of every successor it contains, and for every $\xi\in s$ of countable infinite cofinality has $s\cap\xi$ cofinal in $\xi$. These are the suitable indices of [Mitchell, Definition 1.1](https://arxiv.org/pdf/1705.00208#page=3) with the initial index included. Any countable subset extends to one. Close under predecessors and add cofinal sequences at points of countable cofinality, iterating for $\omega$ stages. Taking the topological closure then adds only limit points approached from below, again a countable set. These indices are therefore countably directed by inclusion.

The shape of $s$ is its wellorder with the gaps marked. At an immediate successor position one has either a genuine successor step or a jump to an ordinal of uncountable cofinality. At nonzero limit positions the entry is the supremum of the earlier entries. Thus the shapes are countable successor order types with some successor positions marked as jumps. Every shape is realized below $\mathfrak c^+$ by using addition of $\omega_1$ at a jump. The maps between shapes are increasing injections preserving $0$, continuous at limit positions, sending actual successor steps to actual successor steps and marked points to marked points. They are exactly the maps induced by inclusions between suitable sets. Indeed inside any realization of the target shape, the specified image is suitable.

Set
$$
 \widehat s=\bigcup_{\xi\in s}[\xi,\xi+\omega),\qquad
 s^+=\operatorname{cl}(\widehat s).
$$
Here $s^+$ is suitable, and the map $s\to s^+$ depends only on shape. One appends a countable tail with its limit just before each jump and at the end. The set $\widehat s$ itself is limit suitable in the terminology of Mitchell, Definition 3.12. Its gaps start at the omitted limits of these tails. An inclusion $s\subseteq t$ gives an inclusion $\widehat s\subseteq\widehat t$ determined by the original inclusion of shapes, by sending $\xi+n$ to the corresponding image plus $n$.

## The certificate

Use one countable-language diagram indexed by all the shapes and maps above. The following are its requirements.

* For each shape $s$ there is a well-founded model $U_s$ of $\mathsf{ZF}+\Phi$ on a subset of the reals. Each node of the shape labels an ordinal of $U_s$, strictly increasingly.
* Each map of shapes has an elementary embedding of the corresponding models, preserving the indicated labels. These embeddings respect identities and composition.
* At each object the entire internal board sort is enumerated, with repetitions permitted, by the same set of labels $z\in T$. Every embedding preserves these labels. They are external labels, with no requirement that the enumeration be available internally.
* For the canonical enlargement $s\to s^+$, every countable list of ordinals of $U_s$, and every countable list of boards of $U_s$, is represented after applying the map by an internal $\omega$-sequence in $U_{s^+}$.

Use actual countable presentations on subsets of $\omega$ for the shapes. Isomorphic copies can be included with their maps. All shapes, maps, finite tuples, and countable sequences of labels in the models are real-coded. The validity of the shape conditions, including wellordering, uses only real and integer quantifiers. Include the satisfaction tables and impose their compositional equations, including witnesses in the specified domains. Quantify over integer axiom numbers for the schemes. Ill-foundedness would be witnessed by a real coding a descending sequence. The entire certificate therefore says $\exists D\subseteq T\ \psi(D)$, with only real and integer quantification in $\psi$. The information in $D$ is allowed to be arbitrary. No definable choice of representatives in the structures is required.

## Decoding

Form the direct limit over the actual suitable subsets of $\mathfrak c^+$, taking one coded copy of each occurrence and using the given maps. This is a set. By directedness and elementarity it satisfies $\mathsf{ZF}+\Phi$, with each structure elementary in the limit. It is well-founded. A descending sequence would have representatives in countably many structures, hence in a common structure, contradicting well-foundedness there. Write $Y$ for its transitive collapse.

The ordinal labels give a strictly increasing map of $\mathfrak c^+$ into $\mathrm{Ord}\cap Y$ because any two positions occur together. Every ambient countable sequence of ordinals of $Y$, and likewise of boards of $Y$, belongs to $Y$. First represent its entries together in some $U_s$, then use the condition on $s^+$ and the fact that the limit map fixes each natural number. In particular $Y$ contains all reals. The external board enumeration implies
$$
       B=\mathcal P(T)^Y,\qquad |B|\leq\mathfrak c.
$$
Indeed all the labels already occur in the initial one-point shape. This $B$ contains the singleton boards and is closed under tagging countable lists. Each list of boards belongs to $Y$ and the tagging operation is absolute.

By the bounded-test calculation, every board and every event on $B$ appearing in $C(B)$ occurs at some $L_\beta(B,{}^\omega\alpha)$ with $\alpha,\beta<\mathfrak c^+$. These levels are correctly computed in $Y$, since $Y$ reaches all such ordinals, has the full word spaces, and is transitive. Thus $C(B)$ and $Y$ have exactly the same boards and every event tested in $C(B)$ belongs to $Y$. Universality gives $C(B)\models\Phi$. This is the required $\omega$-closed inner model.

It is essential that the labelling of boards be uniform. Enumerations at individual stages with no preservation requirement need not bound the size of the final board family.

## A way of supplying the diagrams

Here is the precise extra input that would suffice in an auxiliary extension. Suppose $C(B)\models\Phi$ with the full list of its boards $B$ of size at most $\mathfrak c$, and that there are Chang fragments as in [Mitchell, Lemma 3.13](https://arxiv.org/pdf/1705.00208#page=15) **over the fixed base** $\mathrm{tc}(\{B\})$. Only the case with the initial critical point included is needed.

More explicitly take, for an index set $s$, the fragment on the critical points indexed by $\widehat s$. Assume that these fragments have elementary term evaluations in $C(B)$ fixing the whole base. Assume the usual representation of their ordinal parts by the finite-generator terms of a single model of size $\mathfrak c$, and the rule for admitting ordinal words on closed suitable subindices in Definition 3.12. The structure and the maps on such terms must depend only on the indicated shapes and inclusions, as in the ordinary iteration construction. These are hypotheses of this application.

Use those fragments as $U_s$. Their sizes are at most $\mathfrak c$ by the term presentation, since $\mathfrak c^\omega=\mathfrak c$. The models may equally be coded by the term presentations modulo equality. The increasing distinguished ordinals are the critical points at the original indices $s$. Inclusion of supports is elementary by the common evaluation, and the description by terms gives functoriality. Fix an external labelling of all boards once. A countable list of ordinals from a fragment uses countably many generators on $\widehat s$. They are all admitted together in the fragment for $s^+$, since $s^+$ is a closed suitable subset of $\widehat{s^+}$. For board lists one uses the fact that a tagged list is itself a board in the fixed base, so its decoding belongs to every fragment. This gives the certificate.

## Consequences and remaining inputs

In the comparison with the $N$ argument, if such diagrams exist after the ambient strategic forcing and a further countably closed collapse of the board family, CH brings the certificate back by the dense-requirements lemma. More generally, if a CH extension by small forcing supplies them, one can use [Woodin–Steel $\Sigma^2_1$ absoluteness](https://www.saattrupdan.com/notes/sigma2_1-absoluteness.pdf#page=3) with a measurable Woodin above that forcing.

There are two distinct issues. The use of the Chang fragments over a specified board family needs a proof of the fixed-base version, or an independent source of the diagram. The published statement about the ordinary Chang model alone does not assert that version. Also a measurable above a limit of Woodins is a different assumption from a measurable Woodin. The sufficiency argument above makes neither substitution.
