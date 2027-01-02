# One finite ZFC fragment for the strong coin-flipping axiom

29 December 2026. These are reductions from the real-classifier construction and its applications. The symbol $\Phi$ denotes the earlier prescribed-measure sentence. We consider the elementary version of strong coin flipping. No equivalence between the two is assumed.

## 1. The sentence

Put $T=2^\omega$ and $K=\mathcal P(T)$. For $Z\subseteq K$ write
$$
       \mathcal A_Z=(\omega,T,K;\ +,\cdot,\in_{01},\in_{12},Z).
$$
Here $\in_{01}$ reads digits of reals, and $\in_{12}$ reads membership in boards. $Z$ is a unary predicate on the last sort. Multiple predicates can be tagged into one. Fix a first-order specification of the full real-classifier symmetric system of *Fubini measures with autonomous completeness, mass transport, and the continuum partition principle*. Include the construction data, so that the specification need not choose a distinguished representative among isomorphic systems.

For a fixed theory $F$ in the language of set theory let $\mathrm{SCFA}(F)$ assert the following.

For every event $Z$ and every countable list of parameters in the three sorts, there exist a countable transitive set $P\models F$, a real-classifier system as computed in $P$, a filter $g$ generic over $P$ for its full forcing, an event $Z_0$ of the symmetric interpretation $D$, and an elementary embedding
$$
                   j:\mathcal A^{D}_{Z_0}\longrightarrow\mathcal A_Z
$$
whose range contains every listed parameter.

For a finite fragment, the three domains on the left are taken from the symmetric interpretation. They need not be powersets in the ambient universe. Below we ensure that the necessary set domains exist and coincide with the finite levels of the interpretation. An equivalent convention in sufficiently strong fragments is to use the explicit finite hierarchy of symmetric names in §2.

For finite $F$, and also for $F=\mathrm{ZFC}$ using its recursive axiom predicate, this is a single $\Pi^3_1$ sentence. A universal event variable supplies a candidate satisfaction relation for $\mathcal A_Z$, with Tarski clauses checked by lower quantifiers. ZF yields a unique correct one. Countably many lower-sort parameters, the countable ground and generic, the evaluated structure and the embedding are coded by boards. The well-foundedness of countable codes uses only reals. See the [detailed coding of presentations and plays](scfa-countable-elementary-presentations-and-the-oriented-game.md).

## 2. Why one finite fragment suffices

**Finite list theorem.** Fix a finite list of sentences $\Psi_j=\forall Z\,\theta_j(Z)$ in this hierarchy, allowing the matrix to use all lower sorts. Suppose ZFC proves that the indicated real-classifier systems exist and force each $\Psi_j$ in their symmetric interpretations. There is a single finite subtheory $F_0$ of ZFC such that
$$
 \mathrm{ZF}+\mathrm{SCFA}(F_0)\ \vdash\ \bigwedge_j\Psi_j .
$$
The same holds on enlarging $F_0$. Conversely ZFC proves that the same construction symmetrically forces $\mathrm{SCFA}(F)$ for each fixed finite fragment $F\supseteq F_0$.

**Proof of the implication.** First work in ZFC. Given the complete Boolean algebra $\mathbb B$, use the canonical names $N_0$ for the natural numbers. From a group-invariant set $N_i$ of hereditarily symmetric names take for $N_{i+1}$ all hereditarily symmetric names given by a table of Boolean coefficients on $N_i$. Take every such table, without selecting representatives. Allow coefficient zero or omit it consistently. There are just three successor steps, for reals, boards, and events. These four domains are sets and are invariant under the group.

If $\tau$ is any hereditarily symmetric name, its table on $N_i$ with coefficient $\|\sigma\in\tau\|$ at $\sigma\in N_i$ has at least the stabilizer of $\tau$, by equivariance. Its generic value is
$$
                       \tau^g\cap\{\sigma^g:\sigma\in N_i\}.
$$
This is true even with many names for one object. Induction therefore identifies the four domains exactly in a generic interpretation. The name assigning coefficient one everywhere gives the domain as a set in the interpretation. All of this needs only atomic Boolean truth and fixed finite rank operations on name sets.

Give the fixed matrices their Boolean values with quantifiers ranging over these sets of names. In particular a quantifier for a board uses $N_2$, and the predicate for an event uses a parameter in $N_3$. The following is one ordinary first-order theorem of ZFC by the hypothesis and the preceding calculation:
$$
   \text{for every indicated system, }\qquad
   (\forall \tau\in N_3)\quad
             \bigwedge_j\ \|\theta_j(\tau)\|=1.                 \tag{1}
$$
If using several predicates one just uses several event names. Negation and joins suffice. There is no class truth predicate in (1).

Take a proof of (1) in ZFC. Include in $F_0$ the axioms used in it and those used in the finite auxiliary proofs of the existence and defining recursions of the name sets, their invariance, atomic Boolean calculations, and the following genericity tests. For a join $b=\bigvee A$ use the dense set of positive conditions below $\neg b$ or below some member of $A$. Include the instances giving these dense sets for the atomic recursions, the finitely many subformulas and the usual filter tests. Existence of the relevant sets and their defining properties are fixed first-order assertions with universally quantified inputs. Thus this list also uses only finitely many axioms. Include the usual elementary base axioms for the finite codings.

Now in ZF let $Z$ be actual and take a witness to $\mathrm{SCFA}(F_0)$. For the joins computed in the transitive $P$, the dense sets just described ensure
$$
                b\in g\quad\Longleftrightarrow\quad A\cap g\ne\varnothing .
$$
This statement is about the join of each supplied family in $P$. It makes no completeness assumption on the external algebra. External induction on the well-founded names gives atomic truth, and finite induction on the formulas gives Boolean truth for the evaluated sorts. Hence the $Z_0$ of the witness satisfies every $\theta_j$ there, by (1) in $P$. Elementarity transfers each matrix to $Z$. This proves the implication without asking $D$ to satisfy all of ZF.

There is a precise specification of one fragment even without a numerical proof-length estimate. Fix ordinary effective codings for ZFC and proof checking. Combine (1) with the finitely many auxiliary assertions just described. Take the first proof of this conjunction, and take the initial segment of the ZFC enumeration through every axiom used in the proof and the base. Equivalently dovetail proof searches over increasing finite fragments. The metatheoretic hypothesis ensures termination. This prescription does not assert that the bound is optimal or that a particular small Lévy complexity suffices. Only ZFC axioms occur in the resulting fragment.

For the applications take the old $\Phi$, the mass-transport assertions about its specified probability, CPP, external Collection and the oriented game assertion. Use the [witness covering equivalence](proper-lift-collection-and-arity.md) for external Collection. For the almost-sure conclusions use the same verification record as in $\Phi$. These are finitely many fixed assertions. The inputs are the corresponding ZFC classifier proofs. This reduction is independent of any separate audit of those proofs.

## 3. Symmetric forceability over every choice ground

In an arbitrary ZFC ground $V$, let $G$ be full generic for the classifier, $U=V[G]$ and $S$ its symmetric model. We use the closure lemma in §7 of the construction manuscript:
$$
                      ({}^\omega S)^U\subseteq S.                 \tag{2}
$$
Indeed, mix symmetric names on countable deciding antichains for the entries and combine their supports, including the coefficients. The support bound for countably many such choices is still the permitted ground continuum.

Fix the finite fragment $F$ externally. By finite reflection choose a limit $\alpha$ so large that $P_*=V_\alpha^V$ satisfies $F$, contains the construction and $N_0,\ldots,N_3$, and correctly recognizes that particular system and the name sets. Include these fixed definitions with their parameters among the reflection requirements. Forcing over $P_*$ with $G$ gives the same numbers, reals, boards and events in the symmetric interpretation as in $S$. In fact the common names in the four sets suffice by §2. Hereditary symmetry of names in $P_*$ is absolute by induction, since the same group, action and filter are present. Genericity over $P_*$ follows because denseness in this set order is absolute.

Given $Z$ and the parameter list in $S$, work for a moment in $U$. Take a countable elementary hull in a sufficiently high set structure containing $P_*$, the system, $G$, the interpretations of the four sorts, $Z$, their relevant satisfaction data, and every listed entry. The collapse gives a countable transitive ground $P\models F$ with its generic, the evaluated domains and predicate. The inverse collapse restricted to the three sorts is the required elementary map, by relativization to the set structure with predicate. Its range contains the prescribed entries.

The collapse, system, generic and small structure have real codes in $S$. Their well-founded collapses agree. The list of images of the map is a countable sequence of members of $S$, so belongs to $S$ by (2). Truth in the common set structure with $Z$ is absolute. The witnesses therefore work inside $S$, proving $\mathrm{SCFA}(F)$.

Exactly the same proof gives $\mathrm{SCFA}(\mathrm{ZFC})$ when the ground has an inaccessible above the ranks of the system and these name sets, with the construction computed correctly there. For example, if the ground has unbounded inaccessibles, choose one above the complete construction, all the sets used in its set recursions and their witnesses. The diagram, Boolean operations, functions, powersets and satisfaction tests for the specified set-sized construction agree at that height.

## 4. Two different uses of finiteness

For any fixed finite $F$ as above, $\mathrm{ZF}+\mathrm{SCFA}(F)$ is equiconsistent with ZFC, using the symmetric construction in one direction and $L$ in the other. The fixed system also forces each standard instance of the scheme indexed by finite fragments. The same consistency argument works for the scheme by compactness.

The full ground version implies the existence of a countable transitive model of ZFC, even using the empty predicate. With the range clause, every real is in such a ground's full generic extension, itself a countable transitive model of ZFC, because the embedding fixes each real in its domain. In particular ZFC, if consistent, cannot prove symmetric forceability of the full version. The full generic extension would satisfy the arithmetic assertion $\operatorname{Con}(\mathrm{ZFC})$, and set forcing preserves arithmetic. Even the single internal assertion 'for every natural number $n$ there is such a presentation for the first $n$ ground axioms' implies $\operatorname{Con}(\mathrm{ZFC})$, since a proof of contradiction would use a bounded initial segment.

## 5. The two stronger settings

**Goldberg's canonical model.** Assume the ambient ZFC universe has a proper class of supercompact cardinals. Use the set-capture theorem and the simultaneous-transfer proposition of *The universal sentence in the set capture extension*. With the notation of that proposition, put $Z$ and the prescribed parameters in the countable list of elements of $V_{\omega+\omega}^{W}$ to be in the range. Restrict the resulting elementary embedding to the lower three definable sorts with the preimage of $Z$ as predicate. This gives the full ground version already. Equivalently apply §3 to the auxiliary symmetric classifier, then use agreement on $V_{\omega+\omega}$. In selecting the Boolean restriction one includes the new sentence in the symmetric target **before** taking the least successful cutoff. The argument from capture and generic invariance in the set-capture theorem then works unchanged. The full forcing can still be taken countably distributive, preserving the reals. This conclusion uses the cited canonical-model and set-capture results.

**The closed inner model.** Assume CH and a Ramsey limit of Woodin cardinals. The following explains precisely the change to the [ordinary Chang comparison argument](mitchell-transfer-combining-the-ordinary-comparison.md), using its classifier, real-capture and ordinary sharp inputs. This is a reduction to that argument, not a separate verification of the sharp construction.

1. Use the [real-capture theorem](indiscernibles-and-the-separate-towers.md) and its collapse to obtain the choice ground with CH and a proper class of Woodins and the final random array with all actual reals. Work at the inaccessible height $\Theta$ of §3 of the ordinary comparison, a Woodin there. Inaccessibles are unbounded below $\Theta$. The preparatory forcing in the [local choice argument](mitchell-transfer-a-local-choice-ground.md) has size below $\Theta$. Inaccessibles above its size remain inaccessible after the preparation. They remain so in each inner choice model $D_p$ used for an event table. A cofinal map or an injection from that cardinal into a smaller ordinal's powerset would persist in the outer choice universe. Thus within the common height each $D_p$ has inaccessibles as high as needed in §3 above.

2. In §§4–5 of the local choice argument lift the given predicate and candidate satisfaction record together to the full classifier in this $D_p$. Section 3 above applies there to the full ground axiom. The matrix of the new sentence, including verification of the record and existence of the small presentation, quantifies only over numbers, reals and boards. Equality of Boolean values for this matrix between the full and restricted label systems is exactly the formula comparison proved there. No comparison of the full domains of events and no uniform selection of grounds for all predicates are needed.

3. In the [lifted charts](mitchell-transfer-ordinary-lifts-and-the-padded-charts.md) and [real-coded diagram](mitchell-transfer-new-maps-by-bounded-comparison.md) substitute this one fixed sentence for $\Phi$. After the size reduction its domain and label indices can still be taken to be reals, with one set of reals coding the tables. Satisfaction of the fixed sentence is tested internally in each chart, so the overall existential diagram retains its $\Sigma^2_1$ complexity. The same final random-array argument and direct limit apply. Finally the [bounded-test argument](strong-coin-flipping-and-the-relative-chang-model.md) uses only downward transfer for a $\Pi^3_1$ sentence with unchanged reals and boards. It gives an inner model of ZF containing every ambient countable sequence of its elements and satisfying $\mathrm{SCFA}(\mathrm{ZFC})$.

Thus both stronger settings support the full presentation statement under the listed inputs. For a common target including arbitrary choice grounds one may instead use any fixed sufficiently large finite $F$, or the external scheme.

## References

* J. R. Shoenfield, [Unramified Forcing](https://diagonalargument.com/wp-content/uploads/2019/12/shoenfield_unramifiedforcing.pdf#page=10), p. 366, for the finite reflection convention.
* W. J. Mitchell, [The sharp for the Chang model is small](https://arxiv.org/abs/1705.00208), Theorem 1.5(2) and §3, for the ordinary sharp input. The local choice and diagram comparisons are additional arguments identified in §5.
