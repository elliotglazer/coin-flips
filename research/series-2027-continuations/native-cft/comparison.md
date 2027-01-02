# An internal comparison calculus

2 January 2027. Mathematical working note on coin-flipping theory. This gives the numerical presentation used in [Size](size.md) and [Rigidity](rigidity.md). The independent null-only presentation is in [Almost all](almost-all.md).

## 1. Syntax

Take ZF with Power Set removed and Separation and Replacement for the entire language. Collection can be added separately. For a set \(Y\) form
\[
            [X\subseteq Y:\phi]\ \preceq_Y\ [X\subseteq Y:\psi].
\]
This is a two-place binding operation on formulas, with its own bound variable in each argument. In displayed events all free parameters are retained. Matrices may themselves contain the binder. It means that the second event is at least as likely as the first. There is no sort of all events, and coding an event by an element of the universe is never required. Use extensionality for pointwise equivalent formulas on the board class and ordinary capture-free substitution. Interpret a scheme with parameters by its universal closure. A family of events is one formula with an extra index, possibly with set parameters.

Use the following version of the prognostic axioms on all sets.

* The order is a total preorder, the empty event is least, and the certain event is strictly above it.
* Cancel a common disjoint event in either direction.
* Translate boards by symmetric difference with any fixed subset, preserving comparisons with the original event.
* Pullback along an injection of sets of positions preserves and reflects comparisons, including injections between distinct boards. For a self-injection the event and its pullback are tied (spreadability).
* On \(Y\sqcup Z\), a null rectangle has a null factor. Null means tied with the empty event.
* If at each fixed \(z\subseteq Z\) the two \(Y\)-sections compare in a given direction, the events on \(Y\sqcup Z\) compare in that direction.

The last two are independence and conglomerability. The cross-board convention matters. Separate self-embedding axioms for different site sets do not specify how to read one experiment as a part of another.

Numerically, one can instead use fair Fubini probabilities for these definable events. A numerical expression is conveniently represented by its graph \(P_Y(\phi)=p\), with \(p\) an individual real (a cut in the rationals). Require total single-valuedness, normalization, nonnegativity, uniform countable additivity for disjoint definable sequences, translations, marginal coherence under injections and both orders of section integration for disjoint sums. Integrals of bounded definable functions may be defined by dyadic lower approximations. All real arithmetic here concerns individual cuts and set-indexed sequences of cuts. No set of all real numbers is used.

## 2. From dyadic comparisons to a probability

Pad the sites if necessary by countably many disjoint spare positions. Dyadic events \(D_r\) are initial segments of finite blocks of bit strings of size \(r2^n\). Use a common denominator when needed. All atoms on a given finite block are tied by translations. No atom is null by finite cancellation and nontriviality. Equal-size unions are tied, and the order between unequal sizes is strict. These statements are uniform in the internal integers by ordinary finite induction.

Set
\[
      p(E)=\sup\{r\in[0,1]\text{ dyadic}:D_r\preceq E\}.
\]
This is a cut by expanded Separation. Choices of positions and paddings agree by passing to a common disjoint enlargement, using marginal coherence and finite atom symmetry. Then \(p\) is monotone in the preorder, \(p(D_r)=r\), and translating or moving an event along an injection preserves \(p\). When \(r<p(E)\) the comparison \(D_r\prec E\) is strict, and similarly above.

Here is a way to add disjoint events without any continuity assumption on the preorder. For disjoint \(E,F\) use a spare bit \(b\) and
\[
       L=(E\wedge b=0)\vee(F\wedge b=1).
\]
At each fixed original board the bit section is tied with the section of \((E\vee F)\wedge b=0\). Thus the two events are tied by conglomerability. On fixing the spare bit instead, sandwich the two sections of \(L\) by dyadic events an arbitrarily small distance below and above their cuts, using the empty and full events at the endpoints. Conglomerability gives corresponding bounds for \(L\), whose comparison events have dyadic masses equal to half the sum of those of the two sections. Hence \(p(L)=(p(E)+p(F))/2\). The same computation for the tied event gives \(p(E\vee F)/2\). This proves finite additivity.

## 3. Countable additivity by the largest waiting time

Let \(H_n\uparrow 1\) be a definable exhaustion and \(s=\sup_n p(H_n)\). On \(k\ge2\) disjoint copies take \(D_i\) to be the first \(n\) with copy \(i\) in \(H_n\), and put
\[
                  L_i=\{D_i\le\max_{j\ne i}D_j\}.
\]
At each fixed choice of the other copies the section is one \(H_n\). By comparison with every dyadic cylinder of size above \(s\), conglomerability gives \(p(L_i)\le s\). At least \(k-1\) of these events always occur. Finite additivity on the cells of the incidence patterns gives
\[
                        k-1\le\sum_{i<k}p(L_i)\le ks .
\]
Consequently \(s=1\). All finite lists here can have internally finite length. The inequalities follow by expanded induction for this one formula with an integer argument. Appending the complement of the union to any increasing sequence gives continuity from below and hence countable additivity. This proof uses neither a numerical independence assumption nor a representation theorem about Borel events.

If \(p(E)=0\), let \(K\) be the event of at least one hit of \(E\) on countably many disjoint copies. It has \(p(K)=0\). Its even-row version \(K_0\) is tied to \(K\), so \(K\setminus K_0\) is qualitatively null by cancellation. The rectangle formed by a hit on odd rows and no hit on even rows lies in this difference. The latter factor has cut 1, hence is qualitatively nonnull. Weak independence makes the odd-row hit null. Thus \(E\) is qualitatively null by using one row. The converse follows from monotonicity of \(p\). This identifies the null ideals.

## 4. Sections and comparisons at ties

An event supported on a dyadic cylinder in the first variable and an arbitrary event \(B\) in the second, of the form \(D_r\times B\), has mass \(r p(B)\) by partitioning into translates on the finite block. For any \(D(x,y)\) sandwich its sections by the neighboring dyadic cut bounds as in §2, using the next points on either side in case a section mass is a grid point. Conglomerability and the rectangle computation bound \(p(D)\) by the integrals of the two corresponding simple functions of \(y\).
 Let the mesh tend to zero and interchange the roles to obtain both Fubini identities.

There remains a genuine equality issue. Equal real cuts alone do not rule out strict refinement by the preorder. Use the finite matching argument of Paper II, *A finite matching relative to invariant sets*, in its application to rows. The argument has the following scheme-level implementation.

* For the given pair \(E,F\) use the countable group \(\Gamma\) of that argument and the board on \(\Gamma\times Y\). The two-bit labels of the rows have the independent finite distributions by the just-proved section identities. If the label is constant almost surely, equal cuts give a tie by absorption of the null difference. Otherwise the sequence of labels separates all translates almost surely by testing countably many disjoint pairs for each nonidentity shift.
* The explicit averaging operator \(J\) in the finite matching proof acts on **given** bounded definable functions. Each finite iterate is a sum over a finite list of group words. Its pointwise limit with a default exists off a null event by the geometric \(L^2\) estimates there. Defining the exceptional orbit saturation requires only quantification over the enumerated group. The estimates use finite linear algebra, integration of definable functions and countable additivity for supplied sequences. Conditional inequalities are tested on the particular definable invariant events of failure. No set of all functions or conditional expectations is needed.
* The two identity-row events have equal constant conditional masses. Indeed the averages on distinct positive powers of the infinite-order group element converge in mean square to their respective cuts by the finite independent distributions. Their integrals on an invariant test are unchanged. The marker bisections and the matching use only definable tests. For each input the orbit is a set by Replacement. Perform the prescribed path updates on this orbit by set recursion, with the same finite word ordering and marker comparisons at every point. The rule is intrinsic to the orbit, so these local computations agree. Each class of points matched by a particular one of the finitely many group elements is then a formula. The bound on the unmatched part is numerical nullity, already equivalent to qualitative nullity.
* The bisection, two padded matches, cancellation and finite pasting of Paper II thus give a tie of the two events on the identity row. To see finite pasting directly, for \(A\preceq B,\ C\preceq D\) with \(A,C\) disjoint and \(B,D\) disjoint use
\[
 A\cup(C\setminus B)\preceq B\cup C\preceq (B\setminus C)\cup D
\]
and add \(B\cap C\) to both ends. Pull the tie back by comparison reflection for the injection of that row.

Consequently \(E\preceq F\) if and only if \(p(E)\le p(F)\). This last equality-of-cuts step uses the indicated finite matching result, whereas existence of a countably additive law, identification of null events and the section identities use only §§1–3 and the first paragraph of §4.

## 5. Eliminating the operators

The converse construction compares the given real probabilities. The axioms follow immediately from finite additivity, symmetries and the section identities. The probabilities of dyadic cylinders have their specified sizes, so forming the cuts returns exactly those probabilities. One translates any nested formula from its innermost occurrences outwards. Formula-wise extensionality and the preceding equivalences show both round trips preserve truth. This is mutual definition by syntactic translation, with no new quantification over formulas.

One can also recover the number from nullity alone. On \(\omega\times Y\), almost surely the average of the first \(n\) truth values tends to \(p(E)\) by the usual finite-variance estimate at square lengths and interpolation. A unique such real therefore defines \(p(E)\). The converse problem of starting only with qualitative null axioms is handled separately.
