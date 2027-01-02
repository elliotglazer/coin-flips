# Audit of set capture and the probability application

The comparison and coding theorems for the canonical model are inputs.
Conditional on those inputs, the set capture argument gives the
no-new-reals conclusion as stated. The passage from the symmetric
probability model to the forcing assertion uses only its low rank,
closure under short sequences and the inclusion of the canonical
model of the **full** probability extension. I found no failed
mathematical implication in this passage or in the parts of the
probability argument examined below.

One sentence in the short-sequence calculation needs its support
qualification. There is also a point where the canonical-model
comparison proof uses the usual convention of taking elementary
substructures in an expanded language. Both are discussed below.
The game and the failure of small violations of choice were
rechecked by their contributor. They did not receive an independent
second reading in this audit.

## 1. Sources and scope

The references are to the following source versions. A line range
in this note is inclusive. The numbers for lemmas and equations
are the printed numbers in those versions.

| Source | SHA-256 |
| --- | --- |
| Set capture, SC | `CF2C06B2D4160DC7C1328063D52F5F40D0BA2BDE7D4CE8DD4A953ECA4638E4AD` |
| Fubini consistency, F | `7EE50CE3AA52E3A9ADAE1333E63DC67458CEE44761330063B1AF56528BC271CC` |
| Random support, R | `6821E5FAB4D95139FB97F212554E94E4EF7881B5F640AD6BA98197E6B58E2ED5` |
| Canonical games, CG | `16638791B518CD1F8382215BBDC9FF04B0EA6C7E0E6066CA37BC94A85AA2A122` |
| A canonical model of set theory, G, text extraction of the December 24 manuscript | `45B85FE97FB0CB6E8852FA94FE3960D24475BE885AA9BC749A85D53F79B67242` |

In F the required assertions are Theorem 4, §9 (the paragraphs
on closure under short sequences and the exact dependent-choice
bound, including equation (7)), and the proofs through the section
on counting finite edits. These are lines 379–1120, together with
the measure convention and conversion at lines 72–88. The later
Lemma 14 concerns the hereditary structure and is unnecessary here.
In R the relevant assertions are Lemma 2.1, Theorem 2.2 and
Corollary 2.3, lines 58–114. The subsequent inverse forcing and
class construction are unused.

This is a proof audit of the indicated arguments, not a formal
verification of F or of G. In particular it does not rederive the
stationary tower comparison, genericity of Poveda's filter, or
the sealing theorems in G. The argument for SC's probability
application also does not require the general symmetric intermediate
model theorem quoted in its corollary on arbitrary parameters.

## 2. Why the old probability construction supplies the right model

Let \(V_0\) be the choice ground after the optional countably
closed collapse to CH. In this section use F's notation
\(\kappa=2^{\aleph_0}\) in \(V_0\), and
\(\delta=(\kappa^+)^{V_0}\). Write \(U\) for the full extension
and \(S\) for the symmetric interpretation. The three facts to
check are

\[
 \begin{split}
  &U\text{ is an ordinary product probability extension},\\
  &\mathbb R^U=\mathbb R^S,\qquad
    ({}^\eta S)^U\subseteq S\quad(\eta<\delta),\\
  &S\models\Phi\ \land\ h(\mathbb R)=\Theta=\delta .
 \end{split}
\]

### 2.1. Physical product and the support bound

F, Lemmas 1–4, separates a fixed product of bit positions from
the names for the random functions. The indexing of the fresh
bits at a service is allowed to depend on the request history.
For a physical history of size \(\nu\), the cardinal of its real
set is forced to be \(\nu^{\aleph_0}\), using countable codes for
the upper bound and the tuple of disjoint streams for the lower
bound. The forcing is ccc. In the first bank a spare diffuse
stream avoids each of the listed deletions in its first projection.
The reason is exchangeability of infinitely many such streams
while fixing the parameters of that individual entry. Every
individual equality has Boolean value zero. Their Boolean join
is therefore zero even for an uncountable list. At a later cut,
either every countable support occurs in an earlier comparable
request rectangle, or interleaving a diffuse stream from every
cell of a witnessing countable support gives a real outside
each such earlier real set. Pairing it with the other current
reals supplies a full bank of binary requests. The old deletion
list was already present at the first service.

Consequently a bank has either zero slots or the full indicated
ground cardinal of slots, and the criterion uses the ground sets
of physical positions. Conditional bijections of the slots do
not change the product law. They are decided before their fresh
bits. The inverse indexing recovers every physical bit from
the history and the replies. There is no unused random remainder
that would require a separate support argument.

In the two-axis verification, the subtraction of earlier requests
uses the request sets, including when one coordinate of the two
cuts agrees. It need not use the bits answering those requests.
For incomparable occurrences the common-representative lemma
is applied to the memory after the other tapes have been made
raw. An agreement at the two occurrences already has, piecewise,
a representative at the meet rectangle. The exchangeability
argument for copies of one argument in the shared array gives
a join of witnesses. It makes no global choice of a representative
for each class. The strip readings therefore count each request
exactly once. This is the part of the proof needed to allow
changes of the timing of fresh sample tags.

F, Lemmas 5–7, concerns the relation between the external
automorphisms of this product and the group defining \(S\).
For the reclassification of a small experiment one needs spare
positions for each service and for the protected diagram.
It would be incorrect to require them beyond the union of all
the individual parameters at the end of the closure construction.
The version of Lemma 6 at lines 585–657 makes the per-service
requirement explicit. The early history uses only the memory of
the service in question. The union of all the early parameters
may exhaust the early array. Replacing that history by raw bits
uses the small list of its real names. A class ceases to be a
fresh request precisely on the join of the pieces where it has
one of these old names as a representative. Thus the restoration
of its old answer is compatible with piecewise equality. Exact
supply of types after reclassification is used on memories
containing the whole early diagram, as required in the argument
with two extra branches. Forgetting tags cannot be treated as
discarding their tapes.

The strong support argument uses a closure construction of
length \(\omega_1\), with at most \(\kappa\) terms and declared
parameters at each stage. A countable term of the final diagram
appears at a bounded stage. An individual new declaration is
followed by a supply of \(\kappa\) additional raw positions
beyond its own parameters. Invariance under the smaller group
can therefore be transferred to the full stabilizer separately
on each argument and its coefficient. In particular this applies
to constant tables. The full stabilizer need not preserve
arbitrary high-rank symmetric names.

### 2.2. Short sequences, choice and the exact ordinal

The filter in F §9 is closed under intersections of at most
\(\kappa\) members by taking unions of the supports and closing
under the small memories. A Boolean value has a countable term.
Thus the canonical Boolean name for a real is hereditarily
symmetric. This proves equality of the real sets.

For an \(\eta\)-sequence in \(U\) of elements of \(S\), for each
index use a maximal antichain of conditions witnessing equality
with hereditarily symmetric names, on the part where such equality
is possible. The names can be taken from a set by taking the
least possible witness ranks for the pairs of indices and
conditions and using Collection in \(V_0\). The antichains
are countable. If \(\eta<\delta\), there are at most
\(\kappa\) names and conditions in the resulting family. Their
joint support suffices for the mixed sequence. This uses the ccc
and the support bound in the choice ground. It does not require
any enumeration of the original names in \(S\). A serial rule
can then be followed in \(U\) by recursion, since each earlier
history is in \(S\), and the resulting sequence is in \(S\) too.

In the proof at lines 694–717 of F the sentence excluding such
an injection even in the full extension must retain the qualifier
that the injection is represented by the single supported table.
The full extension has many injections of \(\delta\) into its
reals, for instance by the independent physical streams. For a
putative injection in \(S\) one condition and one small support
suffice for the whole list. Strong support on constant truth
tables puts all the output coefficients in a single algebra
\(F_D(A_0)\) generated by at most \(\kappa\) raw positions and
tags. That algebra has at most \(\kappa\) real names, since
\(\kappa^\omega=\kappa\). The ccc in \(V_0\) therefore excludes
the injection with that support. Smaller ordinals inject by
ground maps. The argument for CPP gives
\(h(\mathbb R)=\Theta=\delta\) in \(S\). In a CH ground,
\(\delta=\omega_2^{V_0}=\omega_2^U=\omega_2^S\). The last
equality follows from the old witnesses for smaller ordinal
cardinalities and the preservation of \(\delta\) by the ccc.
This calculation uses CH alone and applies without passing
to the constructible universe.

### 2.3. The measure assertions

The following are the main checks on the dependencies of
\(\Phi\) in F.

* **Classification.** A supported equivalence relation has a
  comparison table on all real names, since \(S,U\) have the
  same reals. Lemma 7, followed by forgetting to the small
  diagram, makes this the lift of a table on the canonical
  small node. The exact supply on that memory provides an
  auxiliary tag with the required comparison. Its real labels
  are distinct for distinct classes by the independent streams
  and the freshness calculation. Its graph is symmetric. This
  gives a classifier without selecting a point in every class.

* **Total measure and Fubini.** A sequence of distinct fresh
  fields gives exchangeable indicators. Their means have a
  common \(L^2\) limit, with squared error bounded by \(1/n\)
  at length \(n\). Squares and interpolation give almost sure
  convergence. A common fresh sequence compares equal names
  on any Boolean piece. Equivariance of the resulting measure
  name uses that each group member moves only a small set of
  distinguished fields. Countable additivity follows by
  comparing the nonnegative deficit against the probability
  of a single fresh field. The localized identity at F
  lines 759–769 is stronger than equality of unconditional
  expectations. It tests against every Boolean condition by
  first including its support. The same convention is needed
  in the later transport argument. Separate exchangeability
  bounds the exceptional pairs in the diagonal versus rectangle
  mean-square calculation by \(1/n+1/k\). The section functions
  are approximated by the supported dyadic simple functions.
  This gives both integral orders. The permutation invariance
  obtained in this argument suffices for arbitrary coordinate
  injections by the balanced marginal and Cantor–Bernstein
  argument at F lines 81–88.

* **Autonomous completeness.** A possible witness to a hit of
  some bad block can be moved into the node with that single
  fresh field, using the real-argument table of the hit. The
  switch uses the Boolean that a representative is new at
  the corresponding cut. This Boolean is available at that
  cut even if the hit itself is not. The second field is
  delayed until the cut. The swap is between fresh bits,
  fixes the representative and the data, and contradicts
  the fresh avoidance of that particular null event. This
  avoids assuming that the arbitrary family of events is
  a table on real arguments for the full stabilizer.

* **Simultaneous block operation.** Lemma 9 obtains an
  involution on the one-field algebra by substituting the
  field in terms and using preservation of its measure.
  Applying it to symmetric differences ensures that the
  action on Boolean coefficients is well defined. A label
  \(v_i\) may use the other fields but must be present in
  the earlier layer. Lemma 10 builds the common transformation
  by extending \(s_i^{-1}\theta\) purely on one interval and
  composing back with \(s_i\). It does not assert that
  infinitely many prescribed involutions can simply be
  composed. At a limit the previously served domain is a
  union of the earlier domains. Additional requests may
  occur on the completed algebra. The background closure
  and subsequent service intervals in Lemma 13 address this.

  In Lemma 11 the countable support of a term bounds its set
  of layers strictly below \(\omega_1\). This justifies the
  enumeration of all the rows even though the vertical
  milestones need not be cofinal in the terminal horizon.
  Mere equality of the original row graphs would not imply
  equality of their transformed tables. Lemma 12 supplies
  the needed extra step by switching the row with a field
  beginning at the first horizontal occurrence of its label,
  then using the second presentation with the additional
  field delayed beyond a complete matrix cut. In that
  presentation the matrix prefix is a raw subarray for the
  separated field and the original background. Table
  locality now compares the two readings. The old label
  belongs to the earlier request history, so the delayed
  schedule has not changed it. In the involution check in
  Lemma 13 the permutation of the indices is a name. The
  transpositions can be mixed on its deciding pieces because
  they fix the lower node pointwise. The square is checked
  on transported pieces, not by treating this permutation
  as a fixed permutation of ground ordinals. The final lift
  uses the supported matrix formula and its inverse, without
  requiring the intermediate large families of maps to lie
  in the symmetric group.

* **Finite edits.** A displacement depending on the field
  cannot be treated as a fixed translation. The switch for
  one address first finds the cut where its representative
  becomes available. Its deciding Boolean concerns freshness,
  not the final event. Composition uses the inverse image
  of the next address. For a partial injection the reversed
  pieces are disjoint by injectivity together with invariance
  of the substituted events. The restricted argument at each
  Boolean condition yields equality of the two internal
  measures. For an arbitrary relation one uses all finite
  degree thresholds. Countably many pieces suffice by the
  ccc, and their associated partial injections have a common
  small support avoiding the tested field. Disjointifying
  the graphs and transposing proves equality of the extended
  integrals, including infinite sections. Substitution of
  \(H(x)\) on the left gives the full autonomous version.
  All these assertions use the original frequency measure.

## 3. Containment in the symmetric probability model

R §2 is essential here. Merely containing all reals or all
individual countable ordinal sequences would not give
\(N^U\subseteq S\).

For the use of R Lemma 2.1 let \(P\) be countably closed in
the CH ground and of size at most \(\aleph_1\). After the ccc
forcing any dense open subset of \(P\) contains an old dense
open subset. Starting below a fixed old condition, build a
descending sequence deciding membership on disjoint Boolean
pieces, taking a lower bound at countable limits. A new piece
can always be added until the pieces are maximal. By the ccc
this occurs at a countable stage. The last lower bound is
forced into the open set by the top. Taking all such old
conditions gives the desired refinement. A countable family
of old refinements is covered by a countable ground family
by the ccc, which gives countable distributivity.

For properness take countable elementary structures containing
the old enumeration of \(P\) and the collection of its old
dense open sets. Their intersections with \(P\) are old,
because the intersections with \(\omega_1\) are initial
segments and the enumeration is old. For every dense set in
a structure one can use its downward closure and then an old
dense open refinement in the structure. The traces of these
refinements are old dense subsets of the intersection with
\(P\). Cover them in the choice ground by a countable family
and discard the nondense members. A decreasing chain in the
intersection through this family has an old lower bound, a
master condition. The argument uses the cardinality bound on
\(P\), which is why the auxiliary CH step matters.

For R Theorem 2.2 use the old order of countable partial
bijections of \(\aleph_1\) chosen bit positions. If the union
of essential supports of the coefficient table were uncountable,
choose those positions from the union. The order has size
\(\aleph_1\) by CH and in its extension the old product
algebra still contains all countable Baire codes on the same
bit positions. The new permutation acts on this algebra.
For mutually generic permutation and probability outcomes
\(\pi,g\), the pair \(\pi,\pi^{-1}g\) is also generic. After
either probability forcing the old permutation forcing is
proper and countably distributive as proved above. Apply G
Theorem 2.19 at a supercompact above the ranks of these
forcings, available after either set forcing. The ordinal
set read at \(\pi^{-1}g\), when forced canonical, already
belongs to \(V_0[g]\).

In \(V_0[\pi]\) choose a maximal probability antichain
selecting old coefficient tables for this interpretation
by \(g\). Both the antichain and the selected list are old
by the ccc and countable closure of the permutation forcing
over \(V_0\). Mixing gives a single old table for the
permuted coefficients. Some countable partial bijection
therefore decides the entire table. Precomposing by a
transposition off the domain of this condition exchanging an
essential coordinate for a coefficient with a coordinate
outside its countable support contradicts that decision.
Hence all coefficients have one countable support. The
essential-coordinate test is valid because finite Walsh
characters on a countable product span \(L^2\).

Finally R Corollary 2.3 places the entire canonical construction
in \(S\). One old countable set of physical bits suffices to
read each canonical ordinal set. For the collection of all
such sets on an ordinal use the name of all countably
supported coefficient tables with their Boolean values of
canonicity. Any probability automorphism takes a countably
generated algebra into one on a countable set of physical
bits, by taking the union of supports of the images of its
generators. Thus this collection is invariant. For a uniformly
specified set with already symmetric members, use the least
possible ranks of symmetric representatives on the Boolean
conditions of equality with its immediate subnames. Collection
in the choice ground supplies a bound. Use all hereditarily
symmetric names up to that bound with their membership
coefficients. The subgroup fixing the defining parameters
now preserves this name. This works for the restricted club
predicate at a stage using its ambient definition, without
assuming it was calculated by the same club filter in \(S\).
Induction through the canonical stages gives
\(K'=N^U\subseteq S\). The superscript is crucial.


## 4. Capture and the fixed ground

The relevant parts of SC use G Theorems 2.3, 2.6–2.7,
2.19, 2.26–2.27, 3.1 and 3.4, Lemma 2.25, and
CG Theorem 1.2 and Lemma 14.2. The main checks are these.

1. In the comparison of ordinal lists, \(\tau\) itself
   is supercompact. G Lemma 2.25 therefore gives precisely
   the required small forcing for the bounded nice name of
   an input in the tower extension. There is no restriction
   on the rank of the expression tested. Its evaluation is
   absolute in the smaller model containing it and the input.
   The comparison applies to the whole lifted list, including
   indices outside the pointwise image. The two linked
   quotient generics are taken after moving one projected
   condition by a collapse automorphism. Agreement of the
   answer set on these links gives canonicity of an ordinal
   code. No analogous assertion for a nonwellorderable
   list is needed.

2. In the clipping lemma the hulls contain each small collapse
   condition and nice name individually. A true disjunction
   has some particular true child, witnessed by one condition
   in the actual generic for that same name. Elementarity
   produces a retained child for the same condition. Across
   the list of collapsed expressions the equations identify
   the values of all repeated nodes. A disjunction assigned
   false then has all its full children false, since each
   eventually occurs in a later hull. Truth of the initial
   requirement implies truth of the full graph at arbitrary
   new inputs, without assuming further agreement of the hulls
   with those inputs.

3. In the game, the local labels and all the dense open sets
   of the local HOD are countable in \(K\). A fixed code
   for the old set of streams ensures a local generic reads a
   member of that set, without demanding a member of the
   individual countable trace. For the simultaneous numbering
   choose an ordinal decided as the local count by some
   tower condition, then apply the club dichotomy to this
   fixed ordinal test. To recover a stream from a strategy
   choose consistent representatives of its replies in \(V\),
   and diagonally intersect the clubs for all finite lists.
   One trace suffices to meet all the local dense open sets.
   This argument is used only in \(V\). The direction required
   in arbitrary set extensions starts with an old stream and
   uses just finite moves and old verdicts. It does not
   extend the measure to new sets of traces.

4. In the dictionary each fixed column has an old ordinal
   table of equivalences under the small collapse. The
   simultaneous row equivalence is another old ordinal
   table because its test is one disjunction over all the
   letters. No collection in \(K\) of all the individual
   column tables is assumed. The ambient club argument bounds
   distinct rows and then distinct child sets. Taking
   representatives in rank-first order permits a recursion
   through all children without a choice of presentations.
   The final equations imply equality with the original
   unshortened expression on any input satisfying them.

5. The order of realizable lists needs no internal satisfaction
   predicate for arbitrary set forcing extensions. Collapsing
   the fixed syntax to countable size gives the same test by
   a tree of finite approximations. A wellfounded rank in
   the smaller extension excludes a branch in the larger
   one. For a dense set missed at a ground input the dictionary
   and game supply an expression false there and true at
   every realization of a dense member. Clipping its negation
   supplies the contradictory condition in the order. This
   verifies the direction of the implication used in the
   genericity proof.

### 4.1. Input details

In G Theorem 2.3 the set \(M_v\) of ground objects forced
by \(v\) into a countable elementary structure is used as an
elementary structure in the ground. One should take the
countable structures closed under the fixed ground Skolem
functions. For the identity expressing the evaluated
structure as the union of the \(M_v[H]\), one can include
a function assigning a ground name to each object in the
collapse extension under consideration. These are routine
club requirements in an expanded structure, or may be imposed
by moving to a larger ambient rank. This observation does
not replace the simultaneous master-condition argument of
G Lemma 2.5, which remains an input here.

For the last step of CG Lemma 14.2 one can give the trace
argument for G Proposition 3.5 directly. Let \(\mathcal U\)
be the old set of countably complete laws on a nonempty
ordinal \(\eta\), and take the old trace measure on
\(Z=C_\eta\sqcup\mathcal U\). For a trace \(a\) suppose
some principal pattern on the cuts of \(a\) is not
represented by a law in \(a\). If this held on a measure-one
set, choose the least such ordinal \(\alpha(a)\) there,
with a fixed default elsewhere. This is an old function.
Pushing forward the old measure gives \(U_*\in\mathcal U\).
For every fixed cut \(x\in C_\eta\), the assertion
\[
             \alpha(a)\in x\quad\Longleftrightarrow\quad x\in U_*
\]
holds on an ambient club by definition. Diagonal
intersection makes this simultaneous for all cuts of the
trace on a club. Fineness also puts \(U_*\) in the trace.
This contradicts the missing pattern. Now an externally
countably complete law on the old cuts agrees with a
principal pattern on each countable trace, by intersecting
the countably many required sets and complements. On the
club just obtained it is therefore represented by some
member of \(a\cap\mathcal U\). Pressing down in \(V\) gives
a fixed such law on a stationary set of traces. Fineness
then gives equality on every cut. This supplies exactly
the law-membership assertion used for the projections from
the auxiliary strongly compact measure in CG.

## 5. From the generated model to the no-new-reals assertion

Choose \(\zeta>\delta\) supercompact in \(U\) and
\(\gamma=(\zeta^+)^U\). Put \(B=V_\gamma^S\) and
\(W=K'(B)\). The containment above gives
\(K'\subseteq W\subseteq S\), so \(V_\gamma^W=B\).
This rank agreement includes all sets needed to state the
measure identities. An arbitrarily high index for a family
of events poses no problem. A family from \(W\) is still
a family in \(S\), and the supports, nullity tests and
union are unchanged.

For a sequence of length \(\eta<\delta\) in \(U\) of
members of \(K'\), take a rank \(Y\) of \(K'\) containing
its range. By CG Lemma 14.2 an ambient hull of size
\(\zeta\) containing the range pointwise has old intersection
\(Z\) with \(Y\). The collapse of the induced membership
on \(Z\) belongs to \(K'\) and has rank below \(\gamma\).
The collapsed sequence lies in \(B\) by the closure of \(S\)
and ambient regularity of \(\gamma\). The old inverse map
recovers the original sequence. For a sequence of elements
of \(W\), a single bounded stage of the constructible
presentation suffices. Finite definition trees use finite
tuples from \(B\) together with ground and ordinal data.
The sequence of the first kind lies in \(B\), the sequence
of the second kind is covered by the preceding argument.
This gives the claimed closure of \(W\) and
\(\mathsf{DC}_{<\delta}\) there. For countable sequences
of elements of \(K'\), the stronger conclusion that the
sequence belongs to \(K'\) follows directly from ambient
countable closure of \(K'\).

Apply capture inside \(U\) to a pointed ordinal code of
\(B\). In the diagram argument the enumeration forcing is
computed in \(W\). The larger generic extension supplying
\(B\) may have additional countable sequences and cannot
be substituted in that definition. The actual enumeration
is generic over \(W\), and countable closure there preserves
dependent choice and countable sequences of members of old
sets. The countably supported permutations of \(\omega_1\)
are the same in \(K',W,W[f]\), by equality of real sets and
countable choice of real codes for countable ordinals.
The larger auxiliary extension need not have that property.

The diagram algebra recovers the actual enumeration by
identifying indices with the same predecessor set. Its
generic is recovered from the diagram by the old sequence
of joins and complements, retaining all first presentations
and using the generic join rule. The rank names give the
lower inclusion of \(W\) in the symmetric interpretation.
For the reverse inclusion one needs equivariance under
permutations and agreement of the translated Boolean values
at the actual generic. One does not need a complete
homomorphism that works at arbitrary enumerations. Mixing
the first presentations preserves equivariance. In the
support recursion a countable assignment extending the
fixed support can be moved to coordinates with the given
values because every member of the transitive closure
occurs unboundedly often. The resulting product of
transpositions belongs to the old group. This proves
equality of the symmetric interpretation with \(W\).

For the passage from one generic to a forcing assertion
the meet of the symmetric value of the target and the
ordinary values for dependent choice, preservation of reals
and preservation of sequences in the fixed old condition
set is positive. It is invariant, since all parameters are
checked. Restrict to this value. Given a ground sequence
of dense open sets in the restricted algebra, in a generic
through a prescribed condition choose one filter member in
each by dependent choice. The resulting sequence is old, so
its meet belongs to the filter. Intersect with the prescribed
condition. This gives a positive common refinement, verifying
countable distributivity in the ground.

In the alternative explicit presentation at the end of SC,
the equality of the orders of countable maps in \(U\) and
\(W\) uses the proved closure of \(W\) under countable
sequences in \(U\). The extension of \(U\) by this order
preserves \(K'\) by G Theorem 2.19 with a sufficiently high
supercompact, and by preservation of stationary sets for the
predicate. Thus one uses the genericity theorem at an input
in the new ambient universe, still with the same canonical
model. The Boolean translation there is equivariant by
relabeling, and its evaluation at the chosen enumeration is
correct by the literal description of the list filter.

Finally the existence of the symmetric system, with these
requirements on the full and symmetric forcing relations
for fixed formulas, is a first-order sentence. It passes
from \(N^U\) to \(N^V\) by G Corollary 2.28. The transferred
assertion concerns the existence of a system adding no
reals over the original canonical model. It does not identify
the measure, the generic filter, or the real sets across
the two ambient universes.
