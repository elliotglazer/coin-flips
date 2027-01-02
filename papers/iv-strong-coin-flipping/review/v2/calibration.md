# Paper IV. How many changes preserve a typical outcome?

Author verification, 2 January 2027. The source checked is the new
section `calibration.tex`, SHA-256
`909e9bbff7d2a8866b492f492d0a50b663ee8200b3ac5e0d59ca099b595842d4`.
This is a section-level review. The consistency construction and
the proof of the autonomous substitution theorem are inputs from
the series. This check does not independently verify those papers.

## Scope and development

The starting examples were the random subsets in Paper II, the
finite tuples in Paper III and the bisection and box theorems in
Paper IV. The new arguments use the size of a prescribed set of
bits as the test. This is the first *excluded* cardinal convention
of the revised ideal section. In particular the countable overwrite
test is at $\mathcal I_{\omega_1}$. At $\mathcal I_{\mathbb R}$
it is every well-orderable overwrite. All probabilities of board
events use one prescribed law $v$. The finite fragment includes
the finite transfers in the ideal and adaptive sections. No step
assumes $\Theta=\omega_2$, an assignment of injections at every
smaller ordinal, or ambient Choice.

**C1. Axioms and the hereditary model.** The prescribed probability
theorem supplies AuC. The three-sort consequences theorem, part (c),
supplies transport. In the pasting argument the restriction of the
graph to a source event has degrees exactly zero or one by
bijectivity. In the robustness argument the extended integral of
a function supported on a null set is zero even when it is infinite
there. These are the hypotheses of Paper III, Definition 2.1 and
Theorems 2.2, 2.4 and 2.6. On passing to a marginal, require full
ambient preservation by the comparison maps. Every lifted edge
has a unique exterior once its source or target is fixed. The
two degrees therefore descend, including infinite degrees. No claim
is made that preservation merely for definable tests implies full
ambient preservation.

The three-sort theorem, parts (a) and (b), gives CPP and Collection
for arbitrary ambient relations on the hereditary structure. Its
supply formula gives a set of rows containing some witness for each
input. This is precisely the supply demanded in Paper II, Corollary
11.6, and Paper III, Proposition 26.4. In this case every quotient
of $T$ embeds in $T$, reducing the law hypothesis to the one
prescribed law. A board on an internal site set belongs to the
hereditary structure. The set of all such boards need not belong
to it.

**C2. Stream and arithmetic thresholds.** Mutual randomness means
passing all tests of one fixed inner model of ZFC, as in the
corollary to the finite-tuples lemma of Paper III. Two rows set
to zero force a collision, a frequency failure and failure of a
computable null test. This gives the lower endpoint in the table.
For Proposition 26.1, discard the standard finite backward translates
of the overwritten positions and of the bound $b$. An infinite
well-orderable set of size $\eta$ acquires at most $\eta$ predecessors
in that operation, using $\eta\times\omega\cong\eta$. A finite
overwrite is treated separately by the standard cut. Hence the
progression really stays below $b$ and avoids the overwrite. The
symmetric difference of two putatively coded restrictions is exactly
the union of the two infinite subprogressions. It has no greatest
element, contrary to induction in the unexpanded arithmetic model.
Translation invariance and arbitrarily many disjoint translates
suffice. The passage from one $b$ to all $b$ is valid because the
binary code restricts to every shorter segment, so these events are
nested. The converse uses code zero.

**C3. The frozen trials in Theorem 26.2.** For each infinite $D_n$,
partition it into $|D_n|$ countably infinite pieces by the cardinal
arithmetic of well-ordered sets. The failure probability on one
piece tends to zero by finite independence and a uniform lower
bound on the success probability. Well-ordered union closure
handles the pieces, then the values of $n$. If $|A|<\rho$, choose
countably many injections of the $D_n$ into $\max(\omega,|A|)$.
Their graphs can be coded by boards using a fixed embedding of
$\rho\times\rho$ into $T$. Dependent choice on boards supplies
the choices. Thus even at countable cofinality the union cannot
have size $\rho$.

Only the second conclusion assumes regularity. If every $D_n$
were nonstationary, use the same board coding to choose witnessing
clubs. Their intersection is unbounded by countably many increasing
visits to the clubs with each visited infinitely often. It is closed
by intersection. For the resulting stationary $D_n$, autonomous
substitution is applied to *all* events in the answer array, so the
stationarity test is permitted. The independent streams fit on
$\rho\times\omega$. An initial string of $n$ zeros gives a fraction
at most $2^{-n}$, strictly below the chosen probability. Each next
column splits the surviving stationary set by the theorem of
Paper II applied after fixing earlier columns. No claim that one
column splits every stationary set is needed or made.

**C4. Replacement and simultaneous families.** Freezing the original
inspection on the unmodified board would be invalid. First read the
overwrite domain, then simulate the inspection with the prescribed
answers there. Rounds asking only for bits already supplied may be
skipped, including an initial empty domain. They are computed from
the record, and the simulated inspection terminates on every input.
After replacement, *apply the same overwrite again* before evaluating
the failure. The record now agrees by transfinite induction.
Blocks meeting the overwrite have distinct first intersection points.
The discarded indices are fewer than $\rho$, and bounded when
$\rho$ is regular. This is a pointwise argument for each outer
board. It requires no choice of a family of clubs across boards.
The transferred replacement identity for the modified inspection
on the inverse-image event proves nullity. Closure under $2^\eta$
unions for $\eta<\rho$ and under well-ordered unions gives exactly
the simultaneous scope stated.

Corollary 26.3 uses fixed stationary $D$ and real-coded finite
tuples, patterns and interval covers. A countable rational cover of
total length less than one misses a set of positive binary marginal
mass. Testing all the complements proves outer measure one.
Prescribing the entire array has size $\rho$, showing sharpness.
For guesses from the exterior, the section at every overwritten
exterior must pass the internal overwrite test on its block.
Only then can Paper III, Theorem 2.6, be applied for each fixed
global overwrite. An almost-everywhere assumption separately for
each exterior test would be insufficient.

**C5. The top ideal.** Under strong coin flipping the union theorem
here requires an oriented image of $\alpha\times K$. In the actual
classifier the surjective Kinna–Wagner bound supplies that presentation
for every nonempty oriented set. The ordered-cover construction
explains why this generalization is unavailable for arbitrary
linearly ordered sets under the axiom alone. The error assertion is
the transferred many-errors statement on a single strategy followed
by the union theorem.

For Proposition 26.4 apply resampling to the *overwritten* function
for one index and one fixed assignment. Freezing any further
well-orderable set yields a composite prescription on the union,
with the original fixed assignment taking precedence. The mean
hypothesis identifies the almost sure constant obtained from the
fresh board. There is no interchange of an exceptional set and an
uncountable family of prescriptions. For the averaging application
the auxiliary law is a pushforward of a fresh board. This both
justifies the Fubini exchange and transfers well-ordered union
closure to the exceptional support incidences. The supports can
overlap. Test both axes on dyadic intervals and finite patterns,
then use interval covers of a measurable set and its complement.
No union over all Lebesgue measurable sets is taken. For the category
example the failure event is stable under all well-orderable changes
by the meagerness theorem of Paper II.

**C6. Changing the extension of length.** Proposition 26.5 uses the
bisection theorem of Paper II with a fixed total extension. The
two overwrites giving the reverse implication have a common conull
success set. Subtracting their total masses detects precisely the
mass of the overwritten positions. The distribution function of the
transported point-null ordinal law is continuous by countable
additivity. The last point of a level set handles constant intervals.
Its pushforward is carried by a well-orderable image, and its
agreement on intervals suffices by the cover argument. At the top
level the sampling equivalence uses part (d) of the transferred
three-sort theorem. The consistency-strength statement then uses
the exact ground obstruction corollary. The least point-null
ordinal is a cardinal by transport along bijections.

In Corollary 26.6 each fixed extension between the two bounds
annihilates every well-orderable set. For a simultaneous bisector
$X$ for the binary law $\ell$, the tilted density takes precisely
the values $1-\epsilon$ and $1+\epsilon$ and integrates to one.
It integrates to ordinary length on every measurable set and to
$(1+\epsilon)/2$ on $X$. Thus failure for the selected extension
covers every board. The range is a surjective image of the board
space by construction. A choice function on its pairs would force
the whole space into the top ideal. The embedding of the range
into the measure algebra is well-defined since the two test
differences recover equality modulo null sets. No representative
choice is involved. These total extensions are not being substituted
for the prescribed Fubini law.

## Mechanical checks

The assembled Paper IV was compiled three times with pdfLaTeX in
an isolated output directory, with shell escape and package
installation disabled. An overlong mean-test display was reflowed
and finite pattern indices were normalized to $j<n$. The final
build had 195 pages, with this section on pages 115–120, no bad
boxes and no unresolved references. The disabled-shell warning
from epstopdf was expected. The section pages were rendered for
inspection, including the table and the final corollary. Numbers
and pagination refer to this assembly. The source digest above
identifies the mathematical text checked.
