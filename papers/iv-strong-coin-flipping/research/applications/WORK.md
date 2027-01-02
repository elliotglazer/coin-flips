# From marginal samples to simultaneous tests

This is a development note for the [proof in §§13–23](../../consequences.tex). The historical sources below precede this assembly. The [preserved TeX versions](FINDINGS.md) show the successive arguments.

## Positive sets and exceptional samples

The earlier [definable marginals manuscript](../../../../research/orderable-images/definable-marginals-in-the-real-classifier-model.tex) suggested making the offsets into a well-orderable family by fixing the reservoir, then reading it in **all ground orders**. The family cannot be chosen anew for each target. What can change with a target is the reading of the reservoir.

Suppose the bits of a name \(y\) have already been expressed by countable terms. A single reading of the reservoir generally meets these terms. Enumerate all the desired output places \((n,i)\) in initial-ordinal order. At step \(\xi\) exclude the positions of the terms for all targets read through \(\xi\), and all previously chosen bits. Fewer than \(\kappa\) positions have been excluded. Thus one can read the current shift in a completed history and release the next reserved bit afterwards. The choice of reading now has the right dependency direction. This gives the well-orderable cover, even at singular ground continuum.

The same issue recurs for a null test. A density-zero exceptional sequence need not omit a specified entry. To prove the simultaneous-null-set lemma we need a fresh individual sample to miss a test when its preimage under one of the listed real terms has measure zero. The individual local-frequency calculation precedes the raw permutation. See the [original marginal draft](history/marginals.in) and [correction](history/C1.tex).

## The exact obstruction

Suppose a total real probability commutes with itself. Its null sets can be united along an ordinal, by ranking a first positive union. The reverse route to a single sampler uses the whole list of supported maps to get a family of reference measures that detect all positive sets. One cannot choose the test set to have the support of that list. Cloning its extra support and bounding a real's memberships in the copies solves this problem.

For each reference law maximize target mass on the corresponding null ideal. On the complements we have absolute continuity. Selecting the least applicable complement puts a probability on the supporting ordinal. Countably many positive singletons exhaust it unless the remainder has positive mass. A positive remainder would give a probability vanishing on singletons, even if it had atoms of larger cardinality. The proof uses the weaker pointwise condition. The [ground calculation](../ordinal/WORK.md) identifies when it can happen. For the classifier, ground CH is a sufficient special case for universal sampling.

## From an individual comparison to all biases

The [earlier spreadability argument](../../../../research/orderable-images/spreadability-in-the-real-classifier-model.tex) uses a table of seeded permutations. For each fixed input off one ordinary exceptional set, the bad-output events for all columns are disjointly supported. AuC kills their union. Fubini then yields **one table** whose projected problem set is null for the trial law. This table is enough even without requiring that the original qualitative order compare a whole board to its copy. The exceptional events now lie in two balanced cylinders. What remained was to identify the trial law. The commutation theorem of [Part III](../../../iii-autonomous-completeness/applications.tex) applied to singleton covers gives the needed uniqueness from AuC alone. This removes the model assumption in §16.

## Ordered families

The [unopened-box argument](../../../../research/orderable-images/random-boards-and-ordered-strategies.tex) concerns nullity after arbitrary overwrites. The unrestricted union of an oriented family of null events can cover the space. For example the fibers of one countable restriction are null and their index set is linearly ordered. They cease to be null when the prescribed restriction is their own value.

The stronger local premise on every overwrite is exactly what resampling tests. Use the pair consisting of a bad index and its value as the object being exchanged. Treating the index as a fixed parameter would prove only separate nullity. The two continuations share a history, but forgetting outside the memory at each service is essential to identify their intersection. The reserve of common raw inputs exists there.

## Which statements transfer?

The [arity note](../../../../research/canonical-n/vp-symmetric/proper-lift-collection-and-arity.md) is useful for the contrast between a supply of rows and a choice function. A real-indexed relation into boards needs a single board of possible witnesses for Collection. For transport, preservation of an arbitrary block marginal appears in the hypothesis. Quantifying all possible events **there** would reverse the quantifier direction. [Basic marginal tests](../../testing.tex) instead ask for equality on a family coded by individual boards. This is why §23 can handle entire involutions without imposing a smallness assumption on their supports.

For the prediction theorem, the hidden sets and guesses form one graph predicate after coding the oriented family by boards. The classifier proof also covers larger index sets, which cannot automatically be transported by this method. Likewise the proof of the global surjection in §22 uses names of arbitrary rank. It remains a result of the specific classifier model.

The table of [application checks](INVENTORY.md) and [prior versions](FINDINGS.md) distinguishes the model-specific statements, conclusions of the finite tests and deductions in ZF from a given measure. The historical sources above are preserved in [the shared source inventory](../../../../research/series/README.md).
