# Point-null laws and the limits of mixed commutation

The current arguments are in [the final insert](history/ground-v4.tex) and [the wider parameter theorem](wide.tex), with [claim checks and versions](INVENTORY.md) and [findings](FINDINGS.md). These notes preserve the alternatives and how the two results relate. All occurrences of a full power set are internal to the model being discussed.

## Earlier research

Earlier sources are retained in this project in the shared source inventory. The first path below starts at the repository root. The other filenames are relative to `research/canonical-n/vp-symmetric/` at the same revision.

|Source|SHA-256|Use|
|---|---|---|
|`research/working/cpp-singleton-null-ordinal-probabilities.md`|a2293350a5577645bf07a4250514912e52fce746e8759f5c9fd0a2161d15f0a7|The first two paragraphs give the hereditary definability argument with the measure as one parameter. G3 and G4 give a direct proof and stop before the note's additional inner-model claims.|
|`choice-thread-elementary-sampling-and-its-exact-obstruction.md`|49b4704912cf1cb24e71017cb5a4137699fb64f70a28a936034440d11e0e1e66|Sections 1 and 2 identify the well-ordered obstruction to automatic sampling and the distinction between a given sampler and a simultaneous lifting.|
|`choice-thread-the-board-commutes-with-every-total-law-on-real-images.md`|a2e3b296ee3b3063525f2d7287856fd7b5b79ace4109a02d1a7a35dd78eb4643|The cutoff and simultaneous row method for images of subsets of an ordinal times the reals.|
|`choice-thread-universal-commutation-by-unused-sample-slots.md`|0b5a3ba82e86cf3c388f663a5acba7d29f280436091176709bc7ea692cead135|The earlier unused-slot method in the classifier. W1 instead works first at the stream marginal and then uses the certificate and null-section arguments of Part III.|

## Working argument for the ground comparison

Suppose $B$ is a complete probability algebra in a choice ground, and $q$ is a probability defined on all subsets of a ground set $X$. For an ordinary Boolean name for a subset of $X$ the data are one coefficient $a_i$ per point. For a ground subset $U$, this is $1$ on $U$ and $0$ elsewhere. On an arbitrary tuple the ground expectation of a proposed value could be set equal to $\int_X m(a_i)\,dq(i)$. But this number alone loses the conditioning. The tuple equal to a single nontrivial Boolean $d$ at every point is the full set on $d$ and empty off it. Its value has to be $\mathbf 1_d$.

Keep all the tests instead. On every $b$ the integral of the desired conditional value has to be $\int_X m(b\wedge a_i)\,dq(i)$. This bounded nonnegative measure on $B$ has a density. Uniqueness of that density gives both locality and equivariance. Neither requires a particular approximation algorithm for the choice of density. Its Boolean rational cuts are canonical, which is why the resulting name can be included in the symmetric graph. For a disjoint sequence the corresponding integral tests add on every subpart of the condition asserting disjointness. Testing first the finite sums and then their increasing limit proves full countable additivity. The construction extends every ground probability, not only a point-null law.

Conversely, any positive piece forcing a point-null probability also forces the countable additivity equations on each individual sequence of checked disjoint subsets. Normalize the integrals over that piece. The positive condition is fixed before the sequences are varied. This gives the witness in the ground. There is no need for the ground subsets to exhaust the new subsets or for a symmetric generic probability to be the canonical lift just constructed.

Consequently the set of ordinals carrying such probabilities is unchanged, point by point, under these extensions. In particular if the least one in the ground lies strictly above the ground continuum, no ordinal below the classifier's $\Theta$ carries one. If the least one lies at or below the ground continuum, exactly that same least ordinal witnesses the obstruction in the classifier.

## Why the two consistency arguments differ

The G1 argument for the external scheme works by contradiction. A refutation from ZFC of the existence of an ordinal law would prove that **every** classifier has all its probabilities on $T$ sampled from $\tau$, hence commuting with themselves. The latter claim universally tests one coded probability using only three lower sorts. The presentation theorem would then produce a finite fragment sufficient for that implication. This gives the required contradiction for the external scheme. It does not locate the fragment in advance.

G3 uses the initial argument from the old ordinal note to remove that dependence. Suppose the ambient ZF theory already gives a point-null probability $q$ on an ordinal. Use hereditary definability with the single fixed parameter $q$. Do not require the definability class to contain the measure itself. It suffices that the graph of its restriction lies there, which follows because each real value on a definable argument has definable rational cuts. The whole graph is specified using the fixed parameter and the definition of the class. This gives an inner ZFC interpretation with a point-null probability. The lower bound is now obtained with the very fragment already giving the transferred sampling criterion, or any larger fixed finite fragment.

In the other direction, the preliminary forcing adds a stream at each element of the witnessing ordinal. Once its lifted measure is pushed along the stream injection the next classifier has an unsampled law. This direction would work for every finite fragment. The separate full-ground conclusion has an additional input, an actual presentation over a countable transitive ground of all ZFC. It does not follow by reading an external scheme as a uniform internal quantifier.

## Real images and their unions

For any map $f:S\to T$ with fibers admitting no surjection onto $T$, one can already deduce mixed commutation of the board and every probability $\nu$ on $S$ from the real case. For a family of null sections $N_s$, form the union over each fiber. By Part III Theorem 17.2 each union is null. Apply mixed commutation to $f_*\nu$ on $T$ and these null sections. For almost every board the $\nu$-mass of the original indices hit is bounded by the vanishing image mass. The null-section criterion gives the assertion.

A quotient of a subset of $\gamma\times T$ for an arbitrary ordinal $\gamma$ need not come with a specified map to $T$ having these fibers. Nor is there a justified lift of an arbitrary probability through that quotient. W1 handles the larger class of well-ordered unions of real images without choosing all of their parametrizations. Each parametrization is needed only for a proof that a canonically stated event is conull. The exceptional sets to be united are independent of the choices of parametrizations. In the stream step the event is eventual agreement of empirical frequencies for all parameters in one piece. In the board step it is the vanishing of a stream-indexed frequency of hits for every null section in one piece. The first step uses the uniform row test and the ordinal cutoff argument, the second the singleton certificate test. Neither step changes the external probability being tested.

The universal array assertion in W1 can be added to the finite transfer list. Its probability is evaluated on a board read from disjoint addresses. The target integral for every real parameter is a prescribed marginal. With the common truth record supplied, these are lower formulas nested only a finite number of times. The theorem about arbitrary ordinal unions then follows internally without coding the whole union or its probability as a single event. G4 itself needs no enlargement of the transfer list on account of this further study.
