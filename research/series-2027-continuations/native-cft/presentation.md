# One real-site quantifier and hereditary size

2 January 2027. Complement to [Comparison](comparison.md), [Almost all](almost-all.md), [Size](size.md) and [Rigidity](rigidity.md). Put \(R=2^\omega\). Consider \(T=\mathrm{CFT}+\text{“}R\text{ exists”}+\mathrm{AuC}\).

## 1. A single domain

An equivalent language keeps just the binder of nullity for \(X\subseteq R\), applied to arbitrary formulas, with parameters and nesting. Use the expanded base theory, existence of \(R\), the assertion that every set injects into \(R\), and the one-domain versions of the five null axioms and AuC. For clarity, at this one domain use the following conventions.

* Test injections \(R\to R\) and translations. Use a fixed interleaving of two copies of \(R\) for the section rule, and a fixed interleaving of countably many copies for repeated trials. Any two such choices give the same verdicts.
* Test the summable-cylinder rule at a fixed copy of the integers inside \(R\).
* AuC is the scheme for formulas on the one board class with a set of indices and a supplied disjoint family of supports. It suffices to take indices in \(R\), allowing blanks.

Given an event on \(Y\), use any injection \(j:Y\to R\) to ask about its pullback by \(X\mapsto j^{-1}X\). This definition is independent of \(j\). Compose two placements with a fixed self-injection of \(R\) leaving a disjoint copy of \(R\) free. The two new complements are equipotent to \(R\) by Cantor–Bernstein. Hence a permutation identifies the two new placements. Reflect each nullity comparison back using the fixed self-injection.

Translated nullity inherits the section rule by placing the two sets of sites in the two halves before testing, and inherits the hitting rule by placing all repetitions in the countably many rows. Translations extend by zero. Coherence follows by composing injections. A family of disjoint supports remains disjoint after common placement, proving AuC. These are definitions by formulas with an existential or universal quantifier on \(j\), giving the same result. There is no choice of injections across all sets.

The converse uses the size theorem and restriction of the binder. Thus a single real-site quantifier suffices. A set in the model containing every null event is not intended. Even the class of all boards is proper there, and certain single events are proper classes. When a largest cardinal is absent, coherent laws on all set domains replace this single-domain construction. Absence of a maximum rules out reduction by fixed injections to any one set of sites. It does not rule out other coding schemes.

## 2. The internal description of the universe

A pointed code consists of a well-founded extensional relation on a subset of \(R\), with distinguished root, every node below or equal to the root by a finite membership path. Pairing and tags code this by a single subset of \(R\). These codes give exactly the sets of \(T\). In one direction code the transitive closure of \(\{x\}\) by an injection into \(R\). In the other use the set collapse at the root. Two codes give the same set exactly when isomorphic, and membership is isomorphism to a subcode under a child. All tests, including well-foundedness by nonempty subsets, can be written with set quantification only over the lower sorts of integers, streams and sets of streams, with the required relations coded by tagged boards. This gives an internal presentation by real-sized hereditary codes. The collapse and its inverse modulo code isomorphism are definable without choosing a code for each set.

## 3. Actual external examples

Suppose \(W\) is an ambient universe of ZF with a full fair Fubini probability on the board of real sites satisfying AuC. Put
\[
 H=\{x: \operatorname{tc}(\{x\})\text{ injects into }R\}^{W}.
\]
Assume \(H\) has Collection for arbitrary total ambient relations from its members into \(H\). This extra closure is available in the classifier of our Paper IV, in the result on consequences visible in three sorts. We use the full law and closure conclusions there, so this is conditional on that construction. No such closure of hereditary size classes in arbitrary choiceless universes is presumed.

Then \(H\) has a canonical expansion relative to that probability satisfying \(T\), including expanded Collection. The code description makes \(H\) a set in \(W\). For \(Y\in H\) every ambient subset of \(Y\) is in \(H\), and a witnessing injection into \(R\) is in \(H\) since its graph and its transitive closure have the required bound. Explicitly code each added ordered pair and its finitely many components by its argument in \(Y\) and a tag, giving any coincidences their first available type, and include the old transitive closures. Alternatively use the classifier property that quotients of the reals embed in the reals. Each individual expanded formula over \(H\) gives an ambient relation by finite recursion on the formula. At a random quantifier take the prescribed law on real sites by placement. Thus all the Fubini axioms, including AuC, hold. Separation follows from closure under subsets, and expanded Collection by the assumed ambient relation property. These also give expanded Replacement. The underlying set axioms follow from transitivity and the hereditary size definition.

The internal description in §2 and the external example in §3 are different assertions. No claim that every abstract model of \(T\) has a surrounding ZF universe supplying all ambient events is required for either.
