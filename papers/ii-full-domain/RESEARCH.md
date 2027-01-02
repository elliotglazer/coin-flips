# Research handoff for Part II

Part II · 2 January 2027 · 75 pages · Public version 2.0.0

[Manuscript](main.pdf) · [TeX](main.tex) · [Scope](PROJECT.md) · [Verification](INVENTORY.md) · [Findings](FINDINGS.md) · [Research](RESEARCH.md) · [Source history](WORK.md) · [Release](RELEASE.md)

## Version 2 and its predecessors

The [D0–D13 guide](history/README.md) and the previous record below cover the earlier public editions through 1.4.0. The [source sets](history/V2-SOURCES.tsv) follow the reorganization through the random-model example, finite guessing arguments, internal language and simulation theorem. The [shared handoff](../../research/series/README.md) includes the underlying mathematical notes as well as their qualifications. In particular, the [model calculation](../../outputs/prognostics-random-model-2026-12-02/fubini-random-model.tex) and the [native coin-flipping notes](../../research/series-2027-continuations/native-cft/) are earlier arguments. Consult the final theorem statements for which reports and coding hypotheses are required.

This guide covers `prognostics-ii-v2.0.0` and the material carried forward from [Earlier version 1.2.0](history/V1-SOURCES.tsv) · [Published version 1.4.0](https://github.com/elliotglazer/coin-flips/tree/0d37fb0d28f9173a7ef0271d851462b01563cf40/papers/ii-full-domain). The current [manuscript](main.pdf) gives the claims under their final hypotheses. The exploratory notes include abandoned arguments.

## How the proof developed

The [original random model paper](../../outputs/prognostics-random-model-2026-12-02/fubini-random-model.tex) concerned existence. [Six working versions](history/v2/earlier/random/) show the passage to arbitrary infinite $\kappa$ and then to the exact spectrum. The decisive point is that a null exceptional event coded over the local model misses **every** point random over it. Cylinder density alone only gives a statement modulo the law. Read [the author check](review/v2/random-extension.md) alongside [the final proof](random-extension.tex).

The [binary and stream drafts](history/v2/earlier/games/) separate two questions. The first predicts one unopened bit. The second needs the thresholds across countably many tables to have a maximum. The indicator tests in the small-site argument survive simultaneous checks because the index set is well-orderable. [The size study](review/v2/size.md) records the exact quotient hypothesis.

The [first internal presentation](../../research/series-2027-continuations/native-cft/) and its [working TeX fragments](history/v2/earlier/native/) concern how to recover membership and probability when board spaces are classes. [Early CFP](history/v2/earlier/cfp/cfp-v1.tex) and [the coherence example](history/v2/earlier/coherence/countable.tex) precede the current larger-cardinal example. The latter source was recovered by reversing the exact block change in [the original note](review/v2/coherence.md). Its recorded digest matches. The original full expansion and the weaker ordinary schemes are kept separate.

[Further attempts on rigidity](history/v2/earlier/rigidity/) examine orbit averaging, random quotient labels and simultaneous integration. The sampling threshold is included in §12. A next question is whether the real-site simulation alone forces preservation of quotient probabilities in the absence of the continuum partition principle. The code consisting of unions of entire fibers gives a null collection of candidate inputs on a genuine large quotient. It cannot by itself supply the required positive report.

**Recovery addendum.** The [first coherence draft](history/v2/earlier/coherence/early.tex), unavailable at the time of its review, was subsequently recovered from the original TeX source string. It matches the recorded digest beginning f3129555 exactly. The [test file for the games](history/v2/earlier/games/check.tex) also matches the digest recorded in the review. Both are historical sources.

## Provenance

In Part II the working predecessor was [the public v1.4.0](https://github.com/elliotglazer/coin-flips/tree/0d37fb0d28f9173a7ef0271d851462b01563cf40/papers/ii-full-domain). The table also maps D10, with the original link edit recorded in [EDITIONS.tsv](history/EDITIONS.tsv). The earlier published tags are unchanged. The maps [earlier sources](history/V1-SOURCES.tsv) and [assemblies A–E](history/V2-SOURCES.tsv) identify retained and changed TeX by content. [Review inputs](review/INPUTS.tsv) binds the mathematical checks to source files even when the names were reused. [The working record](WORK.md) explains how to read these tables. The [manifest](SHA256SUMS) covers all files of this paper except itself.

The historical texts above are saved mathematical sources or the specifically identified recoveries. A later abstract, check or explanatory guide is editorial material. Old drafts retain the terminology and any errors of their dates. Only the current top-level TeX is operative. Exclusions include conversations, machine logs, external publications, temporary typesetting byproducts and unsaved intermediate edits. Earlier coverage limitations remain as documented. No missing argument has been silently reconstructed.

## Previous record

The following is the [public 1.4.0 record](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/RESEARCH.md), including its earlier history. Numeric references and verdicts apply to those inputs. Links to superseded components refer to the saved sources or to the immutable earlier release.

[Read the paper](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/main.pdf#page=37) · [Theorem 12.6](history/public-1.4.0/applications.tex#L711) · [Corollary 12.7](history/public-1.4.0/applications.tex#L769) · [Sources](history/README.md) · [Checks](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/INVENTORY.md) · [Release](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/RELEASE.md)

This handoff covers versions 1.0.0 through 1.4.0. The first question for D13 was whether almost every random subset of a square has positive measure on all vertical lines. The answer under the two cardinal hypotheses is exact bisection, with the length law specified in [the project brief](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/PROJECT.md).

* The [working note](research/sections/averaging.md) reconstructs the first proof by flipping sampled bits and records the generalization from signs to averages. No separate earlier file of the sign argument survives. [Lemma 12.5](history/public-1.4.0/applications.tex#L681) isolates the part of [the range proof](research/outer-measure/range.md) that extends to arbitrary tests.
* The [first TeX insertion](research/sections/first-proof.tex) and [focused mathematical check](research/sections/ROW-AVERAGING-CHECK.md) are original files bound by [SHA256SUMS](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/SHA256SUMS). The final proof states the cardinal hypotheses again in the corollary, explains the test coding and gives the obstruction to choosing tests afterward. See [F29–F31](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/FINDINGS.md).
* [Version 1.3.0](https://github.com/elliotglazer/coin-flips/tree/prognostics-ii-v1.3.0/papers/ii-full-domain) remains pinned. The [source map](history/VERSIONS.tsv) reproduces each D3–D13 TeX input. Previous qualifications and omissions still apply.

The fixed-family theorem is proved. Two open variations are to remove the nonsurjection hypothesis and to take a length extension with no sampling map from the given board. The first loses the nullity estimate for the possible words. The second requires a replacement for the joint sampling step.

---

# Paper II · Public edition 1.3.0

[Read the paper](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/main.pdf) · [Theorem 12.4](history/public-1.4.0/applications.tex#L609) · [Sources](history/README.md) · [Checks](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/INVENTORY.md) · [Release](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/RELEASE.md)

The cumulative handoff now covers versions 1.0.0 through 1.3.0. The new question is whether the range of a random sequence can have Lebesgue outer measure one when a Fubini law is available on the index set and there is no surjection from the reals onto its power set.

* The [working proof](research/outer-measure/range.md) explains why countably many points per row let a short cover recover a subset of the rows. It records the general argument for fixed families of tests and a strengthening to many distinct hits per test.
* The [first proof](research/outer-measure/first-proof.tex) is the original added TeX before expansion of the translation argument in [the final proof](history/public-1.4.0/applications.tex#L609). See [F26–F28](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/FINDINGS.md). Both files are original to this update and are bound by [SHA256SUMS](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/SHA256SUMS).
* The [previous edition](https://github.com/elliotglazer/coin-flips/tree/prognostics-ii-v1.2.1/papers/ii-full-domain) remains pinned. The [source map](history/VERSIONS.tsv) retains the earlier inputs. Historical page numbers refer to the corresponding editions. Earlier archival qualifications still apply.

A further question is which families of tests have the same property when the nonsurjection assumption is dropped. The disjoint translates argument then loses its force. Surjectivity alone does not identify the possible outputs of the row construction.

---

# Paper II · Public edition 1.2.1

[Read the paper](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/main.pdf) · [Source history](history/README.md) · [Earlier mathematical work](research/antecedents/README.md) · [Checks](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/INVENTORY.md) · [Release](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/RELEASE.md)

This handoff covers all versions from 1.0.0 to 1.2.1. Start with the development notes below, [the initial working proofs](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/WORK.md) and [the applications notebook](research/laws/WORK.md). The [source map](history/VERSIONS.tsv) identifies the intermediate TeX. The [25 earlier texts and extracts](research/antecedents/ORIGINS.tsv) include two checks of the totality argument. The ordinary source lists preserve edits to the TeX. The [edition table](history/EDITIONS.tsv) explains changes to historical digests. The [public editing record](history/NOTES.tsv) binds the earlier and current Markdown.

The latest change is the direct proof at the end of [§15](history/public-1.4.0/patterns.tex). For fixed disjoint cylinders, take the range on the first one before using autonomous completeness on the second. Testing each pair separately would require an unjustified union of null events. See [F24–F25](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/FINDINGS.md). The stronger stationary conclusion uses the different hypotheses of Theorem 15.3.

Hyperlinks into working collections have been replaced by public sources, mathematical excerpts or local version references. Inherited file labels in reviews identify the input texts. The [earlier selection](research/antecedents/README.md) records the limits of this coverage. The excerpt on null reflection retains its original reconstruction label. There is no new reconstruction of a missing proof.

---

# Full-domain prognostics and Fubini measures

Part II · [Version 1.2.0](history/D10/SOURCES.sha256) · [Findings](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/FINDINGS.md) · [Proof inventory](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/INVENTORY.md)

## From single rows to all finite patterns

The [earlier manuscript on random subsets](research/antecedents/stationarity.tex) considered a specified stationary partition and an additional completeness assumption. [Theorem 14.2](subsets.tex) in version 1.1.0 split each fixed stationary set independently of that partition. The obstacle for real-indexed rows is the union of exceptional sets for distinct tuples.

[The ordinal calculation](research/patterns/uniform-injections.md) separates two families of injections, below the Hartogs number and below the surjective bound. Its final forcing calculation is exploratory. D6–D9 used a simultaneous family below the surjective bound. D10 assumes a Fubini measure for each quotient as in Corollary 12.3 and uses the family for every ordinal below the Hartogs number. A hypothetical gap would make that number itself a quotient carrying a law, and sampling streams would contradict its definition. See [SP0](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/INVENTORY.md). With the two bounds equal, [§15](history/public-1.4.0/patterns.tex) uses the cofinality of the largest well-orderable cardinal injecting into the reals. This gives eventually different functions. An auxiliary board on their graphs supplies simultaneous stationary prescriptions.

[The working arguments](research/patterns/stationary-patterns.md) include the proof with a stationary partition and the first induction using pairwise differences. [D6](history/D6/patterns.tex) uses a finite set of correcting vectors to bound the bad translations of each tuple on *every* board. The bound turns an uncountable union problem into the study of a single random ordinal. See the [D6 and D7 check](research/patterns/PATTERNS-D6-CHECK.md). [A variant using finite tables](research/patterns/STATIONARY-SHIFTS.md) treats additional targets. It is a working note. Whether the least regular width escaping surjection suffices in the absence of either construction remains open here. The length-$\omega$ injection under autonomous completeness is proved at the end of [§15](history/public-1.4.0/patterns.tex).

## The two uses of commutation

In [D5](history/D5/reflection.tex) the first covering index of a point handled an ordinal-indexed null union. For an arbitrary chain there need be no first member covering a point. [Lemma 4.1](history/preceding/reflection.tex) compares points by *all* members containing them, which also proves continuity at positive mass. This only requires finite additivity and gives countable additivity as a consequence.

This reverses the order in which one might try to prove the existence assertion in [Proposition 5.6](history/preceding/lebesgue.tex). A simultaneous choice of open approximations can cost countable choice for sets of reals. On a single open set, the clopen approximants and their finite level sums are canonical. The section identities then give commutation on all sets. Compare the [D8 review](research/patterns/LEBESGUE-D8-CHECK.md) and [D9 follow-up](research/patterns/LEBESGUE-D9-CHECK.md), including the direct formula for recovering the probability of an arbitrary event from the null ideal. [LM4 in the inventory](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/INVENTORY.md) identifies the separate consistency example and its status.

## Versions and provenance

[VERSIONS.tsv](history/VERSIONS.tsv) lists each TeX input from D3 through D10 with its exact repository source relative to this directory. To recover any draft copy its rows' source files to a clean directory under the indicated filenames. Verify against the source list for that draft. The installed TeX inputs are [D10](history/D10/SOURCES.sha256). [D5](history/D5/SOURCES.sha256) remains the manuscript of version 1.1.0. [D6](history/D6/SOURCES.sha256) and [D7](history/D7/SOURCES.sha256) are the first two integrated stationary proofs. [D8](history/D8/SOURCES.sha256) adds the chain and Lebesgue arguments. [D9](history/D9/SOURCES.sha256) adds the explicit formula for the measure and the model application. All these are actual source versions. The files under D5–D9 hold prior source bytes where needed.

The focused reviews and the note on shifts are unedited original mathematical files. The ordinal note is a working text with two typographical edits. The stationary-pattern note was completed for this handoff from the first arguments, including an account of the earlier induction reconstructed from the proof development. The addendum is covered by [SHA256SUMS](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/SHA256SUMS). Unpublished build directories and discussion records are excluded. No independent verification of the extra forcing model or of all exploratory extensions is claimed.

---

## Previous handoff at D5

The material below refers to [version 1.1.0](history/D5/SOURCES.sha256), including its use of the term “live files”.

# Full-domain prognostics and Fubini measures

Part II · [Version 1.1.0](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/RELEASE.md) · [Findings](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/FINDINGS.md) · [Proof inventory](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/INVENTORY.md)

## Development since version 1.0.0

The first version recovered the probability of an event by testing copies of it on a proper block. This left open how an arbitrary total comparison ranks the original event. The [first proof of the new implication](research/antecedents/totality.md) uses the order itself to find lower and upper bounds for centered functions. A random series of signs bounds a whole sequence of sections. The two bounds live on a single block and are both equivalent to zero on the joint board. Compare the [audit of this argument](research/antecedents/totality-audit.md), the [separate review](research/antecedents/totality-check.md), [Appendix A](totality.tex) and [its source check](research/extensions/TOTALITY-TEX-CHECK.md).

[Theorem 1.5](history/public-1.4.0/statements.tex) now resolves trichotomy on every board in scope. The weaker question about reflection of trial nullity is distinct. The separate endpoint study (omitted here) lies outside the release verdict.

The [cardinality proof in §12](history/public-1.4.0/applications.tex) is unchanged. In Corollary 12.3 the bound $|\mathcal P(T)|$ is $\beth_2$. The proof uses a Fubini law on suitable quotient boards. Theorem 12.1 separately excludes an injection of $\mathcal P(T)$ into a single board's set of positions. In ZF these are different comparisons.

[Section 13](volume.tex) starts from the [earlier group calculation](research/antecedents/weak-partition.tex). Under weak partition, ordinal choice supplies a long list of pairs consisting of an order code and a classifier. Translations make each coincidence null. Self-commutation is what allows a single point to avoid every coincidence. See the [choice calculation](research/extensions/WEAK-PARTITION-CHECK.md) and [volume check](research/extensions/VOLUME-CHECK.md). The obstruction to an ultrafilter uses the carry construction in [the five-piece paper](https://github.com/elliotglazer/astra-6-3-math/blob/6dc4d868f17ee2ee4513cd61232f139fc6f5aecf/banach-tarski/five-piece-banach-tarski.tex) and a direct calculation on eigenlines.

[Section 14](subsets.tex) grew out of [three application checks](research/extensions/THREE-APPLICATIONS.md). For stationary splitting one can dispense with a choice of disjoint stationary subsets. If there were an atom modulo the nonstationary ideal, it would give a free ultrafilter on the cardinal. Distinct binary streams transfer this to the countable positions. For Peano arithmetic, treating nonstandard lengths separately would require a union of null events indexed by an arbitrary model. Instead translate the whole bad event by disjoint infinite subsets of the standard cut. Coded disagreements below any common nonstandard bound would have a last member. See the [final check](research/extensions/SUBSETS-CHECK.md) for these arguments and the order of the quantifiers in the bisection result.

Two different translations prove the category results. In [13.4](volume.tex) we translate a fixed dense intersection of open sets of arbitrarily small length. The exceptional parameters for one point are null. A well-ordered union of these exceptions is still null by Lemma 4.1. In [14.4](subsets.tex) we translate an event in the board by flipping disjoint subintervals. Two locally meager outcomes cannot differ on an open interval alone. We need only countably many tests, one for each rational interval and each color.

## Versions and omissions

[The D3 source list](history/D3/SOURCES.sha256) includes seven new or revised inputs stored in [D3](history/D3/). Use [D2](history/D2/) for the remaining six. [The assembly review](research/extensions/II-1.1-CHECK.md) records the earlier scope. [D4](history/D4/SOURCES.sha256) retains the five inputs changed by the category revision in [history/D4](history/D4/). Its remaining eight inputs agree with the live files. [D5](history/D5/SOURCES.sha256) identifies all thirteen live TeX sources. [The review inventory](research/extensions/ORIGINS.tsv) records the original and included digests of seven mathematical notes, including the [review of the category results](research/extensions/CATEGORY-CHECK.md). Four are unchanged, one fixes a relative link and two omit asides outside the stated hypotheses. No missing intermediate proof is reconstructed. Temporary renderings and administrative material are excluded.

---

## Earlier handoff at D2

Read version-specific comments and open questions below at [the original revision](history/D2/SHA256SUMS). The comparison question has since advanced as described above.

# From comparisons to probability

This handoff covers [Part II, version 1.0.0](history/README.md). It follows [Part I](https://github.com/elliotglazer/coin-flips/tree/v1.0.0), where the events have Borel codes. Here the order compares arbitrary subsets of a binary board. The change of domain makes lifting through an injection a mathematical question. A permutation of all positions is a symmetry by hypothesis. An injection can leave infinitely many unused positions.

## How to read the proof

1. Start with the [definitions and main theorems](history/public-1.4.0/statements.tex). On a countable board the opening problem has a full answer. On a general board the position set comes with a bijection with its countable sum. All proofs in this release use ZF. Existence of a fair Fubini law is a premise where used.
2. [The trial construction](history/preceding/trials.tex) takes a single event and runs the Borel theory on its repetitions. Pointwise limits give finite additivity, but an exchange of the limit with an infinite sum would prejudge countable additivity. The [finite allocation argument](history/finite-orbit-and-gap.md) and the [separate check by initial words](review/DIRECT-INPUTS.md) explain why a mass defect would fit two copies of a conull event into one.
3. The [matching argument](matching.tex) compares events on blocks with unused positions. The [finite group calculation](review/SPECTRAL-GAP.md) and [marker analysis](review/MARKERS.md) justify expansion and eventual finite pasting. Passing from a copy back to the original board is a separate step. The [reflection proof](history/preceding/reflection.tex) uses domination by whole unions of sections. The [working account](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/WORK.md) explains the obstruction to testing one competitor at a time.
4. [Stream reconstruction](streams.tex) and [column comparisons](columns.tex) separate countable fair simulation from simultaneous control at all columns of an arbitrary board. [The column and observation audit](review/COLUMNS-OBSERVATIONS.md) records the two different uses of countability. The full description for an arbitrary board without translation invariance in Theorem 1.5 is a criterion, with its obstructions explicit.
5. [Integer observations](observations.tex), [sharp noise bounds](noise.tex) and [applications](history/public-1.4.0/applications.tex) use the resulting laws. The [application notebook](research/laws/WORK.md) and [its findings](research/laws/FINDINGS.md) explain why a conull projection alone did not give splitting on every perfect set. See also the [cardinality check in ZF](review/CARDINAL-ZF.md).

## Version trail and objections

The [source antecedents](research/antecedents/README.md) include the earlier argument for the countable case, the trichotomy project, and the classifier manuscripts. [WORK.md](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/WORK.md) links individual arguments with recorded hashes, distinguishing the historical reconstruction in that collection from original sources. The project inventories identify what is actually used. No stronger classifier hypothesis is imported.

* [D0](history/D0/main.tex), [D1](history/D1/main.tex) and [D2](history/D2/main.tex) are original TeX checkpoints. Each directory contains all ten inputs and a manifest. The v1.0.0 TeX agrees byte for byte with D2.
* The component history contains [the initial applications](research/laws/history/applications-v1.tex), [their revision](research/laws/history/applications-v2.tex) and [the early noise proof](research/laws/history/noise-v1.tex). See the [component inventory](research/laws/INVENTORY.md).
* The [review history](review/HISTORY.md), [working checks](review/WORK.md), [issue register](review/FINDINGS.md), [assembled checks](review/ASSEMBLED.md) and [author resolutions](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/FINDINGS.md) give the changes by version. The review of the last correction includes the ternary injection into the half-open interval. Read earlier verdicts at their stated revisions.

The [manifest](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/SHA256SUMS) binds the preserved mathematical files, including the working drafts. This guide and the release record are editorial additions. The v1.0.0 PDF was rebuilt from D2 with reproducible metadata. Intermediate build products, duplicate PDF renderings and nonmathematical process material are omitted. Earlier unavailable working states remain subject to the omissions in the linked antecedent archive. No missing text was supplied as an original.

## Continuing the work

The first place to test a stronger result on arbitrary boards is the all-column condition in [§6](columns.tex). Check which index sets permit simultaneous avoidance of specified ordinary null exceptions. Separate endpoint laws from interior biases. The [commutation note](review/COMMUTATION.md) explains another useful question, when two full probabilities can be compared by integrating in either order. Both questions concern all subsets, so agreement on finite tests alone will not settle them. The [inventory](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/INVENTORY.md) and [release instructions](https://github.com/elliotglazer/coin-flips/blob/prognostics-ii-v1.4.0/papers/ii-full-domain/RELEASE.md) specify the prerequisites and how to rebuild.
