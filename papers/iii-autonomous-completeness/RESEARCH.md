# Research handoff for Part III

Part III · 2 January 2027 · 69 pages · Public version 2.1.0

[Manuscript](main.pdf) · [TeX](main.tex) · [Scope](PROJECT.md) · [Verification](INVENTORY.md) · [Findings](FINDINGS.md) · [Research](RESEARCH.md) · [Source history](WORK.md) · [Release](RELEASE.md)

## From autonomous completeness to an assertion about sets

The [candidate formulation](history/v21/working/formulation.tex) and [test document](history/v21/working/check.tex) lead to the analysis in [§1](main.tex). A table of probabilities on all events could appear to require a new higher-order object for each test. After coding the graph once, a challenge can present a whole erroneous calculation at the event level. Detecting one bad pair suffices. The other potential obstacle is using an arbitrary family of disjoint supports without selecting a point from each. The [type analysis](review/v21/cfa-types.md) uses the partition itself. Compare the [source changes](history/V21-SOURCES.tsv), [review](review/v21/final-cfa.md) and [findings](FINDINGS.md).

This revision establishes an upper bound. No matching lower bound on the type complexity is claimed. The [shared guide](../../research/series/README.md) locates the substitution drafts and the earlier working arguments. Version 2.1 keeps the axioms as separate properties of a specified law throughout the tests.

This guide covers `prognostics-iii-v2.1.0` and the material carried forward from [Earlier version 1.1.0](history/V1-SOURCES.tsv). The current [manuscript](main.pdf) gives the claims under their final hypotheses. The exploratory notes include abandoned arguments.

## From autonomous nullity to the full law

The earlier [substitution work](../../research/prognostics-revisions/README.md) and [Part III supplement](../../research/series-2027-supplements/README.md) preserve the developments behind the return-time argument, reconstruction and integer experiments. The [first draft of the strong axioms](history/v2/earlier/axioms/axioms-draft1.tex) led to the current [transport criterion](axioms.tex). Knowing how to paste a bijection on the entire domain does not immediately control projections after discarding bad ends. The matching and balance arguments isolate the extra information.

The comparison question first arose for two sequences of coin flips with different biases. See the [original comparison](history/v2/earlier/internal/comparison.tex) and the [internal theory notes](../../research/series-2027-continuations/native-cft/). A single changed coordinate distinguishes the probabilities, even when the two laws have exactly the same null sets. The [full-law proof](comparison.tex) therefore treats equality and mutual absolute continuity separately. The finite supremum is still a useful invariant when one cannot make a sequence of arbitrary witness choices.

The [internal formulation](internal.tex) builds on [Part II](../ii-full-domain/RESEARCH.md). The original graph code could lose the order of two elements. The final proof supplies a common coding map first. Compare assemblies C and D in the revision table. The [independent review](review/v2/iii-comparison-check.md) records the correction and the role of assumptions about countable subsets.

For continuation, distinguish any attempt to weaken autonomy in a theorem about given laws from the question of constructing a model realizing the axioms. The first uses the hypotheses in §§1–2. The second is the subject of Part IV.

## Provenance

The enlarged comparison section treats general finite answers. Compare especially the proofs of 25.3 and 26.4 with the historical inputs. The maps [earlier sources](history/V1-SOURCES.tsv) and [assemblies A–E](history/V2-SOURCES.tsv) together with [F–I](history/V21-SOURCES.tsv) identify retained and changed TeX by content. [Review inputs](review/INPUTS.tsv) binds the mathematical checks to source files even when the names were reused. [The working record](WORK.md) explains how to read these tables. The [manifest](SHA256SUMS) covers all files of this paper except itself.

The historical texts above are saved mathematical sources or the specifically identified recoveries. A later abstract, check or explanatory guide is editorial material. Old drafts retain the terminology and any errors of their dates. Only the current top-level TeX is operative. Exclusions include conversations, machine logs, external publications, temporary typesetting byproducts and unsaved intermediate edits. Earlier coverage limitations remain as documented. No missing argument has been silently reconstructed.


## Previous record

The text below records v1.1.0 and its predecessors. Its numbering, notation, scope, file references and verdicts are historical. See [the predecessor source map](history/V1-SOURCES.tsv). Current claims and corrections appear above. Earlier identifiers retain their original meanings.

<details><summary>Earlier ledger</summary>

# Mutual randomness in the substitution theorem

Part III, version 1.1.0. This cumulative guide covers the [earlier release](history/V1-SOURCES.tsv) and the current version.

In the [new working argument](history/STREAMS.md) the initial aim is simultaneous natural density of the intersections of distinct random streams. Finite cylinder counts and the square subsequence give one null exceptional relation. The decisive step is to apply Lemma 17.1 to that relation on samples, avoiding any union indexed by all input tuples. The [new corollary](applications.tex) first takes all the tests of one fixed inner model. This works because those codes are well-orderable. Taking the model after observing a row fails already for a singleton. The working argument supplies the details of the Borel-code and random forcing conventions.

[Paper II §15](../ii-full-domain/patterns.tex) gives a distinct stationarity argument with longer rows. The present density proof needs AuC and uses no assignment of injections. The questions on unrestricted integer outputs and replacements at a limit in the earlier notes remain separate.

**Version map.** The [D3 inputs](history/D3/SOURCES.sha256) are preserved as [the original main file](history/D3/main.tex), [applications](history/D3/applications.tex) and the unchanged [bias source](bias.tex). For [D4](history/D4/SOURCES.sha256), use [this introductory text](history/D4/main.tex) with the current two included files. The [D5 inputs](history/D5/SOURCES.sha256) are all at the top level. The [focused review](review/MUTUAL-D4.md) is preserved verbatim. Only the introduction changed in D5. The development and earlier research files below retain their historical labels. No reconstruction of missing material was added.

---

# Substitution on a full power set

This handoff covers [Paper III, version 1.0.0](RELEASE.md). It continues [Paper II](../ii-full-domain/RESEARCH.md). The goal is to decide when one can replace an entire array of disjoint experiments by experiments with the same individual laws. The observer may test any set of arrays. Equality on cylinders leaves this question open.

## Proof development

* [Sections 1–7](main.tex) identify autonomous completeness with substitution for binary answers and then finite answers, without a uniform bound on their number. The [core notebook](WORK.md) explains how to embed the nonconstant indices in the reals without first choosing a point from every support. The [working calculations](review/WORK.md) give the finite group averages and the obstruction to one possible countable extension. Their [biased-board argument](review/bias.tex) is the source of [Corollary 7.3](bias.tex).
* A comparison of return times first keeps the probabilities away from the endpoints. A finite network on a shift then compares two averages. The equalities for the shift hold almost surely. A fixed configuration exposes the error in imposing them everywhere. The componentwise bounds remain pointwise. See D07 in the [findings](FINDINGS.md) and the [initial review](review/REVIEW-D0.md).
* Sections 8–15 reconstruct the inputs, treat well-founded observation schemes, study stopped reversal and identify cases where uninspected positions may be refreshed. The [core notebook](WORK.md) explains why the bound for integer reports is a minimum and how simultaneous overflow can defeat a cutoff argument. The [checks on D1](review/REVIEW-D1.md) and [D2](review/REVIEW-D2.md) record the later qualifications. [D3](review/REVIEW-D3.md) gives the well-orderable case. Support minima turn an autonomous union into a well-ordered union, to which the section identities already apply. This removes both obstructions of [II, Theorem 1.5](../ii-full-domain/statements.tex) for all infinite well-orderable position sets in ZF.
* [Sections 16–23](applications.tex) treat small sets, null subgroups, influences, sampled tests and prediction games. The [application notebook](applications/WORK.md) and [findings](applications/FINDINGS.md) show why a specified retained row matters. The [A2 check](review/REVIEW-A2.md) precedes the stronger positive-piece argument. A failure of commutation gives a relation with null vertical sections and full horizontal sections on every positive part of one positive set. This yields [Theorem 21.3](review/COMMUTATION.md). Taking [finite powers of the sampler](review/COMMUTATION-POWERS.md) allows a well-founded iteration in Corollary 21.4. The [A3 check](review/REVIEW-A3.md) verifies the incorporation.

## Sources and working versions

[WORK.md](WORK.md) links the earlier manuscripts, including the recovered [sixteen-page proof](../../research/prognostics-revisions/substitution-16pp.tex). The [recovery record](../../research/prognostics-revisions/README.md) identifies the source evidence. The current proof incorporates corrections from the earlier notes. [The source table](FINDINGS.md) identifies all component versions by hash and records the two localized links. The [application inventory](applications/INVENTORY.md) documents A2. The [main inventory](INVENTORY.md) gives the A3 changes and their consumers.

* Main drafts [D0](history/D0-main.tex), [D1](history/D1-main.tex), [D2](history/D2-main.tex) and final [D3](main.tex). The [earlier bias component](history/D0-bias.tex) is retained.
* Applications [A0](applications/history/A0.tex), [A1](applications/history/A1.tex), [A2](applications/history/A2.tex) and final [A3](applications.tex), with work notes at [A0](applications/history/WORK-A0.md) and [A2](applications/history/WORK-A2.md).

The [release manifest](SHA256SUMS) preserves these actual mathematical sources, including the [review inventory](review/INVENTORY.md) and [review findings](review/FINDINGS.md). The present guide is new. No missing mathematical text has been reconstructed for this release. Unsaved intermediate edits and duplicate build products are outside the record. Historical gaps remain as identified in the [earlier archive](../../RESEARCH.md).

## Open problems and further notes

Does autonomous completeness determine the joint law of unrestricted integer reports from their individual laws? Does it suffice for replacement after the first infinite sequence of inspections? The paper proves criteria and necessary conditions on failures. It does not use either open assertion. The real classifier in the last prediction game is a separate assumption.

The [comparison with Paper II](review/BRIDGE.md) checks Corollary 15.4 in §§1–2. Later sections and the [frequency calculations](review/FREQUENCIES.md) investigate how much simultaneous typicality is needed for the column test. They are research notes beyond the claims of the manuscript. A useful test of any proposed improvement is whether the exceptional set can be controlled over all columns at once, with the quantifiers on prescribed codes fixed before the draw.

### Later arguments preserved with this version

These mathematical investigations are subsequent to the D3 + A3 text. Their scope is additional to the verified assertions of the paper.

* [Ordinary frequency limits](review/LIMITS.md) and [a single prescribed word test](review/WORDS.md) sharpen the all-column criterion. [The review](review/WORDS-CHECK.md) checks their relationship with the preceding two notes. The qualification about varying supplied codes in §4 of the original bridge review records the scope of that earlier proof. The later arguments handle the supplied family. [Simultaneous hits](review/HITS.md) analyzes the corresponding zero-one obstruction, dense open tests and endpoint laws. Existence of a nonconstant endpoint law is not assumed.
* [Integer reports and first recurrence](review/RETURN.md) and [raw packet reconstruction](review/RAW.md) separate two invariance questions about geometric labels. See the [mathematical check](review/REVIEW-INTEGER.md). These are reductions. They do not establish that AuC alone implies either invariance.
* [The first limit](review/FIRST-LIMIT.md) studies commands read on independent pilot blocks and the role of squared perturbations. This concerns a specified class of noisy procedures. The [early text](review/FIRST-LIMIT-INITIAL.md) and [inspection review](review/INSPECTION.md) record the explicit labeling by finite histories and the revised discrepancy estimate. The problem for arbitrary deterministic procedures remains open in the manuscript.

The texts are preserved as mathematical working files. The digests in [SHA256SUMS](SHA256SUMS) identify their versions, including the localized bridge link described in the findings. The explanations and comparisons apply only under the hypotheses of the respective notes.

</details>
