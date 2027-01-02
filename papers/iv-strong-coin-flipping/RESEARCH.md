# Research handoff for Part IV

Part IV · 2 January 2027 · 216 pages · Public version 2.1.0

[Manuscript](main.pdf) · [TeX](main.tex) · [Scope](PROJECT.md) · [Verification](INVENTORY.md) · [Findings](FINDINGS.md) · [Research](RESEARCH.md) · [Source history](WORK.md) · [Release](RELEASE.md)

## Why Zermelo grounds suffice

The earlier proof gave a finite selection of axioms from a stronger choice ground. Extracting that finite list did not show that Replacement could be dispensed with. The [obstructions](review/v21/zc-obstacles.md) and [working criterion](history/v21/working/criterion.tex) isolate the problem. In particular the existence of sets coding a fixed few power sets does not itself justify Collection for names.

The [diagram construction](history/v21/working/hull.tex) changes the representation of sets, keeping all copies and comparisons bounded inside the presenting structure. The [forcing calculation](history/v21/working/forcing.tex) and [tests](history/v21/working/applications.tex) bound the further powers that are actually needed. The resulting [argument in §25](bounded.tex) returns to the original Boolean algebra and the actual generic. See the [assembly map](history/V21-SOURCES.tsv) and [IV-Z1–Z7](INVENTORY.md). The [ground-law note](review/v21/zc-real.md) treats a separate question about how much of the transitive ground can be recovered. The [source history](WORK.md) lists each review and its inputs. The [shared guide](../../research/series/README.md) records the limits of the archival selection.

The conclusion concerns the listed tests. Extending the argument to an arbitrary new application would require its own bound or another argument. The notational convention $\mathcal I_\lambda$ in §§26–27 covers every infinite cardinal $\lambda\leq\Theta$ for the prescribed SCFA law. Earlier notebooks may use a different indexing.

This guide covers `prognostics-iv-v2.1.0` and the material carried forward from [Earlier version 1.1.0](history/V1-SOURCES.tsv). The current [manuscript](main.pdf) gives the claims under their final hypotheses. The exploratory notes include abandoned arguments.

## From a specified law to a uniqueness question

The [ordered ideal calculations](../../research/series-2027-continuations/chang/closed-class/ordered-ideal.tex), [quotient argument](../../research/series-2027-continuations/chang/closed-class/ordered-quotients.md) and [high labels](../../research/series-2027-continuations/chang/closed-class/high-labels.md) use earlier conventions. Read them with the explicit SCFA convention in §§26–27. The three all-heads examples separate finite, countable, and well-orderable overwrites. The [calibration record](review/v2/calibration.md) explains the additional hypotheses for simultaneous results.

Begin with [the separator argument](../../research/series-2027-continuations/studies/ii_rep_triage/SECOND-LAW.md). A discrepancy can be amplified to an event invariant under well-orderable changes. Long lists of fresh representatives need not belong to the first model. Passing to lists of **cosets** removes the need for a chosen representative but still requires enlarging the filter. The [original extension calculation](../../research/series-2027-continuations/studies/iv_model/uniqueness/COSET-EXTENSION.md) precedes the [uniqueness proof](../../research/series-2027-continuations/studies/iv_model/uniqueness/COSET-UNIQUENESS.md). The [filter audit](../../research/series-2027-continuations/studies/audit_iv/COSET-FILTER-AUDIT.md) and [independent check of the elementary presentation](../../research/series-2027-continuations/studies/iv_scfa/COSET-REVIEW.md) address distinct issues. The [first width proof](history/v2/earlier/coset-width-v1.tex) was recovered by joining its six original TeX fragments. It matches the digest in the independent review. The final proof incorporates the spare-tag clarification.

The [coset studies](../../research/series-2027-continuations/studies/COSETS.md) include exploratory arguments about extending old laws. They are outside the proof. The main open question is uniqueness on the real sites in the original classifier, followed by the corresponding inner-model problem. A solution by lifting must explain why an arbitrary competitor has an extension with the required closure or establish uniqueness by a different argument.

## Provenance

For the second assembly two working sources were present before their inclusion in the active TeX graph. The inventory records all 23 files. Its root loads 21. Assembly E uses all 28 of its inputs. Assembly I uses all 29, including the ground-theory argument. The maps [earlier sources](history/V1-SOURCES.tsv) and [assemblies A–E](history/V2-SOURCES.tsv) together with [F–I](history/V21-SOURCES.tsv) identify retained and changed TeX by content. [Review inputs](review/INPUTS.tsv) binds the mathematical checks to source files even when the names were reused. [The working record](WORK.md) explains how to read these tables. The [manifest](SHA256SUMS) covers all files of this paper except itself.

The historical texts above are saved mathematical sources or the specifically identified recoveries. A later abstract, check or explanatory guide is editorial material. Old drafts retain the terminology and any errors of their dates. Only the current top-level TeX is operative. Exclusions include conversations, machine logs, external publications, temporary typesetting byproducts and unsaved intermediate edits. Earlier coverage limitations remain as documented. No missing argument has been silently reconstructed.


## Previous record

The text below records v1.1.0 and its predecessors. Its numbering, notation, scope, file references and verdicts are historical. See [the predecessor source map](history/V1-SOURCES.tsv). Current claims and corrections appear above. Earlier identifiers retain their original meanings.

<details><summary>Earlier ledger</summary>

# Strong coin flipping · Research handoff

**Paper IV · versions 1.0.0 and 1.1.0 · 1 January 2027 UTC · `prognostics-iv-v1.1.0`**

## The ideal problem in 1.1.0

[Theorem 25.6](ideals.tex) identifies the greatest translation-invariant ideal inside the prescribed null ideal for each of the indicated closure properties. The inclusion every competitor must satisfy comes from translating one event on one prescribed set of sites. The opposite direction has to handle the event index and the modification simultaneously. Taking the union of individually null inverse images would already require what we are trying to prove.

1. [The selection argument](../../research/series-2027-continuations/studies/ii_laws/after-release/MODEL-SELECTION.md), §§2 and 4, supplies the protected term representation of a witness in the classifier. This is the original working note already in the project. Other constructions considered in that note are outside the present argument.
2. [The countable case](research/ideals/BLOCK-COVERS.md), §2, uses this representation to inspect only countably many sites. It is part of an exploratory note in stronger surroundings. No other assertion of that note enters the proof.
3. [The proof review](research/ideals/OVERWRITE-IDEALS-REVIEW.md) covers the extension to arbitrary infinite well-ordered sizes admitted by the board. The count of nodes gives a bound on the cardinality of the inspected set, with no regularity premise. The review discusses the extension of the joint claim to all infinite subsets of the reals. The paper uses the well-orderable case only.
4. [The first TeX version of §25.1](research/ideals/first-draft.tex) records the proof before separating the displayed definitions and spelling out the singleton case. The [final text](ideals.tex) is the one used in the [inventory](INVENTORY.md). See [F6](FINDINGS.md) for the support and quantifier checks.

The notes and first draft are original texts. The review gives the SHA-256 values of the first two notes and the five earlier TeX files it used. Those five files are unchanged. The [new proof list](PROOF-SOURCES.sha256) and [manifest](SHA256SUMS) identify this release. A remaining question is which other full Fubini laws, without assuming they are the prescribed law, satisfy the same joint assertion.

## Source history

The [first edition](history/V1-SOURCES.tsv) remains at its original tag. Its [source list](history/v1.0.0/PROOF-SOURCES.sha256) uses the earlier [driver](history/v1.0.0/main.tex) and [introduction](history/v1.0.0/intro.tex), with every other TeX input unchanged. The PDF digest there refers to the tagged file. The earlier guide and scope qualifications follow.

Start with [the problem and exact scope](PROJECT.md) and [the manuscript](main.pdf). The [proof inventory](INVENTORY.md) and [findings](FINDINGS.md) track what was checked. For the mathematical development itself, start with [the six working arguments](WORK.md) and [earlier source files](history/). The raw TeX in that directory includes less general statements and abandoned approaches. The [source replay](BUILD.md) locates changed files even when they were renamed between compilations.

## Questions that shaped the proof

The first obstacle was to prescribe the probability of an arbitrary event using only numbers, reals and boards as auxiliary objects. A countable presentation with a distinguished predicate can transfer such formulas. It cannot treat an arbitrary second event as a lower-sort witness. This distinction accounts for two features of the eventual solution.

1. The probability is read from sections of a single simultaneous truth record. Varying a guessed ground separately for each existential witness would leave the candidate computation ambiguous. [W1, W2 and W4](WORK.md) lead to the guarded operations and simultaneous first entries in [the prescription](prescription.tex).
2. Preservation of **all** marginal events appears as an antecedent in the transport assertion. Merely adding a code for the product does not cure the quantifier problem. Instead use sections approaching arbitrary events from inside and take projections of these sections. The projections still suffice for every block. This is the repair in [W3](WORK.md) and [the testing argument](testing.tex).

The next obstacle is changing the universe of events while keeping boards fixed. An arbitrary new disjunction can have a new list of terms. [W5](WORK.md) singles out its scalar values, available in the shared small structure. [W6](WORK.md) distinguishes a single support parameter from having all of its elements. These arguments enter [stability](stability.tex) and [generation](generation.tex).

## Earlier mathematical material in this repository

The following links use the layout of this version of the project. The [source hashes](HISTORY-SOURCES.sha256) pin the indicated texts in the shared source inventory. The working files below retain separate source tables for their own components. Follow [the prior research guide](../../research/prognostics-handoff.md) and [the recovery supplement](../../research/prognostics-revisions/README.md) for earlier versions. The December manuscripts are part of the development. Their assertions are used only through the proofs supplied in this series.

* The [December 22 construction](../fubini-consistency-20261222/fubini-consistency.tex) supplies the antecedent of the real classifier. Compare [the model working notes](research/classifier/WORK.md) for the exact probability algebra, changing supports, full forcing versus symmetric truth, and the smaller descriptions in [smalltruth.tex](smalltruth.tex).
* [Ordinal definability](../../research/orderable-images/ordinal-definability-of-the-fubini-measure.tex), especially the fixed-diagram, continuation, invariant-table and small-truth arguments (roughly lines 86–1382, 1420–1519 and 1573–1786), led to [the current pure-formula proof](pure.tex). The support, shifted array and hereditary-definability arguments were rechecked for the new construction. [A universal sentence](../../research/orderable-images/a-universal-sentence-for-the-real-classifier-model.tex), in particular the calculations at lines 218–1146, is the earlier source for coding and rebasing. The [review reconstruction](../../research/prognostics-review-notes.md) is explicitly reconstructed mathematical material. It has no role as an original manuscript or a proof premise.
* [One finite fragment](../../research/canonical-n/vp-symmetric/scfa-one-finite-fragment-and-the-three-transfers.md), [elementary presentations](../../research/canonical-n/vp-symmetric/scfa-countable-elementary-presentations-and-the-oriented-game.md) and [the local Collection route](../../research/canonical-n/vp-symmetric/scfa-bounded-zermelo-and-local-collection.md) should be compared with [the actual transfer proof](presentations.tex). The last proof uses ordinary finite reflection in a choice ground. It avoids needing a uniform formalization of the proof in a rank-shortened witness theory. The [short calendar](../../research/canonical-n/vp-symmetric/scfa-short-calendar-and-coded-existence.md) and [height comparison](../../research/canonical-n/vp-symmetric/scfa-width-comparison-and-grounds-of-height-omega-plus-omega.md) belong to a separate question about how small a witness one can prescribe.
* Earlier [transfer on old lists](../../research/canonical-n/vp-symmetric/scfa-homogeneity-transfer-elementary-transfer-for-old-wellordered-lists.md), [well-orderable forcing](../../research/canonical-n/vp-symmetric/scfa-homogeneity-transfer-the-prescribed-law-survives-wellorderable-forcing.md) and [inner measure](../../research/canonical-n/vp-symmetric/scfa-homogeneity-transfer-the-prescription-is-exactly-the-old-inner-measure.md) give the starting cases for §26. Read [the new-list argument](WORK.md) together with the precise assumption on how each new event is represented.

## What to read next

|Problem|Development and surviving proof work|
|---|---|
|How is probability evaluated on all events?|[Classifier and small truth](research/classifier/WORK.md), [its original versions and patches](research/classifier/history/), and [measure algebra notes](research/review/WORK.md). The proof of the factor lemma is in [measure.tex](measure.tex).|
|Which applications survive the passage to a fragment?|[Applications](research/applications/WORK.md), [compatibility check](research/COMPATIBILITY.md), [Paper II interface](research/ordinal-review/MASK.md) and [Paper III interface](research/review/LINK-AUDIT.md). The [first assembled version](history/core02/consequences.tex) predates the stronger countable comparison result.|
|What if a real law cannot be sampled?|[Ordinal law development](research/ordinal/WORK.md) and [four proof states](research/ordinal/history/). The early contrapositive argument proves the external-scheme conclusion. The fixed-parameter hereditary-definability argument also works for each sufficiently large fixed fragment. [A further parameter theorem](research/ordinal/wide.tex) is a separate research insert, using the notation of Paper IV and its own extra transfer test.|
|How much may an observer inspect?|[Adaptive experiments](research/adaptive/WORK.md) and [the actual correction](research/adaptive/history/adaptive-v1-v2.patch). The relevant changes distinguish open sites from the unused portion of a sampling bank.|
|What makes the large-cardinal conclusions conditional?|[Extension arguments](research/extensions/WORK.md), [five TeX states](research/extensions/history/), [supplementary check](research/review/REVIEW-IV-EXTENSIONS.md) and [final qualification](research/review/CLOSURE.md). The full class-closure comparison requires additional data. See also [the exploratory continuation](research/extensions/CLOSED-CLASSES.md) on the first omitted countable word, Prikry extensions and obstacles to taking a union. [The sequel on critical shifts](research/extensions/CRITICAL-SHIFTS.md) tests the lifting requirement on a particular marked sequence. Both explorations are unreviewed and outside the chapter claims.|
|Can the hypotheses be weakened?|[Contrasting construction](research/contrast/WORK.md), [its review notes](research/contrast-review/WORK.md) and [the marked extension](research/marked/WORK.md). These also provide alternatives to the classifier for testing stronger conjectures.|

## Source chronology and gaps

* [The first core](history/core01/) includes a partial version of the presentation proof and an earlier version of the universal basis test. [The second core](history/core02/) contains the first application drafts, the introduction before and after the presentation correction, and the driver of the 116-page assembly.
* [Assemblies 0–9](history/) are identified by the ten `assembly-*.sha256` lists. Assemblies 1 and 2 add the contrasting constructions. Assembly 3 includes the adaptive proof. Assemblies 4 and 5 refine the presentation. Assemblies 6 and 7 include G1 and G2. Assembly 8 includes G4, a section-orientation clarification, the retained cardinal for the weakened canonical-model remark and the revised opening. Assembly 9 and the [first release inputs](history/v1.0.0/PROOF-SOURCES.sha256) successively remove duplicated words in two references to the matching lemma. Earlier review hashes continue to refer to the earlier states.
* This guide and the W notes were prepared for the current release. They explain mathematical choices and preserve usable alternative arguments. The earlier files linked above and the TeX snapshots are the surviving research texts. No attempt has been made to recreate missing scratch work or every keystroke. The superseded PDFs are identified by digest where recorded. Their TeX sources are preserved. No proof step depends on recovery of a PDF. Refer to each component's working notes for qualifications on inherited material. Source edits and separate reconstructions in the predecessor handoff retain their original designations. Unshareable inputs and third-party files are excluded. No claimed implication depends on such a file.

Two natural further problems are to determine the exact strength of full ZFC presentations and to obtain the proper-class closure conclusion under a stated standard large-cardinal hypothesis without the extra diagram. A proof that two board laws agree on every event would also require more than the countable marginal and prognostic uniqueness results. The last appendix gives a concrete reason to keep the scope of any such uniqueness assertion explicit.

</details>
