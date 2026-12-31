# Lean development alongside the Borel paper

[Original distribution](../../BorelPrognostics.zip) · [Released project](../../BorelPrognostics/README.md) · [Historical module inventory](ORIGINS.tsv) · [Declaration audit](../../verification/lean/README.md)

## Which files are which

The source is the [29–30 December study, imported 31 December](https://github.com/elliotglazer/prognostics/tree/07d67339c0e4601ef35cef5a06451d22f65e6686/research/study-2026-12-29). The study started with the [1 December manuscript at its recorded revision](https://github.com/elliotglazer/prognostics/blob/fbb9bc4034ceee8e96608a04a60c2711c0abc6f0/outputs/prognostics-weak-independence-2026-12-01/prognostics.tex#L72-L161). The [earlier Borel sections](../december/borel-sections.tex.txt) are here as well. The standalone 21-page paper is a later presentation and explicitly addresses ZF.

The original ZIP contains 93 proof modules under the Borel namespace, two library entry points, one example, one audit and six support files. All 97 Lean files agree byte for byte with the corresponding members of [the build snapshot](https://github.com/elliotglazer/prognostics/blob/07d67339c0e4601ef35cef5a06451d22f65e6686/research/study-2026-12-29/snapshots/borel-project.zip) (SHA-256 `3d73210adf10e377a0a08af63bc688c8dba49322a5b38bb7827967527b514ba1`). The historical axiom output is embedded in [Verification.txt](../../BorelPrognostics/Verification.txt). No machine-specific dependency overrides are needed. Comparison with the larger working tree matched 95 files there. The released example and top-level aggregate come from the ZIP, which is authoritative for this edition.

## Two routes to nullity

- [NullComplete](../../BorelPrognostics/Prognostics/Borel/NullComplete.lean) uses a measurable cluster bias, a [quota construction](../../BorelPrognostics/Prognostics/Borel/NullQuota.lean) and [allocation on finite orbits](../../BorelPrognostics/Prognostics/Borel/CompressionAllocation.lean). This establishes the needed compression for this action without the general Borel result.
- [MassRoute](../../BorelPrognostics/Prognostics/Borel/MassRoute.lean) uses [exchangeability](../../BorelPrognostics/Prognostics/Borel/LawDeFinetti.lean) and [specialized compression](../../BorelPrognostics/Prognostics/Borel/MassNadkarni.lean). Its statement is confined to the finite-permutation action on this board. The routes share supporting lemmas.
- [Matching](../../BorelPrognostics/Prognostics/Borel/Matching.lean) proves comparison given universal nullity. [Representation](../../BorelPrognostics/Prognostics/Borel/Representation.lean) uses finite splitting against a strict mass gap and a single diagonal event. This is an alternative to the particular positive-part calculation in the 21-page text. Both yield [the same classification](../../BorelPrognostics/Prognostics/Borel/Characterization.lean).

## Additional sources

The material below is from the same revision, outside the original ZIP. [ORIGINS.tsv](ORIGINS.tsv) binds the original paths, Git objects and SHA-256 values. The files retain their original bytes. The 27 modules develop results adjacent to the theorem. The 10 probes are earlier experiments and some contain deliberately exploratory queries. They carry no claim that every query succeeds. The release does not import this directory.

| Module | Subject |
|---|---|
| [CalcSupported](Prognostics/Borel/CalcSupported.lean) | Comparisons on a proper coordinate support |
| [FrequencyAgreement](Prognostics/Borel/FrequencyAgreement.lean) | Agreement of empirical biases |
| [FrequencyExchangeable](Prognostics/Borel/FrequencyExchangeable.lean) | Canonical representation of exchangeable probability laws |
| [FrequencyInvariant](Prognostics/Borel/FrequencyInvariant.lean) | Invariant events and empirical bias |
| [FrequencyMask](Prognostics/Borel/FrequencyMask.lean) | Two sparse exceptional events for agreement of frequencies |
| [FrequencyMerge](Prognostics/Borel/FrequencyMerge.lean) | Combining two empirical frequencies |
| [FrequencyMixture](Prognostics/Borel/FrequencyMixture.lean) | Identifiability and localization of Bernoulli mixtures |
| [FrequencyNullLaws](Prognostics/Borel/FrequencyNullLaws.lean) | Which Bernoulli null ideals come from one probability law? |
| [FrequencyRanking](Prognostics/Borel/FrequencyRanking.lean) | Selection for countably additive laws |
| [FrequencySparse](Prognostics/Borel/FrequencySparse.lean) | Agreement from sparse nullity alone |
| [MassIntervals](Prognostics/Borel/MassIntervals.lean) | Open cuts for nonatomic measures with a real-valued coordinate |
| [MassOpen](Prognostics/Borel/MassOpen.lean) | Countably many disjoint open sets with specified Bernoulli masses |
| [MassProfile](Prognostics/Borel/MassProfile.lean) | Which functions are Bernoulli profiles of Borel subevents? |
| [NullConsequences](Prognostics/Borel/NullConsequences.lean) | The null ideal and the empirical bias |
| [NullFubini](Prognostics/Borel/NullFubini.lean) | Weak independence and the Fubini property of the null ideal |
| [OrbitLimit](Prognostics/Borel/OrbitLimit.lean) | Subsequence limits of the finite permutation orbit measures |
| [OrbitLimitContinuity](Prognostics/Borel/OrbitLimitContinuity.lean) | Continuity of clopen test probabilities on the bias interval |
| [OrbitLimitWeak](Prognostics/Borel/OrbitLimitWeak.lean) | Weak limits of the uniform measures on finite prefix orbits |
| [OrbitSampling](Prognostics/Borel/OrbitSampling.lean) | Finite orbit sampling for arbitrary cylinders |
| [OrbitSamplingHeads](Prognostics/Borel/OrbitSamplingHeads.lean) | Finite sampling on prefix orbits |
| [RepresentationNull](Prognostics/Borel/RepresentationNull.lean) | Classification of the null ideal before comparison |
| [RepresentationTrials](Prognostics/Borel/RepresentationTrials.lean) | Two independent searches through a countable family |
| [SelectionDominance](Prognostics/Borel/SelectionDominance.lean) | Probability bounds before full representation |
| [SelectionLimit](Prognostics/Borel/SelectionLimit.lean) | A limiting obstruction to comparisons |
| [SelectionNull](Prognostics/Borel/SelectionNull.lean) | A unique bias for the null ideal before any probability comparison theorem |
| [SelectionTrials](Prognostics/Borel/SelectionTrials.lean) | Repetition of event tests |
| [SparseSingle](Prognostics/Borel/SparseSingle.lean) | A single sparse null superset |

### Original research probes

- [scratch/calculus/audit.lean](scratch/calculus/audit.lean)
- [scratch/calculus/auditSupported.lean](scratch/calculus/auditSupported.lean)
- [scratch/law/audit.lean](scratch/law/audit.lean)
- [scratch/mass/Audit.lean](scratch/mass/Audit.lean)
- [scratch/mass/OrbitProbe.lean](scratch/mass/OrbitProbe.lean)
- [scratch/representation/Audit.lean](scratch/representation/Audit.lean)
- [scratch/root/MatchProbe.lean](scratch/root/MatchProbe.lean)
- [scratch/selection/SelectionAudit.lean](scratch/selection/SelectionAudit.lean)
- [scratch/slln/OrbitProbe.lean](scratch/slln/OrbitProbe.lean)
- [scratch/sparse/Audit.lean](scratch/sparse/Audit.lean)

## Limits and continuation

The working directory also contained two Borel-namespaced files about the interpretation of tests in a forcing model, CalcFair and CalcFairBits. They import a different project. They and the larger measured-extension, fair-section and forcing developments, machine-specific paths, internal task assignments, caches and operational logs are excluded. One scratch audit duplicated [AuditBorel.lean](../../BorelPrognostics/AuditBorel.lean) exactly. The selected exploratory files are not a claim to preserve every temporary check made by the study.

To resume the formal side, start with the [released theorem file](../../BorelPrognostics/Prognostics/Borel/Characterization.lean). For the null-ideal route compare [RepresentationNull](Prognostics/Borel/RepresentationNull.lean) with [SelectionNull](Prognostics/Borel/SelectionNull.lean). For the invariant quotient in Corollary 8.9 start with [FrequencyInvariant](Prognostics/Borel/FrequencyInvariant.lean). The separate proof obligation about codability without ambient countable choice is explained at C1 in [the mathematical ledger](../../verification/ARGUMENT.md).

## Check of the working modules

The [companion instructions](../../verification/COMPUTATIONS.md) give the steps to compile all 27 modules over the pinned project in a temporary directory. The [recorded module counts](../../verification/lean/checks.txt) distinguish the separate working modules from the two entry points and 93 proof files of the original distribution. The ten exploratory files are preserved as research history.
