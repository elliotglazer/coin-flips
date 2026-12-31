# Borel prognostics in Lean

This project proves the Bernoulli characterization in the [prognostics manuscript](https://github.com/elliotglazer/prognostics/blob/fbb9bc4034ceee8e96608a04a60c2711c0abc6f0/outputs/prognostics-weak-independence-2026-12-01/prognostics.tex#L72-L161). The proof starts with the six order axioms. It assumes neither probability representation nor total comparison.

## Check the result

The project pins Lean 4.30.0 and Mathlib at `c5ea00351c28e24afc9f0f84379aa41082b1188f`. From this directory with Lean and Lake available, run

```sh
lake exe cache get
lake build
lake env lean Example.lean
lake env lean AuditBorel.lean
```

The first command downloads the Mathlib build cache. The supplied manifest pins the dependency revisions. The final command prints the hypotheses, conclusions and transitive axiom dependencies of the main results. It should report only `propext`, `Classical.choice` and `Quot.sound`.

## Main statements

The definitions are in [Basic.lean](Prognostics/Borel/Basic.lean). The entry point is [Characterization.lean](Prognostics/Borel/Characterization.lean). All the following names are in `Prognostics.Borel`.

```lean
import Prognostics.Borel.Characterization
open Prognostics.Borel
noncomputable section

example (r : Ranking) :
    Prognostic r ↔ ∃! p : Bias, ∀ {E F : Event}, MeasurableSet E → MeasurableSet F →
      (r E F ↔ bern p E ≤ bern p F) :=
  prognostic_iff r

example : Bias ≃ BorelPrognostic := bernoulliEquiv
```

A board is a sequence of bits. A bias is a real number in the closed interval [0,1]. The measure `bern p` is the infinite product of independent coins with probability p of true. The product σ-algebra is Borel by `board_measurableSpace_eq_borel`.

A ranking is written as a predicate on two sets. Every axiom and comparison in the characterization is restricted to measurable events. The equivalence `bernoulliEquiv` takes literal restrictions to the subtype of Borel events, so arbitrary values elsewhere disappear. Positivity makes `r E ∅` equivalent to a tie with the empty event. [SelectionSupport.lean](Prognostics/Borel/SelectionSupport.lean) proves that the even and odd pullbacks used in weak independence are equivalent to the manuscript's support formulation.

| Lean declaration | Conclusion |
| --- | --- |
| `prognostic_iff` | The six axioms hold exactly for comparisons by a unique Bernoulli product. |
| `bernoulliEquiv_apply`, `bernoulliEquiv_inverse` | The forward and inverse maps compare every pair of Borel events as claimed. |
| `sectionOrder_iff`, `sectionPreorders` | With just positivity, cancellation, permutation invariance and the section rule, each preorder is comparison at every bias in an arbitrary unique set. Enlarging that set removes comparisons. |
| `empirical_identification` | The selected bias is the unique nonnull limiting-frequency event. Its complement is null. |
| `without_nontriviality` | Dropping nontriviality adds only the relation that ties every pair. |

## Proof map

1. **Universal nullity.** [NullComplete.lean](Prognostics/Borel/NullComplete.lean) proves that a Borel event null for every bias is null for every section preorder. On the finite-permutation saturation, a measurable choice of a cluster point of the empirical frequencies supplies a bias even for sequences with no limiting frequency. A prefix cover at that bias gives small quotas. Finite orbit counts then allow two copies to be allocated to distinct targets in the same orbit. The proof first uses this on coordinate copies with spare room. A sparse cover and the section rule bring the result back to the original board.
2. **Universal comparison.** [Matching.lean](Prognostics/Borel/Matching.lean) reduces pointwise domination to equality of bias profiles by cutting out a subset of prescribed mass. A symmetric split reduces the equal case to a finite graph of coordinate moves. [ExpansionIntegral.lean](Prognostics/Borel/ExpansionIntegral.lean) gives one list of permutations that expands sets for every interior bias. The proof uses orthogonal products of centered bits. [MatchingRepeat.lean](Prognostics/Borel/MatchingRepeat.lean) controls the cost of relabelling by the increase in matched mass. The limiting Borel matching is chosen before the bias. The unmatched exceptions are null for every bias, and the endpoint laws are handled separately.
3. **Representation.** [Representation.lean](Prognostics/Borel/Representation.lean) recovers the representing set as the biases whose limiting-frequency events are nonnull. A strict numerical reversal at one of those biases would force that event to be null by finite splitting and cancellation. In the reverse direction, a single Borel event comparing the two empirical frequencies lets the section rule combine the comparisons.
4. **One bias.** [SelectionCharacterization.lean](Prognostics/Borel/SelectionCharacterization.lean) shows how weak independence rules out two distinct surviving frequencies. Nontriviality rules out an empty set. [Law.lean](Prognostics/Borel/Law.lean) proves the converse directly from the product laws.

[MassRoute.lean](Prognostics/Borel/MassRoute.lean) supplies a second proof of the nullity step and the same final characterization. It uses [de Finetti's representation](Prognostics/Borel/LawDeFinetti.lean) and a [compression criterion](Prognostics/Borel/MassNadkarni.lean) proved for the finite-permutation action. The routes share the finite allocation and comparison arguments. The compression result is specific to this action.

The results concern Borel events on countably many bits. The question about rankings of all subsets of larger boards is separate.
