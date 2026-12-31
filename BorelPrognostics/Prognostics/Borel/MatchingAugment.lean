import Prognostics.Borel.MatchingFlip
import Prognostics.Borel.MatchingRepeat
import Prognostics.Borel.MatchingSchedule

/-!
# Measure-independent Borel matching on the Cantor cube

The inner repeated search removes all short augmentations almost everywhere
for each invariant law. The outer search has a geometric bound at every bias
for which the graph expands.
-/

open MeasureTheory Set
noncomputable section
namespace Prognostics.Borel

open Matching

/-- The quantitative input used to produce a simultaneous Borel matching. -/
theorem augmentingMatchings : AugmentingMatchings := by
  intro W hw A B hA hB
  obtain ⟨M, hM⟩ := Partial.schedule hA hB hw
    (Partial.improve hA hB (Partial.augment hA hB))
  refine ⟨M, ?_⟩
  intro p _ _ _ he hf hr
  exact ⟨4, 1 / 2, by norm_num, hM p he hf hr⟩

/-- On a finite symmetric graph one Borel matching is perfect modulo each
Bernoulli law satisfying equal masses and two-sided expansion. No intersection
of an uncountable family of conull sets is used. -/
theorem simultaneous_bern_matching {W : Finset Move} (hw : ∀ π ∈ W, π.symm ∈ W)
    {A B : Event} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∃ M : Partial W A B, ∀ p : Bias, bern p A = bern p B →
      Expands (bern p) W A B → Expands (bern p) W B A →
      bern p (A \ M.source) = 0 ∧ bern p (B \ M.target) = 0 := by
  obtain ⟨M, hM⟩ := Partial.schedule hA hB hw
    (Partial.improve hA hB (Partial.augment hA hB))
  refine ⟨Partial.limit M, ?_⟩
  intro p he hf hr
  have hl := Partial.measure_unmatched_limit M
    (Partial.summable_bad M (r := 1/2) (C := 4) (by norm_num) (hM p he hf hr))
  refine ⟨hl, ?_⟩
  have hm := (Partial.limit M).measure_source_eq_target (bern p)
    (fun π _ _ h => bern_preimage p π.injective h)
  rw [measure_diff (Partial.limit M).source_subset (Partial.limit M).source_meas.nullMeasurableSet
    (measure_ne_top _ _), hm, he] at hl
  rw [measure_diff (Partial.limit M).target_subset (Partial.limit M).target_meas.nullMeasurableSet
    (measure_ne_top _ _)]
  exact hl

end Prognostics.Borel
