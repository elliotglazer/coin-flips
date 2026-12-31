import Prognostics.Borel.MatchingOrder
import Prognostics.Borel.MassSplit
import Prognostics.Borel.MatchingAugment
import Prognostics.Borel.ExpansionIntegral

/-!
# Universal comparison from universal nullity

The proof factors through simultaneous profile selection, symmetric bisection and
a single finite Borel matching. The geometric expansion and quantitative
augmentation bounds are proved separately and applied here.
-/

namespace Prognostics.Borel

theorem Matching.canSplit : Matching.CanSplit := prescribed_split

namespace SectionOrder
variable {r : Ranking} (hr : SectionOrder r)

include hr

/-- A dominated profile is represented by a subset. Thus agreement on equal profiles
already forces agreement on every pointwise weak inequality. -/
theorem comparison_of_equal_profiles
    (h : ∀ {E F : Event}, MeasurableSet E → MeasurableSet F →
      (∀ p : Bias, bern p E = bern p F) → Tied r E F) :
    UniversalComparison r := by
  intro E F hE hF hle
  obtain ⟨K, hK, hKF, he⟩ := prescribed_profile hF hE hle
  exact hr.trans hE hK hF (h hK hE he).2 (hr.mono hK hF hKF)

theorem equal_profiles (hn : UniversalNullity r) {E F : Event}
    (hE : MeasurableSet E) (hF : MeasurableSet F)
    (heq : ∀ p : Bias, bern p E = bern p F) : Tied r E F :=
  hr.equal_profiles_of_split hn uniformExpansion augmentingMatchings Matching.canSplit hE hF heq

theorem universalComparison (hn : UniversalNullity r) : UniversalComparison r :=
  hr.comparison_of_equal_profiles (hr.equal_profiles hn)

theorem spreadable_of_matching (hn : UniversalNullity r) : Selection r := by
  intro t ht E hE
  exact hr.equal_profiles hn hE (hE.preimage (measurable_rho _))
    fun p => (bern_preimage p ht hE).symm

theorem universalComparison_iff_nullity : UniversalComparison r ↔ UniversalNullity r := by
  refine ⟨?_, hr.universalComparison⟩
  intro hc E hE hz
  exact hc hE MeasurableSet.empty fun p => by rw [hz p, MeasureTheory.measure_empty]

end SectionOrder
end Prognostics.Borel
