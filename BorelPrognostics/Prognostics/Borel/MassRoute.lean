import Prognostics.Borel.MassNadkarni
import Prognostics.Borel.LawDeFinetti
import Prognostics.Borel.Nullity
import Prognostics.Borel.Matching
import Prognostics.Borel.SelectionCharacterization

/-! # Borel classification via exchangeability and orbit compression

This route follows the proof through de Finetti's representation and the
compression implication for the finite permutation action. Both inputs
are theorems. The nullity argument is independent of the alternative
construction using parametric covers of null events.
-/

namespace Prognostics.Borel.ViaExchangeability

variable {r : Ranking}

theorem universal_nullity (hr : SectionOrder r) : UniversalNullity r :=
  hr.universalNullity_of_aux (hr.aux_null nadkarni_hyperfinite deFinetti)

theorem universal_comparison (hr : SectionOrder r) : UniversalComparison r :=
  hr.universalComparison (universal_nullity hr)

/-- All section preorders on Borel events are uniquely indexed by sets
of biases, without any regularity requirement on the indexing set. -/
theorem sectionOrder_iff : SectionOrder r ↔ ∃! P : Set Bias, Represents r P := by
  constructor
  · intro hr
    exact hr.existsUnique_represents (universal_comparison hr)
  · rintro ⟨P, hP, _⟩
    exact hP.sectionOrder

/-- Weak independence and nontriviality select exactly one bias. -/
theorem prognostic_iff :
    Prognostic r ↔ ∃! p : Bias, ∀ {E F : Event}, MeasurableSet E → MeasurableSet F →
      (r E F ↔ bern p E ≤ bern p F) := by
  constructor
  · intro hr
    exact hr.bernoulli_characterization (universal_comparison hr.toSectionOrder)
  · rintro ⟨p, hp, _⟩
    have h : Represents r {p} := by
      intro E F hE hF
      rw [hp hE hF]
      simp
    exact h.prognostic

end Prognostics.Borel.ViaExchangeability
