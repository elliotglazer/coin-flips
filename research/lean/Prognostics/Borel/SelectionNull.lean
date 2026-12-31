import Prognostics.Borel.SelectionNullProfile
import Prognostics.Borel.RepresentationNull

/-!
# A unique bias for the null ideal before any probability comparison theorem

Universal nullity suffices for the empirical and null-ideal conclusions of the
characterization. The full comparison statement has a separate proof and hypotheses.
-/

namespace Prognostics.Borel

variable {r : Ranking}

theorem SectionOrder.nullProfile_of_universalNullity (hr : SectionOrder r)
    (hu : UniversalNullity r) :
    NullProfile r {p : Bias | ¬ Null r (frequencySet p)} :=
  ⟨fun hE => hr.null_iff_frequency_of_universalNullity hu hE⟩

theorem Prognostic.existsUnique_nullProfile (hr : Prognostic r) (hu : UniversalNullity r) :
    ∃! p : Bias, NullProfile r {p} :=
  (hr.toSectionOrder.nullProfile_of_universalNullity hu).existsUnique_bias hr

/-- Only the null comparisons and the empirical bias are asserted here. -/
theorem Prognostic.null_bias (hr : Prognostic r) (hu : UniversalNullity r) :
    ∃! p : Bias, Null r (frequencySet p)ᶜ ∧
      ∀ {E : Event}, MeasurableSet E → (Null r E ↔ bern p E = 0) := by
  obtain ⟨p, hp, huniq⟩ := hr.existsUnique_nullProfile hu
  refine ⟨p, ⟨hp.singleton_frequency_conull, fun hE => hp.singleton_null_iff hE⟩, ?_⟩
  rintro q ⟨_, hq⟩
  apply huniq
  constructor
  intro E hE
  rw [hq hE]
  simp

end Prognostics.Borel
