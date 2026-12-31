import Prognostics.Borel.NullComplete
import Prognostics.Borel.SelectionDominance

/-!
# The null ideal and the empirical bias

These corollaries use the nullity theorem and independent repetitions.
None of them requires the comparison theorem via expansion and matching.
-/

open MeasureTheory Set
noncomputable section
namespace Prognostics.Borel

variable {r : Ranking}

/-- An event is null in every section order precisely when it has zero
probability at every bias. -/
theorem section_null_iff_bern_null {E : Event} (hE : MeasurableSet E) :
    (∀ r : Ranking, SectionOrder r → Null r E) ↔ ∀ p : Bias, bern p E = 0 := by
  refine ⟨fun h p => ?_, fun h _ hr => hr.universalNullity hE h⟩
  have hz : bern p E ≤ bern p ∅ := h (bernOrder p) (bern_prognostic p).toSectionOrder
  rwa [measure_empty, nonpos_iff_eq_zero] at hz

namespace SectionOrder
variable (hr : SectionOrder r)
include hr

/-- The active empirical frequencies determine every null comparison. -/
theorem nullProfile : NullProfile r {p : Bias | ¬ Null r (frequencySet p)} :=
  hr.nullProfile_of_universalNullity hr.universalNullity

theorem null_fiber_iff {E : Event} (hE : MeasurableSet E) (p : Bias) :
    Null r (E ∩ frequencySet p) ↔ Null r (frequencySet p) ∨ bern p E = 0 := by
  constructor
  · intro h
    by_cases hp : Null r (frequencySet p)
    · exact .inl hp
    have h₀ := (hr.nullProfile.null_iff (hE.inter (measurableSet_frequencySet p))).mp h p hp
    rw [measure_inter_conull (ae_iff.mp (frequencySet_ae p))] at h₀
    exact .inr h₀
  · rintro (hp | h)
    · exact hr.null_mono (hE.inter (measurableSet_frequencySet p))
        (measurableSet_frequencySet p) inter_subset_right hp
    · exact UniversalNullity.localize hr.universalNullity hE h

/-- An uncountable collection of null fibers may be combined for a single
Borel event without asserting closure under arbitrary unions. -/
theorem null_iff_fibers {E : Event} (hE : MeasurableSet E) :
    Null r E ↔ ∀ p : Bias, Null r (E ∩ frequencySet p) := by
  refine ⟨fun hn p => hr.null_mono (hE.inter (measurableSet_frequencySet p))
    hE inter_subset_left hn, ?_⟩
  intro h
  exact (hr.nullProfile.null_iff hE).mpr fun p hp =>
    ((hr.null_fiber_iff hE p).mp (h p)).resolve_left hp

/-- Nullity is preserved and reflected by every injective coordinate
selection, also when only finitely many coordinates are omitted. -/
theorem null_pullback_iff {t : ℕ → ℕ} (ht : Function.Injective t)
    {E : Event} (hE : MeasurableSet E) : Null r (rho t ⁻¹' E) ↔ Null r E :=
  hr.null_preimage_iff_of_universalNullity hr.universalNullity ht hE

/-- A union of countably many row events is null exactly when each original
event is null. There is no disjointness assumption on the selected rows. -/
theorem null_rows_iff {ι : Type*} [Countable ι] {t : ι → ℕ → ℕ}
    (ht : ∀ i, Function.Injective (t i)) {E : ι → Event} (hE : ∀ i, MeasurableSet (E i)) :
    Null r (⋃ i, rho (t i) ⁻¹' E i) ↔ ∀ i, Null r (E i) := by
  have hm (i : ι) := measurable_rho (t i) (hE i)
  constructor
  · intro hn i
    exact (hr.null_pullback_iff (ht i) (hE i)).mp
      (hr.null_mono (hm i) (MeasurableSet.iUnion hm)
        (subset_iUnion (fun j => rho (t j) ⁻¹' E j) i) hn)
  · intro hn
    exact hr.null_iUnion_of_universalNullity hr.universalNullity hm fun i =>
      (hr.null_pullback_iff (ht i) (hE i)).mpr (hn i)

theorem null_frequency_disagreement {ι : Type*} [Countable ι] {t : ι → ℕ → ℕ}
    (ht : ∀ i, Function.Injective (t i)) : Null r (frequencyAgreeAll t)ᶜ :=
  UniversalNullity.null_disagreementAll hr.universalNullity ht

theorem nonnull_frequency_iff_respects (p : Bias) :
    ¬ Null r (frequencySet p) ↔
      ∀ {E F : Event}, MeasurableSet E → MeasurableSet F → r E F → bern p E ≤ bern p F :=
  (hr.respects_iff_nonnull hr.universalNullity p).symm

theorem total_implies_weakIndependence (ht : TotalOnBorel r) : WeakIndependence r :=
  hr.weakIndependence_of_total hr.universalNullity ht

end SectionOrder

/-- One bias describes the empirical law, all null events, and respects
every Borel comparison. This statement makes no converse claim about
arbitrary comparisons. -/
theorem Prognostic.unique_empirical_law (hr : Prognostic r) :
    ∃! p : Bias, Null r (frequencySet p)ᶜ ∧
      (∀ {E : Event}, MeasurableSet E → (Null r E ↔ bern p E = 0)) ∧
      (∀ {E F : Event}, MeasurableSet E → MeasurableSet F → r E F → bern p E ≤ bern p F) := by
  obtain ⟨p, ⟨hcon, hnull⟩, hu⟩ := hr.null_bias hr.toSectionOrder.universalNullity
  have hp : ¬ Null r (frequencySet p) := by
    rw [hnull (measurableSet_frequencySet p), bern_frequencySet_self]
    exact one_ne_zero
  refine ⟨p, ⟨hcon, hnull, (hr.toSectionOrder.nonnull_frequency_iff_respects p).mp hp⟩, ?_⟩
  exact fun q hq => hu q ⟨hq.1, hq.2.1⟩

end Prognostics.Borel
