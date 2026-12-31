import Prognostics.Borel.FrequencyInvariant
import Prognostics.Borel.Law

/-!
# Selection for countably additive laws

A probability law whose numerical order is a section order is already
Bernoulli. This special case requires neither compression nor expansion.
The same conclusion holds if only the null events of an exchangeable law
are represented, provided the weak independence axiom holds.
-/

open MeasureTheory Set
noncomputable section
namespace Prognostics.Borel

/-- Comparison by a single countably additive law. -/
def measureOrder (μ : Measure Board) : Ranking := fun E F => μ E ≤ μ F

theorem measureOrder_exchangeable {μ : Measure Board} (h : SectionOrder (measureOrder μ)) :
    Exchangeable μ := by
  intro σ E hE
  exact le_antisymm (h.perm σ.val hE).2 (h.perm σ.val hE).1

namespace Exchangeable

variable {μ : Measure Board} [IsProbabilityMeasure μ]

theorem even_mass (hμ : Exchangeable μ) {E : Event} (hE : MeasurableSet E) :
    μ (even ⁻¹' E) = μ E :=
  hμ.preimage_rho (t := fun n => 2 * n) (by intro i j h; dsimp at h; omega) hE

theorem odd_mass (hμ : Exchangeable μ) {E : Event} (hE : MeasurableSet E) :
    μ (odd ⁻¹' E) = μ E :=
  hμ.preimage_rho (t := fun n => 2 * n + 1) (by intro i j h; dsimp at h; omega) hE

/-- Testing the same set of biases on both halves gives the same answer
almost surely, for every exchangeable law. -/
theorem ae_halves_biasEvent (hμ : Exchangeable μ) (D : Set Bias) :
    even ⁻¹' biasEvent D =ᵐ[μ] odd ⁻¹' biasEvent D := by
  let t (b : Bool) (n : ℕ) := if b then 2 * n else 2 * n + 1
  have ht (b : Bool) : Function.Injective (t b) := by
    intro i j hij
    cases b <;> simp [t] at hij <;> omega
  filter_upwards [hμ.ae_frequencyAgreeAll ht] with x hx
  obtain ⟨p, _, hp⟩ := hx
  have hf {y : Board} (hy : y ∈ frequencySet p) : y ∈ biasEvent D ↔ p ∈ D := by
    rw [biasEvent_eq, mem_inter_iff, mem_preimage, estimate_of_mem_frequencySet hy]
    exact and_iff_right (mem_frequencyDomain_iff.mpr ⟨p, hy⟩)
  exact propext ((hf (y := even x) (hp true)).trans (hf (y := odd x) (hp false)).symm)

omit [IsProbabilityMeasure μ] in
private theorem transfer_columns (h : SectionOrder (measureOrder μ)) {A B F : Event}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hF : MeasurableSet F)
    (hab : μ A ≤ μ B) :
    μ (even ⁻¹' A ∩ odd ⁻¹' F) ≤ μ (even ⁻¹' B ∩ odd ⁻¹' F) := by
  apply h.cong ((measurable_even hA).inter (measurable_odd hF))
    ((measurable_even hB).inter (measurable_odd hF))
  intro y
  by_cases hy : y ∈ F
  · simpa [measureOrder, sect, hy] using hab
  · simp [measureOrder, sect, hy]

private theorem zero_of_halves (hμ : Exchangeable μ)
    (h : SectionOrder (measureOrder μ)) {E : Event}
    (hE : MeasurableSet E) (ha : even ⁻¹' E =ᵐ[μ] odd ⁻¹' E) (hle : μ E ≤ μ Eᶜ) :
    μ E = 0 := by
  have hm : μ (even ⁻¹' E ∩ odd ⁻¹' E) = μ E := by
    refine (measure_congr ?_).trans (hμ.odd_mass hE)
    filter_upwards [ha] with x hx
    exact propext ⟨fun h => h.2, fun h => ⟨Eq.mpr hx h, h⟩⟩
  have hz : μ (even ⁻¹' Eᶜ ∩ odd ⁻¹' E) = 0 := by
    refine measure_mono_null ?_ (ae_eq_set.mp ha).2
    exact fun _ hx => ⟨hx.2, hx.1⟩
  exact nonpos_iff_eq_zero.mp (hm.symm.le.trans
    ((transfer_columns h hE hE.compl hE hle).trans hz.le))

/-- A positive set seen identically on the two halves cannot be smaller than
its complement in a numerical section order. Applying this to the smaller
of a set and its complement yields the zero-one law on empirical events. -/
theorem existsUnique_bern_of_section (hμ : Exchangeable μ)
    (h : SectionOrder (measureOrder μ)) : ∃! p : Bias, μ = bern p := by
  apply hμ.existsUnique_bern_of_bias_zero_one
  intro D hD
  have hE := measurableSet_biasEvent hD
  have ha := hμ.ae_halves_biasEvent D
  rcases le_total (μ (biasEvent D)) (μ (biasEvent D)ᶜ) with hle | hle
  · exact Or.inl (hμ.zero_of_halves h hE ha hle)
  · right
    apply (prob_compl_eq_zero_iff hE).mp
    exact hμ.zero_of_halves h hE.compl (ae_eq_set_compl_compl.mpr ha)
      (by rwa [compl_compl])

/-- If a ranking agrees only on null events with an exchangeable law, its
weak independence already characterizes when the law is a product. -/
theorem weakIndependence_iff_unique_bern (hμ : Exchangeable μ)
    {r : Ranking} (hr : ∀ {E : Event}, MeasurableSet E → (Null r E ↔ μ E = 0)) :
    WeakIndependence r ↔ ∃! p : Bias, μ = bern p := by
  constructor
  · intro hw
    apply hμ.existsUnique_bern_of_bias_zero_one
    intro D hD
    have hE := measurableSet_biasEvent hD
    have hE' := measurable_even hE
    have hF' := measurable_odd hE.compl
    have ha := hμ.ae_halves_biasEvent D
    have hz : Null r (even ⁻¹' biasEvent D ∩ odd ⁻¹' (biasEvent D)ᶜ) :=
      (hr (hE'.inter hF')).mpr (ae_eq_set.mp ha).1
    rcases hw hE hE.compl hz with he | ho
    · exact Or.inl ((hμ.even_mass hE).symm.trans ((hr hE').mp he))
    · exact Or.inr ((prob_compl_eq_zero_iff hE).mp
        ((hμ.odd_mass hE.compl).symm.trans ((hr hF').mp ho)))
  · rintro ⟨p, hp, _⟩ E F hE hF hn
    have hE' := measurable_even hE
    have hF' := measurable_odd hF
    have hz := (hr (hE'.inter hF')).mp hn
    rw [hp, bern_even_odd p hE hF, mul_eq_zero] at hz
    rwa [hr hE', hr hF', hp, bern_even p hE, bern_odd p hF]

end Exchangeable

/-- In the countably additive setting weak independence is automatic once
the numerical comparisons satisfy the section preorder axioms. -/
theorem section_measureOrder_iff (μ : Measure Board) [IsProbabilityMeasure μ] :
    SectionOrder (measureOrder μ) ↔ ∃! p : Bias, μ = bern p := by
  constructor
  · intro h
    exact (measureOrder_exchangeable h).existsUnique_bern_of_section h
  · rintro ⟨p, hp, _⟩
    rw [hp]
    exact (bern_prognostic p).toSectionOrder

theorem prognostic_measureOrder_iff (μ : Measure Board) [IsProbabilityMeasure μ] :
    Prognostic (measureOrder μ) ↔ ∃! p : Bias, μ = bern p := by
  constructor
  · intro h
    exact (section_measureOrder_iff μ).mp h.toSectionOrder
  · rintro ⟨p, hp, _⟩
    rw [hp]
    exact bern_prognostic p

end Prognostics.Borel
