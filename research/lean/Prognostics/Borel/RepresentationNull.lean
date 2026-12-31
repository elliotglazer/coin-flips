import Prognostics.Borel.RepresentationTrials
import Prognostics.Borel.FrequencyAgreement
import Prognostics.Borel.LawKernel

/-!
# Classification of the null ideal before comparison

Universal Bernoulli nullity alone determines the null ideal of a section
preorder from the empirical fibers. This is weaker input than universal
comparison. In particular no expansion, matching, prescribed-mass or
preexisting countable-closure hypothesis is needed here.
-/

open MeasureTheory Set

namespace Prognostics.Borel
namespace SectionOrder

variable {r : Ranking}

/-- To transfer nullity from `F` to `E`, it suffices that every bias giving
`E` positive mass give `F` full mass. -/
theorem null_of_full_on_positive (hr : SectionOrder r) (hu : UniversalNullity r)
    {E F : Event} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : ∀ p : Bias, 0 < bern p E → bern p F = 1) (hn : Null r F) : Null r E := by
  have hdiff : Null r (E \ F) := by
    apply hu (hE.diff hF)
    intro p
    by_cases hp : bern p E = 0
    · exact measure_mono_null diff_subset hp
    · have hcomp := (prob_compl_eq_zero_iff hF).mpr (h p (pos_iff_ne_zero.mpr hp))
      exact measure_mono_null (show E \ F ⊆ Fᶜ from fun _ hx => hx.2) hcomp
  exact hr.trans hE (hE.diff hF) MeasurableSet.empty (hr.null_remove hE hF hn).2 hdiff

/-- The support of a null event is itself a null bias test, and conversely.
The doubled trial construction supplies a single null event of full
probability throughout the support. -/
theorem null_iff_biasEvent_of_universalNullity (hr : SectionOrder r) (hu : UniversalNullity r)
    {E : Event} (hE : MeasurableSet E) :
    Null r E ↔ Null r (biasEvent {p : Bias | 0 < bern p E}) := by
  have hS : MeasurableSet {p : Bias | 0 < bern p E} :=
    measurableSet_lt measurable_const (measurable_bern_apply hE)
  have hB := measurableSet_biasEvent hS
  constructor
  · intro hn
    obtain ⟨U, hU, hnu, hfull, _⟩ := hr.null_amplification hE hn
    apply hr.null_of_full_on_positive hu hB hU _ hnu
    intro p hp
    apply hfull p
    by_contra h
    exact hp.ne' (bern_biasEvent_of_notMem h)
  · intro hn
    exact hr.null_of_full_on_positive hu hE hB (fun _ hp => bern_biasEvent_of_mem hp) hn

/-- A bias test is null precisely when each indicated singleton test is
null. The uncountable combination is performed by one Borel diagonal. -/
theorem null_biasEvent_iff_of_universalNullity (hr : SectionOrder r) (hu : UniversalNullity r)
    {S : Set Bias} (hS : MeasurableSet S) :
    Null r (biasEvent S) ↔ ∀ p ∈ S, Null r (frequencySet p) := by
  have hB := measurableSet_biasEvent hS
  constructor
  · intro hn p hp
    exact hr.null_mono (measurableSet_frequencySet p) hB (fun _ hx => ⟨p, hp, hx⟩) hn
  · intro hs
    let W := frequencyAgree even odd ∩ odd ⁻¹' biasEvent S
    have hW : MeasurableSet W :=
      (measurableSet_frequencyAgree measurable_even measurable_odd).inter (measurable_odd hB)
    apply hr.null_of_full_on_positive hu hB hW
    · intro p hp
      have hmem : p ∈ S := by
        by_contra h
        exact hp.ne' (bern_biasEvent_of_notMem h)
      have hD := measurableSet_frequencySet p
      have hsub : even ⁻¹' frequencySet p ∩ odd ⁻¹' frequencySet p ⊆ W :=
        fun _ hx => ⟨⟨p, hx.1, hx.2⟩, ⟨p, hmem, hx.2⟩⟩
      have hm := measure_mono (μ := bern p) hsub
      rw [bern_even_odd p hD hD, bern_frequencySet_self, one_mul] at hm
      exact le_antisymm prob_le_one hm
    · apply hr.cong hW MeasurableSet.empty
      intro y
      change r (sect W y) ∅
      have hsect := measurableSet_sect hW y
      by_cases hy : y ∈ biasEvent S
      · obtain ⟨p, hp, hyp⟩ := hy
        refine hr.null_mono hsect (measurableSet_frequencySet p) ?_ (hs p hp)
        intro x hx
        obtain ⟨q, hxq, hyq⟩ := hx.1
        rw [even_interleave] at hxq
        rw [odd_interleave] at hyq
        have hqp := (estimate_of_mem_frequencySet hyq).symm.trans (estimate_of_mem_frequencySet hyp)
        rwa [← hqp]
      · apply hr.mono hsect MeasurableSet.empty
        intro x hx
        have hy' : odd (interleave x y) ∈ biasEvent S := hx.2
        rw [odd_interleave] at hy'
        exact (hy hy').elim

/-- The null part of the representation theorem under universal nullity
alone. No restriction on the set of nonnull biases enters the conclusion. -/
theorem null_iff_frequency_of_universalNullity (hr : SectionOrder r) (hu : UniversalNullity r)
    {E : Event} (hE : MeasurableSet E) :
    Null r E ↔ ∀ p : Bias, ¬ Null r (frequencySet p) → bern p E = 0 := by
  have hS : MeasurableSet {p : Bias | 0 < bern p E} :=
    measurableSet_lt measurable_const (measurable_bern_apply hE)
  rw [hr.null_iff_biasEvent_of_universalNullity hu hE,
    hr.null_biasEvent_iff_of_universalNullity hu hS]
  constructor
  · intro h p hp
    by_contra hne
    exact hp (h p (pos_iff_ne_zero.mpr hne))
  · intro h p hp
    by_contra hne
    exact (show 0 < bern p E from hp).ne' (h p hne)

/-- Countable closure follows already from universal nullity. -/
theorem null_iUnion_of_universalNullity (hr : SectionOrder r) (hu : UniversalNullity r)
    {ι : Type*} [Countable ι] {A : ι → Event} (hA : ∀ i, MeasurableSet (A i))
    (hn : ∀ i, Null r (A i)) : Null r (⋃ i, A i) := by
  apply (hr.null_iff_frequency_of_universalNullity hu (MeasurableSet.iUnion hA)).mpr
  intro p hp
  exact measure_iUnion_null (fun i =>
    (hr.null_iff_frequency_of_universalNullity hu (hA i)).mp (hn i) p hp)

/-- Universal nullity implies invariance of nullity under every coordinate
selection, including selections with finite complement. -/
theorem null_preimage_iff_of_universalNullity (hr : SectionOrder r) (hu : UniversalNullity r)
    {t : ℕ → ℕ} (ht : Function.Injective t) {E : Event} (hE : MeasurableSet E) :
    Null r (rho t ⁻¹' E) ↔ Null r E := by
  rw [hr.null_iff_frequency_of_universalNullity hu (measurable_rho t hE),
    hr.null_iff_frequency_of_universalNullity hu hE]
  simp only [bern_preimage _ ht hE]

end SectionOrder
end Prognostics.Borel
