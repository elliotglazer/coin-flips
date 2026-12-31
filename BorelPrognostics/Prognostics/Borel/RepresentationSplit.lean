import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Finite splitting by independent copies

A probability space admitting two independent copies of itself has arbitrarily
fine finite measurable partitions as soon as it has a nontrivial event.
The statement below gives their elimination rule directly, with no need to
choose or index the cells. This is enough for finite unions of null events.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace Prognostics.Borel

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem split_pow {e o : Ω → Ω} (he : Measurable e) (ho : Measurable o)
    (hind : ∀ {E F : Set Ω}, MeasurableSet E → MeasurableSet F →
      μ (e ⁻¹' E ∩ o ⁻¹' F) = μ E * μ F)
    {A : Set Ω} (hA : MeasurableSet A) {c : ℝ≥0∞} (ha : μ A ≤ c) (hb : μ Aᶜ ≤ c)
    (n : ℕ) (Q : Set Ω → Prop)
    (hu : ∀ {E F : Set Ω}, MeasurableSet E → MeasurableSet F → Q E → Q F → Q (E ∪ F))
    (hs : ∀ {E : Set Ω}, MeasurableSet E → μ E ≤ c ^ n → Q E) : Q univ := by
  induction n generalizing Q with
  | zero => exact hs MeasurableSet.univ (by simp)
  | succ n ih =>
    have h : Q (e ⁻¹' univ) := by
      apply ih (fun E => Q (e ⁻¹' E))
      · intro E F hE hF h₁ h₂
        exact hu (he hE) (he hF) h₁ h₂
      · intro E hE hbound
        have hpiece : ∀ {T : Set Ω}, MeasurableSet T → μ T ≤ c → Q (e ⁻¹' E ∩ o ⁻¹' T) := by
          intro T hT ht
          apply hs ((he hE).inter (ho hT))
          rw [hind hE hT, pow_succ]
          exact mul_le_mul' hbound ht
        have hcover := hu ((he hE).inter (ho hA)) ((he hE).inter (ho hA.compl))
          (hpiece hA ha) (hpiece hA.compl hb)
        rwa [← Set.inter_union_distrib_left, ← Set.preimage_union,
          Set.union_compl_self, Set.preimage_univ, Set.inter_univ] at hcover
    exact h

/-- A property of measurable sets stable under binary unions holds on the
whole space if it holds on every set below a positive mass threshold.
The two self-copies are required to be independent and identically distributed.
Only a single event of intermediate probability is needed. -/
theorem finite_split_of_independent_copies {e o : Ω → Ω} (he : Measurable e) (ho : Measurable o)
    (hind : ∀ {E F : Set Ω}, MeasurableSet E → MeasurableSet F →
      μ (e ⁻¹' E ∩ o ⁻¹' F) = μ E * μ F)
    (hsplit : ∃ A : Set Ω, MeasurableSet A ∧ 0 < μ A ∧ μ A < 1)
    {δ : ℝ≥0∞} (hδ : 0 < δ) (Q : Set Ω → Prop)
    (hu : ∀ {E F : Set Ω}, MeasurableSet E → MeasurableSet F → Q E → Q F → Q (E ∪ F))
    (hs : ∀ {E : Set Ω}, MeasurableSet E → μ E ≤ δ → Q E) : Q univ := by
  obtain ⟨A, hA, h₀, h₁⟩ := hsplit
  have hc : max (μ A) (μ Aᶜ) < 1 := by
    apply max_lt h₁
    rw [prob_compl_eq_one_sub hA]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero h₀.ne'
  obtain ⟨n, hn⟩ := ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc).eventually
    (gt_mem_nhds hδ)).exists
  refine split_pow he ho hind hA (le_max_left _ _) (le_max_right _ _) n Q hu ?_
  intro E hE hbound
  exact hs hE (hbound.trans (le_of_lt hn))

/-- For a threshold equal to the mass gap of two measurable sets, the
nontrivial-event hypothesis drops out. In a zero-one law every positive
gap is already one. -/
theorem finite_split_of_gap {e o : Ω → Ω} (he : Measurable e) (ho : Measurable o)
    (hind : ∀ {E F : Set Ω}, MeasurableSet E → MeasurableSet F →
      μ (e ⁻¹' E ∩ o ⁻¹' F) = μ E * μ F)
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) (h : μ B < μ A)
    (Q : Set Ω → Prop)
    (hu : ∀ {E F : Set Ω}, MeasurableSet E → MeasurableSet F → Q E → Q F → Q (E ∪ F))
    (hs : ∀ {E : Set Ω}, MeasurableSet E → μ E ≤ μ A - μ B → Q E) : Q univ := by
  by_cases hsplit : ∃ T : Set Ω, MeasurableSet T ∧ 0 < μ T ∧ μ T < 1
  · exact finite_split_of_independent_copies he ho hind hsplit (tsub_pos_iff_lt.mpr h) Q hu hs
  have ha : μ A = 1 := le_antisymm prob_le_one (le_of_not_gt fun h' =>
    hsplit ⟨A, hA, lt_of_le_of_lt bot_le h, h'⟩)
  have hb : μ B = 0 := le_antisymm (le_of_not_gt fun h' =>
    hsplit ⟨B, hB, h', h.trans_le prob_le_one⟩) bot_le
  exact hs MeasurableSet.univ (by simp [ha, hb])

end Prognostics.Borel
