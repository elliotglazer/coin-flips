import Prognostics.Borel.Mass

/-! # Which functions are Bernoulli profiles of Borel subevents?

The open-interval version takes exactly the domain and codomain of the
prescribed-mass lemma. For profiles defined also at the endpoints, the
only additional restriction is the zero-or-one condition there.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Prognostics.Borel

/-- Prescribed mass with a Borel target defined only on the open unit
interval and all probabilities written as real numbers. -/
theorem prescribed_mass_Ioo {C : Event} (hC : MeasurableSet C)
    {a : Ioo (0 : ℝ) 1 → Bias} (ha : Measurable a)
    (hle : ∀ p, (a p).val ≤ (bern ⟨p.val, p.property.1.le, p.property.2.le⟩).real C) :
    ∃ K : Event, MeasurableSet K ∧ K ⊆ C ∧ (∀ b : Bool, (fun _ => b) ∉ K) ∧
      ∀ p : Ioo (0 : ℝ) 1, (bern ⟨p.val, p.property.1.le, p.property.2.le⟩).real K =
        (a p).val := by
  obtain ⟨a', ha', hEq⟩ := (MeasurableEmbedding.subtype_coe measurableSet_Ioo).exists_measurable_extend
    ha (fun _ => inferInstance)
  let b := fun p : Bias => ENNReal.ofReal (a' p.val).val
  have hb : Measurable b :=
    (measurable_subtype_coe.comp (ha'.comp measurable_subtype_coe)).ennreal_ofReal
  have he (p : Ioo (0 : ℝ) 1) : a' p.val = a p := congrFun hEq p
  have hbound (p : Bias) (hp : 0 < p.val) (hp' : p.val < 1) : b p ≤ bern p C := by
    let q : Ioo (0 : ℝ) 1 := ⟨p.val, hp, hp'⟩
    have h : (a q).val ≤ (bern p).real C := hle q
    have heq : a' p.val = a q := he q
    unfold b
    rw [heq]
    exact (ENNReal.ofReal_le_ofReal h).trans_eq (ENNReal.ofReal_toReal (measure_ne_top _ _))
  obtain ⟨K, hK, hsub, hconst, hmass⟩ := prescribed_mass hC hb hbound
  refine ⟨K, hK, hsub, hconst, fun p => ?_⟩
  rw [Measure.real, hmass _ p.property.1 p.property.2]
  change (ENNReal.ofReal (a' p.val).val).toReal = (a p).val
  rw [he, ENNReal.toReal_ofReal (a p).property.1]

/-- The endpoint restriction together with Borel measurability and
domination completely characterizes the profiles of subevents of C. -/
theorem prescribed_profile_iff {C : Event} (hC : MeasurableSet C) (a : Bias → ℝ≥0∞) :
    (∃ K : Event, MeasurableSet K ∧ K ⊆ C ∧ ∀ p, bern p K = a p) ↔
      Measurable a ∧ (∀ p, a p ≤ bern p C) ∧
      ∀ p : Bias, p.val = 0 ∨ p.val = 1 → a p = 0 ∨ a p = 1 := by
  classical
  constructor
  · rintro ⟨K, hK, hsub, he⟩
    rw [← funext he]
    exact ⟨measurable_bern_apply hK, fun _ => measure_mono hsub, fun _ hp => bern_endpoint hp K⟩
  rintro ⟨ha, hle, he⟩
  obtain ⟨K, hK, hsub, hc, hmass⟩ := prescribed_mass hC ha (fun p _ _ => hle p)
  let e := fun b : Bool => if b then (1 : Bias) else 0
  let D : Event := {x | ∃ b : Bool, x = (fun _ => b) ∧ a (e b) = 1}
  have hd : D.Countable :=
    (Set.countable_range (fun b : Bool => fun _ : ℕ => b)).mono (by
      rintro _ ⟨b, rfl, _⟩
      exact ⟨b, rfl⟩)
  have hd' (b : Bool) : (fun _ : ℕ => b) ∈ D ↔ a (e b) = 1 := by
    constructor
    · rintro ⟨b', h, hb'⟩
      rw [show b = b' from congrFun h 0]
      exact hb'
    · exact fun h => ⟨b, rfl, h⟩
  have hDC : D ⊆ C := by
    rintro _ ⟨b, rfl, hb⟩
    by_contra h
    have h' := hle (e b)
    rw [hb] at h'
    cases b <;> simp [e, Measure.dirac_apply, h] at h'
  refine ⟨K ∪ D, hK.union hd.measurableSet, union_subset hsub hDC, fun p => ?_⟩
  rcases p.property.1.eq_or_lt with hp | hp
  · rw [show p = 0 from Subtype.ext hp.symm]
    rcases he 0 (Or.inl rfl) with h | h <;>
      simp [Measure.dirac_apply, Set.indicator, hc false, hd' false, e, h]
  rcases p.property.2.eq_or_lt with hp' | hp'
  · rw [show p = 1 from Subtype.ext hp']
    rcases he 1 (Or.inr rfl) with h | h <;>
      simp [Measure.dirac_apply, Set.indicator, hc true, hd' true, e, h]
  letI := noAtoms_bern p hp hp'
  have hdis : Disjoint K D := by
    rw [disjoint_left]
    rintro _ hk ⟨b, rfl, _⟩
    exact hc b hk
  rw [measure_union hdis hd.measurableSet, hd.measure_zero (bern p), add_zero, hmass p hp hp']

end Prognostics.Borel
