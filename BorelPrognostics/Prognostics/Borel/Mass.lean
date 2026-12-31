import Prognostics.Borel.MassAtoms
import Prognostics.Borel.MassCut
import Prognostics.Borel.LawKernel
import Prognostics.Borel.Frequency

/-! # Prescribed Bernoulli profiles

The empirical bias identifies the law almost surely. Applying the rational
cut construction once gives a single Borel event with the requested mass
at every interior bias. Its two endpoint atoms can then be set separately.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Prognostics.Borel

private def endpointBoards : Event := Set.range (fun b : Bool => fun _ : ℕ => b)

private theorem countable_endpointBoards : endpointBoards.Countable := Set.countable_range _

/-- Prescribed-mass lemma. The two constant sequences are omitted, and the
values assigned to `a` at the endpoints do not enter the conclusion. -/
theorem prescribed_mass {C : Event} (hC : MeasurableSet C)
    {a : Bias → ℝ≥0∞} (ha : Measurable a)
    (hle : ∀ p : Bias, 0 < p.val → p.val < 1 → a p ≤ bern p C) :
    ∃ K : Event, MeasurableSet K ∧ K ⊆ C ∧ (∀ b : Bool, (fun _ => b) ∉ K) ∧
      ∀ p : Bias, 0 < p.val → p.val < 1 → bern p K = a p := by
  obtain ⟨K, hK, hKC, hmass⟩ := prescribed_mass_family (κ := bern)
    (D := {p : Bias | 0 < p.val ∧ p.val < 1})
    (fun _ h => measurable_bern_apply h) measurable_estimate (fun p _ => estimate_ae p)
    (fun p hp => noAtoms_bern p hp.1 hp.2) hC ha (fun p hp => hle p hp.1 hp.2)
  refine ⟨K \ endpointBoards, hK.diff countable_endpointBoards.measurableSet,
    diff_subset.trans hKC, fun b hb => hb.2 ⟨b, rfl⟩, ?_⟩
  intro p hp hp'
  letI := noAtoms_bern p hp hp'
  rw [measure_diff_null (countable_endpointBoards.measure_zero (bern p))]
  exact hmass p ⟨hp, hp'⟩

/-- In particular every Borel event admits a simultaneous interior bisection. -/
theorem prescribed_half {C : Event} (hC : MeasurableSet C) :
    ∃ K : Event, MeasurableSet K ∧ K ⊆ C ∧
      ∀ p : Bias, 0 < p.val → p.val < 1 → bern p K = bern p C / 2 := by
  obtain ⟨K, hK, hKC, _, hmass⟩ := prescribed_mass hC
    ((measurable_bern_apply hC).div_const 2) (fun _ _ _ => ENNReal.half_le_self)
  exact ⟨K, hK, hKC, hmass⟩

/-- Any profile dominated by that of `C` can be realized inside `C`,
including the endpoint biases. -/
theorem prescribed_profile {C E : Event} (hC : MeasurableSet C) (hE : MeasurableSet E)
    (hle : ∀ p : Bias, bern p E ≤ bern p C) :
    ∃ K : Event, MeasurableSet K ∧ K ⊆ C ∧ ∀ p : Bias, bern p K = bern p E := by
  classical
  obtain ⟨K, hK, hKC, hconst, hmass⟩ :=
    prescribed_mass hC (measurable_bern_apply hE) (fun p _ _ => hle p)
  have hEC : E ∩ endpointBoards ⊆ C := by
    rintro _ ⟨hx, b, rfl⟩
    by_contra hc
    cases b
    · have h := hle 0
      simp [Measure.dirac_apply, hx, hc] at h
    · have h := hle 1
      simp [Measure.dirac_apply, hx, hc] at h
  refine ⟨K ∪ (E ∩ endpointBoards), hK.union (hE.inter countable_endpointBoards.measurableSet),
    union_subset hKC hEC, ?_⟩
  intro p
  rcases p.property.1.eq_or_lt with hp | hp
  · rw [show p = 0 from Subtype.ext hp.symm, bern_zero]
    have hb : (fun _ : ℕ => false) ∈ endpointBoards := ⟨false, rfl⟩
    simp [Measure.dirac_apply, Set.indicator, hconst false, hb]
  rcases p.property.2.eq_or_lt with hp' | hp'
  · rw [show p = 1 from Subtype.ext hp', bern_one]
    have hb : (fun _ : ℕ => true) ∈ endpointBoards := ⟨true, rfl⟩
    simp [Measure.dirac_apply, Set.indicator, hconst true, hb]
  letI := noAtoms_bern p hp hp'
  have hnull : bern p (E ∩ endpointBoards) = 0 :=
    measure_mono_null inter_subset_right (countable_endpointBoards.measure_zero (bern p))
  have hd : Disjoint K (E ∩ endpointBoards) := by
    rw [disjoint_left]
    rintro _ hx ⟨_, b, rfl⟩
    exact hconst b hx
  rw [measure_union hd (hE.inter countable_endpointBoards.measurableSet), hnull, add_zero,
    hmass p hp hp']

end Prognostics.Borel
