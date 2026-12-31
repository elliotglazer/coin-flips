import Prognostics.Borel.MatchingSplit
import Prognostics.Borel.LawKernel
import Prognostics.Borel.LawProduct
import Prognostics.Borel.MassAtoms

/-!
# The moving part of the coordinate exchange

The fixed boards have equal even and odd subsequences. Their sections are singletons,
so the atomless interior laws give the fixed part measure zero. At the two endpoints
the moving part has measure zero instead.
-/

open MeasureTheory Set
noncomputable section
namespace Prognostics.Borel.Matching

theorem moving_meas : MeasurableSet moving := by
  obtain ⟨V, hV, _, h⟩ := transversal
  rw [← h]
  exact hV.union (turn_meas hV)

theorem even_exchange (x : Board) : even (rho exchange x) = odd x := by
  funext n
  change x (flipIndex (2*n)) = x (2*n+1)
  simp [flipIndex]

theorem fixed_null (p : Bias) (hp : 0 < p.val) (hq : p.val < 1) : bern p movingᶜ = 0 := by
  letI := noAtoms_bern p hp hq
  have hf (y : Board) : bern p (sect movingᶜ y) = 0 := by
    refine measure_mono_null ?_ (measure_singleton y)
    intro x hx
    have hfix : rho exchange (interleave x y) = interleave x y := not_ne_iff.mp hx
    have hxy := congrArg even hfix
    rw [even_exchange, odd_interleave, even_interleave] at hxy
    exact hxy.symm
  rw [bern_eq_lintegral_sect p moving_meas.compl]
  simp [hf]

theorem moving_full (p : Bias) (hp : 0 < p.val) (hq : p.val < 1) :
    (bern p).real moving = 1 := by
  have h := measureReal_add_measureReal_compl (μ := bern p) moving_meas
  rw [probReal_univ, show (bern p).real movingᶜ = 0 by simp [Measure.real, fixed_null p hp hq],
    add_zero] at h
  exact h

theorem moving_endpoint (p : Bias) (hp : p.val = 0 ∨ p.val = 1) : bern p moving = 0 := by
  rcases hp with hp | hp
  · rw [show p = 0 from Subtype.ext hp, bern_zero, Measure.dirac_apply]
    simp [moving_omits]
  · rw [show p = 1 from Subtype.ext hp, bern_one, Measure.dirac_apply]
    simp [moving_omits]

theorem null_on_moving {N : Event} (hs : N ⊆ moving)
    (h : ∀ p : Bias, 0 < p.val → p.val < 1 → bern p N = 0) (p : Bias) : bern p N = 0 := by
  rcases lt_or_eq_of_le p.property.1 with hp | hp
  · rcases lt_or_eq_of_le p.property.2 with hq | hq
    · exact h p hp hq
    · exact measure_mono_null hs (moving_endpoint p (Or.inr hq))
  · exact measure_mono_null hs (moving_endpoint p (Or.inl hp.symm))

theorem null_fixed_diff {E F : Event} (hF : MeasurableSet F)
    (he : ∀ p : Bias, bern p E = bern p F) (p : Bias) :
    bern p ((E \ F) \ moving) = 0 := by
  by_cases hint : 0 < p.val ∧ p.val < 1
  · exact measure_mono_null (fun _ hx => hx.2) (fixed_null p hint.1 hint.2)
  have hp : p.val = 0 ∨ p.val = 1 := by
    rcases lt_or_eq_of_le p.property.1 with hp | hp
    · exact Or.inr (le_antisymm p.property.2 (not_lt.mp fun h => hint ⟨hp, h⟩))
    · exact Or.inl hp.symm
  rcases bern_endpoint hp F with h | h
  · exact measure_mono_null (fun _ hx => hx.1.1) ((he p).trans h)
  · have hz : bern p Fᶜ = 0 := by
      rw [measure_compl hF (measure_ne_top _ _), measure_univ, h, tsub_self]
    exact measure_mono_null (fun _ hx => hx.1.2) hz

theorem Balanced.symm {R S Y : Event} (h : Balanced R S Y) : Balanced S R Y :=
  fun p hp hq => (h p hp hq).symm

theorem Balanced.half {R S Y : Event} (h : Balanced R S Y)
    (hS : MeasurableSet S) (hY : MeasurableSet Y)
    (hd : Disjoint R S) (hu : R ∪ S = moving) (p : Bias) (hp : 0 < p.val) (hq : p.val < 1) :
    (bern p).real (Y ∩ R) = (bern p).real Y / 2 := by
  have hz : (bern p).real (Y \ moving) = 0 := by
    rw [Measure.real, measure_mono_null (fun _ hx => hx.2) (fixed_null p hp hq)]
    rfl
  have hsum := measureReal_inter_add_diff (μ := bern p) (s := Y) moving_meas
  have d : Disjoint (Y ∩ R) (Y ∩ S) := hd.mono inter_subset_right inter_subset_right
  rw [hz, add_zero, ← hu, inter_union_distrib_left, measureReal_union d (hY.inter hS)] at hsum
  linarith [h p hp hq]

end Prognostics.Borel.Matching
