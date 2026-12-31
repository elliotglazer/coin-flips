import Prognostics.Borel.MatchingStability

/-!
# Repeated Borel augmentation

Cycle through all depths from 0 to k. The one-step cost and gain estimates
telescope. Borel–Cantelli then gives stabilization and excludes each
of the finitely many short defects in the resulting Borel matching.
-/

open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace Prognostics.Borel.Matching.Partial

variable {W : Finset Move} {A B : Event}

private theorem telescope (p : Bias) (P : ℕ → Partial W A B)
    (E : ℕ → Event) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ n, (bern p).real (E n) ≤
      C * ((bern p).real (P (n+1)).target - (bern p).real (P n).target)) :
    (∑' n, bern p (E n)) ≤ ENNReal.ofReal (C * (bern p).real (B \ (P 0).target)) := by
  rw [ENNReal.tsum_eq_iSup_nat, measureReal_diff (P 0).target_subset (P 0).target_meas]
  apply iSup_le
  intro m
  have hreal : (∑ n ∈ Finset.range m, (bern p).real (E n)) ≤
      C * ((bern p).real B - (bern p).real (P 0).target) := by
    refine (Finset.sum_le_sum (fun n _ => h n)).trans ?_
    rw [← Finset.mul_sum, Finset.sum_range_sub (fun n => (bern p).real (P n).target)]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub (measureReal_mono (P m).target_subset) le_rfl) hc
  have hh := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg)] at hh
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] using hh

private theorem cycle_loss (p : Bias) (P : ℕ → Partial W A B) (k : ℕ)
    (h : ∀ n, (P n).Improved (P (n+1)) (n % (k+1))) :
    (∑' n, bern p ((P n).lost (P (n+1)))) ≤
      ENNReal.ofReal ((k+1) * (bern p).real (B \ (P 0).target)) := by
  apply telescope p P _ (by positivity)
  intro n
  refine ((h n).cost p).trans (mul_le_mul_of_nonneg_right ?_
    (sub_nonneg.mpr (measureReal_mono (h n).grows)))
  have hn : n % (k+1) ≤ k := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
  exact add_le_add (Nat.cast_le.mpr hn) le_rfl

private theorem cycle_defects (p : Bias) (P : ℕ → Partial W A B) (k : ℕ)
    (h : ∀ n, (P n).Improved (P (n+1)) (n % (k+1))) :
    (∑' n, bern p ((P n).defect (n % (k+1)))) ≠ ∞ := by
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (telescope p P _
    (C := ((W.card : ℝ) + 1) ^ (k+1)) (by positivity) ?_)
  intro n
  refine ((h n).gain p).trans (mul_le_mul_of_nonneg_right ?_
    (sub_nonneg.mpr (measureReal_mono (h n).grows)))
  exact pow_le_pow_right₀ (by simp) (Nat.mod_lt _ (Nat.succ_pos _))

private theorem cycle_noShort (p : Bias) (P : ℕ → Partial W A B) (k : ℕ)
    (h : ∀ n, (P n).Improved (P (n+1)) (n % (k+1))) :
    (limit P).NoShort p k := by
  intro i hi
  have hl := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (cycle_loss p P k h)
  have ha : ∀ᵐ x ∂bern p, x ∉ (limit P).defect i := by
    filter_upwards [stable_defect P hl i, ae_eventually_notMem (cycle_defects p P k h)]
      with x hx hy
    obtain ⟨m, hm⟩ := eventually_atTop.mp (hx.and hy)
    obtain ⟨he, hn⟩ := hm ((k+1)*m+i)
      (le_trans (Nat.le_mul_of_pos_left m (Nat.succ_pos k)) (Nat.le_add_right _ _))
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi)] at hn
    exact fun hxi => hn (he.mpr hxi)
  refine measure_mono_null ?_ (ae_iff.mp ha)
  exact fun _ hx hn => hn hx

/-- Uniformly in the bias, eliminate short augmenting paths at total cost
at most k+1 times the unused target mass. -/
theorem improve (_hA : MeasurableSet A) (_hB : MeasurableSet B)
    (step : ∀ (M : Partial W A B) (i : ℕ), ∃ N, M.Improved N i)
    (M : Partial W A B) (k : ℕ) :
    ∃ N : Partial W A B, ∀ p : Bias, N.NoShort p k ∧
      (bern p).real (M.lost N) ≤ (k+1) * (bern p).real (B \ M.target) := by
  choose advance hadvance using step
  let P : ℕ → Partial W A B := Nat.rec M (fun n L => advance L (n % (k+1)))
  have h : ∀ n, (P n).Improved (P (n+1)) (n % (k+1)) := fun n =>
    hadvance (P n) (n % (k+1))
  refine ⟨limit P, fun p => ⟨cycle_noShort p P k h, ?_⟩⟩
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  exact (measure_mono (lost_limit_subset P)).trans
    ((measure_iUnion_le _).trans (cycle_loss p P k h))

end Prognostics.Borel.Matching.Partial
