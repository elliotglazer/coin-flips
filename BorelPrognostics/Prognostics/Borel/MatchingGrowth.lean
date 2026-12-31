import Prognostics.Borel.MatchingReach

/-!
# Exponential estimate for unmatched sources

Unless the search has already filled half the left part, expansion doubles
the reached mass at each step. After halfway, expansion on the *opposite*
shore halves the missing mass. This argument uses one search and its cut,
without choosing any augmenting paths in a measure-dependent way.
-/

open MeasureTheory Set
noncomputable section
namespace Prognostics.Borel.Matching

theorem geometric_search_bound (u m : ℝ) (x y : ℕ → ℝ) (k : ℕ)
    (hu : 0 ≤ u) (hm : m ≤ 1) (hx : Monotone x) (hx0 : x 0 = u) (hb : ∀ i, x i ≤ m)
    (hs : ∀ i ≤ k + k, x (i+1) = u + y i)
    (hf : ∀ i, m / 2 < y i ∨ 2 * x i ≤ y i)
    (hr : ∀ i, m / 2 ≤ x i → 2 * (m - y i) ≤ m - x i) :
    u ≤ (1 / 2 : ℝ) ^ k := by
  rw [div_pow, one_pow, le_div_iff₀ (by positivity), mul_comm]
  rcases le_total (x k) (m / 2) with hsmall | hlarge
  · have hgrow (i : ℕ) (hi : i ≤ k) : 2 ^ i * u ≤ x i := by
      induction i with
      | zero => simp [hx0]
      | succ i ih =>
        have hxi := (hx hi).trans hsmall
        have hstep := hs i (by omega)
        have hdouble := (hf i).resolve_left (by linarith)
        rw [pow_succ', mul_assoc]
        linarith [ih (by omega)]
    exact (hgrow k le_rfl).trans ((hb k).trans hm)
  · have hshrink (j : ℕ) (hj : j ≤ k) :
        2 ^ j * (m - x (k+j)) ≤ m - x k := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hr' := hr (k+j) (hlarge.trans (hx (by omega)))
        have hs' := hs (k+j) (by omega)
        have h : 2 * (m - x (k+j+1)) ≤ m - x (k+j) := by linarith
        rw [pow_succ, mul_assoc, ← Nat.add_assoc]
        exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (ih (by omega))
    have hlast : u ≤ m - x (k+k) := by
      linarith [hr (k+k) (hlarge.trans (hx (by omega))), hs (k+k) le_rfl, hb (k+k+1)]
    have hxk : 0 ≤ x k := hu.trans (hx0.ge.trans (hx (Nat.zero_le k)))
    exact (mul_le_mul_of_nonneg_left hlast (by positivity)).trans
      ((hshrink k le_rfl).trans (by linarith))

theorem neighbors_cut {W : Finset Move} (hw : ∀ π ∈ W, π.symm ∈ W)
    (A B X : Event) : neighborhood W (B \ neighborhood W X) ∩ A ⊆ A \ X := by
  rintro x ⟨hx, ha⟩
  obtain ⟨π, hπ, hy⟩ := mem_iUnion₂.mp hx
  refine ⟨ha, fun h => hy.2 (mem_iUnion₂.mpr ⟨π.symm, hw _ hπ, ?_⟩)⟩
  change rho π.symm (rho π x) ∈ X
  rwa [rho_symm_left]

theorem Expands.reverse_bound {W : Finset Move} (hw : ∀ π ∈ W, π.symm ∈ W)
    {A B X : Event} {p : Bias} (hd : Expands (bern p) W B A)
    (hB : MeasurableSet B) (hX : MeasurableSet X) (hs : X ⊆ A)
    (he : (bern p).real A = (bern p).real B) (hx : (bern p).real A / 2 ≤ (bern p).real X) :
    2 * ((bern p).real A - (bern p).real (neighborhood W X ∩ B)) ≤
      (bern p).real A - (bern p).real X := by
  have hN := neighborhood_meas W hX
  have hcut := measureReal_mono (μ := bern p) (neighbors_cut hw A B X)
  rw [measureReal_diff hs hX] at hcut
  have ht := measureReal_diff_add_inter (μ := bern p) (s := B) hN
  rw [inter_comm B] at ht
  rcases hd (B \ neighborhood W X) (hB.diff hN) diff_subset with h | h <;> linarith

namespace Partial

variable {W : Finset Move} {A B : Event} (M : Partial W A B)

theorem mass_reach_step (hA : MeasurableSet A) (p : Bias) (k : ℕ) (h : M.NoShort p k)
    (i : ℕ) (hi : i ≤ k) :
    (bern p).real (M.reach (i+1)) = (bern p).real (A \ M.source) +
      (bern p).real (neighborhood W (M.reach i) ∩ B) := by
  have hz : (bern p).real ((M.before (i+1) ∩ B) \ M.target) = 0 := by
    simp only [Measure.real, M.noShort_null p k h (i+1) (by omega), ENNReal.toReal_zero]
  have he := measureReal_inter_add_diff (μ := bern p) (s := M.before (i+1) ∩ B) M.target_meas
  rw [hz, add_zero, inter_assoc, inter_eq_self_of_subset_right M.target_subset, inter_comm] at he
  have d : Disjoint (A \ M.source) (M.pull (M.before (i+1))) :=
    disjoint_sdiff_left.mono_right (M.pull_subset _)
  rw [reach, measureReal_union d (M.pull_meas (M.before_meas hA _)),
    M.mass_pull p (M.before_meas hA _), he, M.before_succ]

theorem unmatched_bound (hw : ∀ π ∈ W, π.symm ∈ W) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (p : Bias) (he : bern p A = bern p B)
    (hf : Expands (bern p) W A B) (hr : Expands (bern p) W B A)
    (k : ℕ) (h : M.NoShort p (k+k)) :
    (bern p).real (A \ M.source) ≤ (1 / 2 : ℝ) ^ k := by
  have he' : (bern p).real A = (bern p).real B := congrArg ENNReal.toReal he
  refine geometric_search_bound _ ((bern p).real A) (fun i => (bern p).real (M.reach i))
    (fun i => (bern p).real (neighborhood W (M.reach i) ∩ B)) k
    measureReal_nonneg measureReal_le_one (fun _ _ hij => measureReal_mono (M.reach_mono hij))
    (by simp) (fun i => measureReal_mono (M.reach_subset i)) (M.mass_reach_step hA p _ h) ?_ ?_
  · intro i
    rw [he']
    exact hf _ (M.reach_meas hA i) (M.reach_subset i)
  · intro i
    exact hr.reverse_bound hw hB (M.reach_meas hA i) (M.reach_subset i) he'

end Partial
end Prognostics.Borel.Matching
