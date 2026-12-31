import Prognostics.Borel.MatchingStep
import Prognostics.Borel.MatchingGrowth

/-!
# Choosing the accuracy of the Borel matching

At outer stage n, remove augmentations through layer 2n. Expansion gives an
unmatched mass at most 2^(-n). Removing the paths through layer 2n+2 costs
at most 2n+3 times this mass. Thus the bound needed for the Borel limit holds
with the same rate 1/2 and constant 4 for every eligible law.
-/

open MeasureTheory Set
noncomputable section
namespace Prognostics.Borel.Matching.Partial

variable {W : Finset Move} {A B : Event}

theorem unmatched_eq (M : Partial W A B) {p : Bias} (he : bern p A = bern p B) :
    (bern p).real (B \ M.target) = (bern p).real (A \ M.source) := by
  rw [measureReal_diff M.target_subset M.target_meas,
    measureReal_diff M.source_subset M.source_meas, M.equal_mass p,
    show (bern p).real A = (bern p).real B from congrArg ENNReal.toReal he]

theorem bad_bound (M N : Partial W A B) {p : Bias} (he : bern p A = bern p B)
    (n : ℕ) (hu : (bern p).real (A \ M.source) ≤ (1 / 2 : ℝ) ^ n)
    (hc : (bern p).real (M.lost N) ≤
      (((n+1 + (n+1) : ℕ) : ℝ) + 1) * (bern p).real (B \ M.target)) :
    bern p (M.bad N) ≤ ENNReal.ofReal (4 * ((n + 1) * (1 / 2 : ℝ) ^ n)) := by
  rw [M.unmatched_eq he] at hc
  have hh : (bern p).real (M.bad N) ≤ 4 * ((n + 1) * (1 / 2 : ℝ) ^ n) := by
    rw [bad_eq]
    refine (measureReal_union_le _ _).trans ?_
    calc
      _ ≤ 1 * (bern p).real (A \ M.source) +
          (((n+1 + (n+1) : ℕ) : ℝ) + 1) * (bern p).real (A \ M.source) :=
        add_le_add (by rw [one_mul]) hc
      _ ≤ _ := by
        rw [← add_mul, ← mul_assoc]
        refine mul_le_mul ?_ hu measureReal_nonneg (by positivity)
        push_cast
        linarith [(Nat.cast_nonneg (α := ℝ) n)]
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr hh

theorem schedule (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hw : ∀ π ∈ W, π.symm ∈ W)
    (refineMatching : ∀ (M : Partial W A B) (k : ℕ), ∃ N : Partial W A B, ∀ p : Bias,
      N.NoShort p k ∧ (bern p).real (M.lost N) ≤ (k+1) * (bern p).real (B \ M.target)) :
    ∃ M : ℕ → Partial W A B,
      ∀ p : Bias, bern p A = bern p B → Expands (bern p) W A B → Expands (bern p) W B A →
        ∀ n : ℕ, bern p ((M n).bad (M (n+1))) ≤
          ENNReal.ofReal (4 * ((n + 1) * (1 / 2 : ℝ) ^ n)) := by
  choose next hnext using refineMatching
  let M : ℕ → Partial W A B :=
    Nat.rec (next (empty W A B) 0) (fun n m => next m (n+1 + (n+1)))
  have ok (p : Bias) (n : ℕ) : (M n).NoShort p (n+n) := by
    cases n with
    | zero => exact (hnext (empty W A B) 0 p).1
    | succ n => exact (hnext (M n) (n+1 + (n+1)) p).1
  refine ⟨M, ?_⟩
  intro p he hf hr n
  exact bad_bound (M n) (M (n+1)) he n
    ((M n).unmatched_bound hw hA hB p he hf hr n (ok p n))
    (hnext (M n) (n+1 + (n+1)) p).2

end Prognostics.Borel.Matching.Partial
