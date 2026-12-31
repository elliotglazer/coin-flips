import Prognostics.Borel.ExpansionPerm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The finite counting inequality for the Bernoulli expansion argument

For each permutation, compare a pair of matching, nonempty Fourier supports.
Only one endpoint needs an expensive weight. Each fixed endpoint is expensive
for at most one permutation. Hence averaging controls the sum independently
of the number of Fourier supports.
-/

open scoped BigOperators Classical
noncomputable section
namespace Prognostics.Borel.Expansion

def cost (i : ℕ) (s : Finset ℕ) (x : ℝ) : ℝ :=
  x + (if Hits i s then 65536*x else 0)

theorem cost_nonneg {i : ℕ} {s : Finset ℕ} {x : ℝ} (h : 0 ≤ x) :
    0 ≤ cost i s x := by
  unfold cost
  split <;> linarith

lemma singleton_sum_le {α : Type*} (d : Finset α) (P : α → Prop) [DecidablePred P]
    (h : ∀ x ∈ d, ∀ y ∈ d, P x → P y → x = y)
    (z : ℝ) (hz : 0 ≤ z) : (∑ i ∈ d, if P i then z else 0) ≤ z := by
  classical
  by_cases hp : ∃ x ∈ d, P x
  · obtain ⟨x,hx,hpx⟩ := hp
    rw [Finset.sum_eq_single_of_mem x hx, if_pos hpx]
    exact fun y hy hne => if_neg fun hpy => hne (h y hy x hx hpy hpx)
  · have hh : ∀ i ∈ d, ¬ P i := fun i hi hp' => hp ⟨i,hi,hp'⟩
    rw [Finset.sum_eq_zero (fun i hi => if_neg (hh i hi))]
    exact hz

lemma cost_total (u : Finset ℕ) (hu : u.card = 65536)
    (s : Finset ℕ) (x : ℝ) (hx : 0 ≤ x) :
    (∑ i ∈ u, cost i s x) ≤ 131072*x := by
  have hh := singleton_sum_le u (fun i => Hits i s)
    (fun _ _ _ _ a b => hits_unique a b) (65536*x) (by linarith)
  unfold cost
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hu]
  norm_num
  linarith

lemma edge_cost (i : ℕ) (s : Finset ℕ) (hs : s.Nonempty) (a b w : ℝ) (hw : 0 ≤ w) :
    512 * (a*b*w) ≤ cost i s (a^2*w) + cost i (moved i s) (b^2*w) := by
  have ha := mul_nonneg (sq_nonneg a) hw
  have hb := mul_nonneg (sq_nonneg b) hw
  rcases hit_or_moved i s hs with h|h
  · have hsq := mul_nonneg (sq_nonneg (256*a-b)) hw
    unfold cost
    rw [if_pos h]
    split <;> linarith
  · have hsq := mul_nonneg (sq_nonneg (256*b-a)) hw
    unfold cost
    rw [if_pos h]
    split <;> linarith

/-- The bilinear sum over matched non-constant coordinates. -/
def cross (d e : Finset (Finset ℕ)) (a b w : Finset ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ s ∈ d, ∑ t ∈ e, if moved i s = t then a s * b t * w s else 0

def total (d : Finset (Finset ℕ)) (a w : Finset ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ s ∈ d, cost i s (a s ^ 2 * w s)

lemma cross_le (d e : Finset (Finset ℕ)) (a b w : Finset ℕ → ℝ)
    (hd : ∅ ∉ d) (hw : ∀ s, 0 ≤ w s) (hm : ∀ i s, w (moved i s) = w s)
    (i : ℕ) : 512 * cross d e a b w i ≤ total d a w i + total e b w i := by
  let L := fun s t => if moved i s = t then cost i s (a s ^ 2 * w s) else 0
  let R := fun s t => if moved i s = t then cost i t (b t ^ 2 * w t) else 0
  calc
    _ ≤ ∑ s ∈ d, ∑ t ∈ e, (L s t + R s t) := by
      unfold cross
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun s hs => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun t _ => ?_)
      by_cases h : moved i s = t
      · subst t
        have hs' : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h0 => hd (h0 ▸ hs))
        simpa only [L, R, if_true, hm] using
          edge_cost i s hs' (a s) (b (moved i s)) (w s) (hw s)
      · simp [L, R, h]
    _ = (∑ s ∈ d, ∑ t ∈ e, L s t) + ∑ s ∈ d, ∑ t ∈ e, R s t := by
      simp_rw [Finset.sum_add_distrib]
    _ ≤ _ := by
      apply add_le_add
      · refine Finset.sum_le_sum (fun s _ => ?_)
        exact singleton_sum_le e (fun t => moved i s = t)
          (fun _ _ _ _ h k => h.symm.trans k) _ (cost_nonneg (mul_nonneg (sq_nonneg _) (hw _)))
      · rw [Finset.sum_comm]
        refine Finset.sum_le_sum (fun t _ => ?_)
        exact singleton_sum_le d (fun s => moved i s = t)
          (fun _ _ _ _ h k => moved_injective i (h.trans k.symm)) _
          (cost_nonneg (mul_nonneg (sq_nonneg _) (hw _)))

def energy (d : Finset (Finset ℕ)) (a w : Finset ℕ → ℝ) : ℝ :=
  ∑ s ∈ d, a s ^ 2 * w s

lemma total_le (d : Finset (Finset ℕ)) (a w : Finset ℕ → ℝ)
    (hw : ∀ s, 0 ≤ w s) (u : Finset ℕ) (hu : u.card = 65536) :
    (∑ i ∈ u, total d a w i) ≤ 131072 * energy d a w := by
  unfold total energy
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_le_sum fun s _ => cost_total u hu s _ (mul_nonneg (sq_nonneg _) (hw _))

/-- Finite arithmetic form of uniform expansion. The large numeral is a cardinality
only. No list of permutations needs to be evaluated. -/
theorem expansion_count (d e : Finset (Finset ℕ)) (a b w : Finset ℕ → ℝ)
    (hd : ∅ ∉ d) (hw : ∀ s, 0 ≤ w s) (hm : ∀ i s, w (moved i s) = w s)
    (u : Finset ℕ) (hu : u.card = 65536) (y z : ℝ) (hy : 0 ≤ y)
    (ha : energy d a w ≤ y) (hb : energy e b w ≤ z)
    (hc : ∀ i ∈ u, y - y*z ≤ cross d e a b w i) :
    min (8 * y) (15 / 16) ≤ z := by
  have h : (∑ _i ∈ u, 512 * (y - y*z)) ≤ 131072 * energy d a w + 131072 * energy e b w := by
    apply le_trans _ (add_le_add (total_le d a w hw u hu) (total_le e b w hw u hu))
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi =>
      (mul_le_mul_of_nonneg_left (hc i hi) (by norm_num : (0:ℝ) ≤ 512)).trans
        (cross_le d e a b w hd hw hm i)
  rw [Finset.sum_const, nsmul_eq_mul, hu] at h
  norm_num at h
  by_contra! hbad
  obtain ⟨hz8,hz15⟩ := lt_min_iff.mp hbad
  have hh := mul_le_mul_of_nonneg_left hz15.le hy
  linarith

end Prognostics.Borel.Expansion
