import Prognostics.Borel.FrequencyAgreement
import Prognostics.Borel.LawMaps

/-!
# Combining two empirical frequencies

A common even and odd limit forces the full limit.  This is a deterministic
statement for all boards.  The split below counts the unpaired even bit
in prefixes of odd length.
-/

open Filter
open scoped Topology

noncomputable section
namespace Prognostics.Borel

def headCount (x : Board) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, headValue (x i)

theorem headCount_succ (x : Board) (n : ℕ) :
    headCount x (n+1) = headCount x n + headValue (x n) :=
  Finset.sum_range_succ _ n

theorem headCount_split (x : Board) (n : ℕ) :
    headCount x n = headCount (even x) ((n+1)/2) + headCount (odd x) (n/2) := by
  induction n with
  | zero => simp [headCount]
  | succ n ih =>
    rw [headCount_succ x, ih]
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · rw [show (n.succ+1)/2 = (n+1)/2 + 1 by omega,
          show n.succ/2 = n/2 by omega, headCount_succ (even x)]
      have h : even x (n/2) = x n := by
        unfold even
        rw [show 2 * (n/2) = n by omega]
      rw [h, add_right_comm]
    · rw [show (n.succ+1)/2 = (n+1)/2 by omega,
          show n.succ/2 = n/2 + 1 by omega, headCount_succ (odd x)]
      have h : odd x (n/2) = x n := by
        unfold odd
        rw [show 2 * (n/2) + 1 = n by omega]
      rw [h, add_assoc]

private theorem halves_cast (n : ℕ) :
    (n : ℝ) = (((n+1)/2 : ℕ) : ℝ) + ((n/2 : ℕ) : ℝ) := by
  rw [← Nat.cast_add, show (n+1)/2 + n/2 = n by omega]

/-- Squeeze the weighted average between a lower bound for both halves
and an upper bound for both halves. -/
theorem mem_frequencySet_of_even_odd {x : Board} {p : Bias}
    (he : even x ∈ frequencySet p) (ho : odd x ∈ frequencySet p) :
    x ∈ frequencySet p := by
  change Tendsto (frequency (even x)) atTop (𝓝 p.val) at he
  change Tendsto (frequency (odd x)) atTop (𝓝 p.val) at ho
  change Tendsto (frequency x) atTop (𝓝 p.val)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨N, hN⟩ := eventually_atTop.1 (((tendsto_order.mp he).1 a ha).and
      ((tendsto_order.mp ho).1 a ha))
    filter_upwards [eventually_ge_atTop (2*N+2)] with n hn
    have h₁ : a < headCount (even x) ((n+1)/2) / (((n+1)/2 : ℕ) : ℝ) :=
      (hN ((n+1)/2) (by omega)).1
    have h₂ : a < headCount (odd x) (n/2) / ((n/2 : ℕ) : ℝ) :=
      (hN (n/2) (by omega)).2
    change a < headCount x n / (n : ℝ)
    rw [lt_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < n)), headCount_split,
      halves_cast n, mul_add]
    exact add_lt_add
      ((lt_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < (n+1)/2))).mp h₁)
      ((lt_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < n/2))).mp h₂)
  · intro b hb
    obtain ⟨N, hN⟩ := eventually_atTop.1 (((tendsto_order.mp he).2 b hb).and
      ((tendsto_order.mp ho).2 b hb))
    filter_upwards [eventually_ge_atTop (2*N+2)] with n hn
    have h₁ : headCount (even x) ((n+1)/2) / (((n+1)/2 : ℕ) : ℝ) < b :=
      (hN ((n+1)/2) (by omega)).1
    have h₂ : headCount (odd x) (n/2) / ((n/2 : ℕ) : ℝ) < b :=
      (hN (n/2) (by omega)).2
    change headCount x n / (n : ℝ) < b
    rw [div_lt_iff₀ (Nat.cast_pos.mpr (by omega : 0 < n)), headCount_split,
      halves_cast n, mul_add]
    exact add_lt_add
      ((div_lt_iff₀ (Nat.cast_pos.mpr (by omega : 0 < (n+1)/2))).mp h₁)
      ((div_lt_iff₀ (Nat.cast_pos.mpr (by omega : 0 < n/2))).mp h₂)

theorem interleave_mem_frequencySet {x y : Board} {p : Bias}
    (hx : x ∈ frequencySet p) (hy : y ∈ frequencySet p) :
    interleave x y ∈ frequencySet p :=
  mem_frequencySet_of_even_odd (by simpa using hx) (by simpa using hy)

theorem frequencyAgree_even_odd_full {x : Board} (h : x ∈ frequencyAgree even odd) :
    x ∈ frequencyAgree id even := by
  obtain ⟨p, he, ho⟩ := h
  exact ⟨p, mem_frequencySet_of_even_odd he ho, he⟩

end Prognostics.Borel
