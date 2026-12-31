import Prognostics.Borel.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Vanishing cylinder masses at interior biases

The probability of an arbitrary length-`n` prefix is at most the `n`th power of
the larger one-bit probability. In particular no board has positive mass at an
interior bias. The quantitative bound does not require the bias to be interior.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace Prognostics.Borel

theorem coinMax_lt_one (p : Bias) (hp : 0 < p.val) (hp' : p.val < 1) :
    max (ENNReal.ofReal p.val) (ENNReal.ofReal (1 - p.val)) < 1 :=
  max_lt (ENNReal.ofReal_lt_one.mpr hp') (ENNReal.ofReal_lt_one.mpr (sub_lt_self 1 hp))

theorem bern_prefix_le (p : Bias) (x : Board) (n : ℕ) :
    bern p {y : Board | ∀ i < n, y i = x i} ≤
      (max (ENNReal.ofReal p.val) (ENNReal.ofReal (1 - p.val))) ^ n := by
  have h : {y : Board | ∀ i < n, y i = x i} =
      Set.pi (↑(Finset.range n) : Set ℕ) (fun i => {x i}) := by
    ext y
    simp [Set.mem_pi]
  rw [h, bern, Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _)]
  calc
    _ ≤ ∏ _i ∈ Finset.range n, max (ENNReal.ofReal p.val) (ENNReal.ofReal (1 - p.val)) := by
      apply Finset.prod_le_prod'
      intro i _
      cases x i <;> simp [coin]
    _ = _ := by rw [Finset.prod_const, Finset.card_range]

theorem noAtoms_bern (p : Bias) (hp : 0 < p.val) (hp' : p.val < 1) : NoAtoms (bern p) := by
  constructor
  intro x
  refine le_antisymm (ge_of_tendsto'
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (coinMax_lt_one p hp hp')) ?_) bot_le
  intro n
  refine le_trans (measure_mono ?_) (bern_prefix_le p x n)
  exact singleton_subset_iff.mpr (fun _ _ => rfl)

end Prognostics.Borel
