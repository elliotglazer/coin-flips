import Prognostics.Borel.MassAtoms
import Prognostics.Borel.MassIntervals
import Prognostics.Borel.LawKernel
import Mathlib.Topology.Instances.CantorSet

/-! # Countably many disjoint open sets with specified Bernoulli masses

The open sets may depend on the bias. Their membership relations are
jointly Borel. The construction orders binary boards by their images in
the Cantor subset of the real line and uses consecutive open mass bands.
-/

open MeasureTheory Set Function
open scoped ENNReal
noncomputable section

namespace Prognostics.Borel

/-- Prescribe exact masses in every interior fiber. When the sum is one
the remaining closed set is null at the given bias. -/
theorem open_bern_allocation_eq {a : Bias → ℕ → ℝ≥0∞}
    (ha : ∀ n, Measurable (fun p => a p n))
    (hsum : ∀ p, ∑' n, a p n ≤ 1) :
    ∃ U : Bias → ℕ → Event,
      (∀ n, MeasurableSet {u : Bias × Board | u.2 ∈ U u.1 n}) ∧
      (∀ p, Pairwise (Disjoint on U p)) ∧ (∀ p n, IsOpen (U p n)) ∧
      ∀ p : Bias, 0 < p.val → p.val < 1 → ∀ n, bern p (U p n) = a p n := by
  let z : Board → ℝ := fun x => (cantorSetHomeomorphNatToBool.symm x).val
  have hz : Continuous z :=
    continuous_subtype_val.comp cantorSetHomeomorphNatToBool.symm.continuous
  have hi : Injective z :=
    Subtype.val_injective.comp cantorSetHomeomorphNatToBool.symm.injective
  let s := fun p n => ∑ i ∈ Finset.range n, a p i
  have hs (n : ℕ) : Measurable (fun p => s p n) :=
    Finset.measurable_sum _ (fun i _ => ha i)
  have step (p n) : s p (n+1) = s p n + a p n :=
    Finset.sum_range_succ _ _
  have hmono (p) : Monotone (s p) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [step]
    exact le_self_add
  have hle (p n) : s p n ≤ 1 :=
    (ENNReal.sum_le_tsum (Finset.range n)).trans (hsum p)
  let U := fun p n => RationalMass.band z (bern p) (s p n) (s p (n+1))
  refine ⟨U, ?_, ?_, fun _ _ => RationalMass.isOpen_band hz _ _ _, ?_⟩
  · intro n
    exact RationalMass.measurableSet_band hz.measurable (κ := bern)
      (fun _ h => measurable_bern_apply h) (hs n) (hs (n+1))
  · intro p i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact RationalMass.band_disjoint (hmono p h)
    · exact (RationalMass.band_disjoint (z := z) (μ := bern p) (hmono p h)).symm
  · intro p hp hp' n
    letI := noAtoms_bern p hp hp'
    unfold U
    rw [RationalMass.measure_band hz.measurable hi (hmono p (Nat.le_succ n))
        (by rw [measure_univ]; exact hle p (n+1)),
      step, ENNReal.add_sub_cancel_left (ne_top_of_le_ne_top ENNReal.one_ne_top (hle p n))]

/-- With positive unused mass one may strictly exceed every requested
mass while preserving both disjointness and joint Borel measurability. -/
theorem open_bern_allocation {a : Bias → ℕ → ℝ≥0∞}
    (ha : ∀ n, Measurable (fun p => a p n))
    (hsum : ∀ p, ∑' n, a p n < 1) :
    ∃ U : Bias → ℕ → Event,
      (∀ n, MeasurableSet {u : Bias × Board | u.2 ∈ U u.1 n}) ∧
      (∀ p, Pairwise (Disjoint on U p)) ∧ (∀ p n, IsOpen (U p n)) ∧
      ∀ p : Bias, 0 < p.val → p.val < 1 → ∀ n, a p n < bern p (U p n) := by
  obtain ⟨δ, hδ, hδsum⟩ :=
    ENNReal.exists_pos_sum_of_countable' (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) ℕ
  let gap := fun p => 1 - ∑' n, a p n
  let b := fun p n => a p n + gap p * δ n
  have hg : Measurable gap := measurable_const.sub (Measurable.tsum ha)
  have hb (n : ℕ) : Measurable (fun p => b p n) := (ha n).add (hg.mul_const _)
  have hbsum (p) : ∑' n, b p n ≤ 1 := by
    unfold b
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
    calc
      _ ≤ (∑' n, a p n) + gap p * 1 := add_le_add_right (mul_le_mul_right hδsum.le _) _
      _ = 1 := by unfold gap; rw [mul_one, add_tsub_cancel_of_le (hsum p).le]
  obtain ⟨U, hm, hd, ho, heq⟩ := open_bern_allocation_eq hb hbsum
  refine ⟨U, hm, hd, ho, fun p hp hp' n => ?_⟩
  rw [heq p hp hp' n]
  have htop : a p n ≠ ∞ :=
    ENNReal.ne_top_of_tsum_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (hsum p).le) n
  have hgap : 0 < gap p := tsub_pos_iff_lt.mpr (hsum p)
  have hpos : 0 < gap p * δ n :=
    pos_iff_ne_zero.mpr (mul_ne_zero hgap.ne' (hδ n).ne')
  simpa only [add_zero] using ENNReal.add_lt_add_left htop hpos

end Prognostics.Borel
