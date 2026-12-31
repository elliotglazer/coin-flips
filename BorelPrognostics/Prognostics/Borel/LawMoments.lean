import Prognostics.Borel.LawHeads
import Prognostics.Borel.Frequency
import Prognostics.Borel.CompressionOrbit
import Mathlib.Tactic.Ring

/-! # Mixed empirical moments under exchangeability

To remove one power of the empirical mean, expand it as an average of
coordinates. Every index outside the prescribed all-heads event contributes
the same integral, by a single transposition inside the averaging interval.
The indices already prescribed have weight tending to zero. This avoids
an asymptotic counting argument about sampling with replacement.
-/

open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Prognostics.Borel

@[simp] theorem mem_headsOn_insert {s : Finset ℕ} {i : ℕ} {x : Board} :
    x ∈ headsOn (insert i s) ↔ x i = true ∧ x ∈ headsOn s := by
  simp only [mem_headsOn, Finset.forall_mem_insert]

namespace Exchangeable

def empiricalBias (n : ℕ) (x : Board) : Bias :=
  ⟨frequency x n, frequency_mem_Icc x n⟩

theorem measurable_empiricalBias (n : ℕ) : Measurable (empiricalBias n) :=
  (measurable_frequency n).subtype_mk

theorem map_rho_eq {μ : Measure Board} (h : Exchangeable μ) (σ : OrbitPerm) :
    μ.map (rho σ.val) = μ := by
  ext A hA
  rw [Measure.map_apply (measurable_rho _) hA, h σ A hA]

private def transposition (i j : ℕ) : OrbitPerm :=
  ⟨Equiv.swap i j, ((Set.finite_singleton j).insert i).subset (by
    intro k hk
    by_contra h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    exact hk (Equiv.swap_apply_of_ne_of_ne h.1 h.2))⟩

private theorem frequency_swap {i j n : ℕ} (hi : i < n) (hj : j < n) (x : Board) :
    frequency (rho (Equiv.swap i j) x) n = frequency x n := by
  unfold frequency
  congr 1
  refine Finset.sum_equiv (Equiv.swap i j) ?_ (fun _ _ => rfl)
  intro a
  simp only [Finset.mem_range, Equiv.swap_apply_def]
  split_ifs <;> omega

private def weighted (s : Finset ℕ) (k n : ℕ) : Board → ℝ :=
  (headsOn s).indicator fun x => frequency x n ^ k

private theorem integrable_weighted (μ : Measure Board) [IsFiniteMeasure μ]
    (s : Finset ℕ) (k n : ℕ) : Integrable (weighted s k n) μ := by
  refine Integrable.indicator ?_ (measurableSet_headsOn s)
  refine Integrable.of_bound ((measurable_frequency n).pow_const k).aestronglyMeasurable 1
    (ae_of_all _ fun x => ?_)
  obtain ⟨hlo, hhi⟩ := frequency_mem_Icc x n
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlo _)]
  exact pow_le_one₀ hlo hhi

private theorem weighted_succ (s : Finset ℕ) (k n : ℕ) (x : Board) :
    weighted s (k + 1) n x = (∑ i ∈ Finset.range n, weighted (insert i s) k n x) / n := by
  by_cases hx : x ∈ headsOn s
  · have hhead (i : ℕ) : weighted (insert i s) k n x = frequency x n ^ k * headValue (x i) := by
      by_cases hi : x i = true <;>
        simp only [weighted, Set.indicator, mem_headsOn_insert, hx, hi, true_and, false_and,
          Bool.false_eq_true, if_true, if_false, headValue, mul_one, mul_zero]
    simp_rw [hhead]
    rw [weighted, Set.indicator_of_mem hx, pow_succ, ← Finset.mul_sum, mul_div_assoc]
    rfl
  · simp only [weighted, Set.indicator, mem_headsOn_insert, hx, and_false, if_false,
      Finset.sum_const_zero, zero_div]

private theorem weighted_swap {s : Finset ℕ} {i j n : ℕ} (k : ℕ)
    (hi : i < n) (hj : j < n) (hsi : i ∉ s) (hsj : j ∉ s) (x : Board) :
    weighted (insert i s) k n (rho (Equiv.swap i j) x) = weighted (insert j s) k n x := by
  have heq : Set.EqOn (rho (Equiv.swap i j) x) x (s : Set ℕ) := by
    intro a ha
    exact congrArg x (Equiv.swap_apply_of_ne_of_ne
      (fun h => hsi (h ▸ ha)) (fun h => hsj (h ▸ ha)))
  have hs : rho (Equiv.swap i j) x ∈ headsOn s ↔ x ∈ headsOn s := by
    exact ⟨fun h a ha => (heq ha).symm.trans (h a ha),
      fun h a ha => (heq ha).trans (h a ha)⟩
  have he : rho (Equiv.swap i j) x i = x j := congrArg x (Equiv.swap_apply_left i j)
  have hiff : rho (Equiv.swap i j) x ∈ headsOn (insert i s) ↔ x ∈ headsOn (insert j s) := by
    rw [mem_headsOn_insert, mem_headsOn_insert, he, hs]
  unfold weighted
  by_cases hx : x ∈ headsOn (insert j s)
  · rw [Set.indicator_of_mem (hiff.mpr hx), Set.indicator_of_mem hx, frequency_swap hi hj]
  · rw [Set.indicator_of_notMem (mt hiff.mp hx), Set.indicator_of_notMem hx]

private def moment (μ : Measure Board) (s : Finset ℕ) (k n : ℕ) : ℝ :=
  ∫ x, weighted s k n x ∂μ

variable {μ : Measure Board} [IsFiniteMeasure μ]

private theorem moment_swap {s : Finset ℕ} {i j n : ℕ}
    (h : μ.map (rho (Equiv.swap i j)) = μ)
    (k : ℕ) (hi : i < n) (hj : j < n) (hsi : i ∉ s) (hsj : j ∉ s) :
    moment μ (insert i s) k n = moment μ (insert j s) k n := by
  calc
    _ = ∫ x, weighted (insert i s) k n x ∂(μ.map (rho (Equiv.swap i j))) := by
      rw [h]
      rfl
    _ = ∫ x, weighted (insert i s) k n (rho (Equiv.swap i j) x) ∂μ := by
      rw [integral_map (measurable_rho _).aemeasurable]
      rw [h]
      exact (integrable_weighted μ _ _ _).aestronglyMeasurable
    _ = _ := integral_congr_ae (ae_of_all μ (weighted_swap k hi hj hsi hsj))

private theorem moment_succ (μ : Measure Board) [IsFiniteMeasure μ]
    (s : Finset ℕ) (k n : ℕ) :
    moment μ s (k+1) n = (∑ i ∈ Finset.range n, moment μ (insert i s) k n) / n := by
  unfold moment
  simp_rw [weighted_succ]
  rw [integral_div, integral_finsetSum _ (fun i _ => integrable_weighted μ (insert i s) k n)]

private theorem moment_step (s : Finset ℕ) (k : ℕ) {j n : ℕ}
    (h : ∀ i < n, μ.map (rho (Equiv.swap i j)) = μ)
    (hs : s ⊆ Finset.range n) (hj : j < n) (hsj : j ∉ s) :
    moment μ s (k+1) n = (s.card : ℝ) / n * moment μ s k n +
      (1 - (s.card : ℝ) / n) * moment μ (insert j s) k n := by
  have ha : (∑ i ∈ Finset.range n \ s, moment μ (insert i s) k n) =
      ∑ _i ∈ Finset.range n \ s, moment μ (insert j s) k n := by
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi, his⟩ := Finset.mem_sdiff.mp hi
    exact moment_swap (h i (Finset.mem_range.mp hi)) k (Finset.mem_range.mp hi) hj his hsj
  have hb : (∑ i ∈ s, moment μ (insert i s) k n) = ∑ _i ∈ s, moment μ s k n := by
    exact Finset.sum_congr rfl fun i hi => by rw [Finset.insert_eq_of_mem hi]
  have hcard : s.card ≤ n := by simpa using Finset.card_le_card hs
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_le j |>.trans_lt hj))
  rw [moment_succ, ← Finset.sum_sdiff hs, ha, hb, Finset.sum_const, Finset.sum_const,
    Finset.card_sdiff_of_subset hs, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hcard]
  calc
    _ = (s.card : ℝ) / n * moment μ s k n +
      ((n : ℝ) / n - (s.card : ℝ) / n) * moment μ (insert j s) k n := by ring
    _ = _ := by rw [div_self hn]

omit [IsFiniteMeasure μ] in
private theorem moment_zero (s : Finset ℕ) (n : ℕ) :
    moment μ s 0 n = μ.real (headsOn s) := by
  simp only [moment, weighted, pow_zero]
  exact integral_indicator_one (measurableSet_headsOn s)

/-- An exact finite sampling identity. The law needs to be invariant only
under swaps with the new coordinate, inside the averaging interval. -/
theorem real_headsOn_step (s : Finset ℕ) {j n : ℕ} {p : ℝ}
    (h : ∀ i < n, μ.map (rho (Equiv.swap i j)) = μ)
    (hs : s ⊆ Finset.range n) (hj : j < n) (hsj : j ∉ s)
    (hp : ∀ᵐ x ∂μ, frequency x n = p) :
    p * μ.real (headsOn s) =
      (s.card : ℝ) / n * μ.real (headsOn s) +
        (1 - (s.card : ℝ) / n) * μ.real (headsOn (insert j s)) := by
  have he : moment μ s 1 n = p * μ.real (headsOn s) := by
    rw [← integral_indicator_one (measurableSet_headsOn s), ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hp] with x hx
    by_cases hxs : x ∈ headsOn s <;> simp [weighted, hxs, hx]
  rw [← he, moment_step s 0 h hs hj hsj, moment_zero, moment_zero]

private theorem tendsto_moment (h : Exchangeable μ) (s t : Finset ℕ) (hd : Disjoint s t) :
    Tendsto (moment μ s t.card) atTop (𝓝 (μ.real (headsOn (s ∪ t)))) := by
  induction t using Finset.induction_on generalizing s with
  | empty =>
    simp only [Finset.card_empty, Finset.union_empty]
    have he : moment μ s 0 = fun _ => μ.real (headsOn s) := funext (moment_zero s)
    rw [he]
    exact tendsto_const_nhds
  | @insert j t hj ih =>
    have hsj : j ∉ s := fun hjs => Finset.disjoint_left.mp hd hjs (Finset.mem_insert_self _ _)
    have hst : Disjoint s t := hd.mono_right (Finset.subset_insert _ _)
    have hst' : Disjoint (insert j s) t := Finset.disjoint_insert_left.mpr ⟨hj, hst⟩
    have hdiv := tendsto_const_div_atTop_nhds_zero_nat (s.card : ℝ)
    have hc := (hdiv.mul (ih s hst)).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv).mul (ih (insert j s) hst'))
    rw [zero_mul, sub_zero, one_mul, zero_add, Finset.insert_union] at hc
    rw [Finset.card_insert_of_notMem hj, Finset.union_insert]
    refine hc.congr' ?_
    obtain ⟨N, hN⟩ := s.exists_nat_subset_range
    filter_upwards [eventually_ge_atTop N, eventually_gt_atTop j] with n hn hjn
    exact (moment_step s t.card (j := j) (n := n) (μ := μ)
      (fun i _ => h.map_rho_eq (transposition i j)) (hN.trans (Finset.range_mono hn))
      hjn hsj).symm

/-- For an exchangeable finite law the limit of each empirical moment is the
mass of any all-heads event of the same degree. -/
theorem tendsto_frequency_moment (h : Exchangeable μ) (s : Finset ℕ) :
    Tendsto (fun n => ∫ x : Board, frequency x n ^ s.card ∂μ) atTop
      (𝓝 (μ.real (headsOn s))) := by
  have hm := h.tendsto_moment ∅ s (by simp)
  change Tendsto (fun n => moment μ ∅ s.card n) _ _ at hm
  simpa only [moment, weighted, headsOn_empty, Set.indicator_univ, Finset.empty_union] using hm

end Exchangeable
end Prognostics.Borel
