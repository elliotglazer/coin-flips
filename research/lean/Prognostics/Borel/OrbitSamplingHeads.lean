import Prognostics.Borel.LawMoments
import Prognostics.Borel.RepresentationOrbitMeasure

/-! # Finite sampling on prefix orbits

The uniform law on a prefix orbit has the same empirical frequency throughout
its support. A transposition argument then bounds the discrepancy between a
sample without replacement and iid sampling, for an all-heads test of size k,
by k²/n. The bound is independent of the board and includes endpoint biases.
-/

open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Prognostics.Borel

theorem frequency_of_mem_orbitLevel {n : ℕ} {x y : Board} (hy : y ∈ orbitLevel n x) :
    frequency y n = frequency x n := by
  obtain ⟨σ, hσ, rfl⟩ := mem_orbitLevel.mp hy
  unfold frequency
  congr 1
  refine Finset.sum_equiv σ.val ?_ (fun _ _ => rfl)
  intro i
  simp only [Finset.mem_range]
  constructor
  · intro hi
    by_contra! hh
    have he := σ.val.injective (hσ _ hh)
    exact (not_lt_of_ge hh) (he.symm ▸ hi)
  · intro hi
    by_contra! hh
    rw [hσ i hh] at hi
    exact (not_lt_of_ge hh) hi

theorem orbitMeasure_frequency_ae (n : ℕ) (x : Board) :
    ∀ᵐ y ∂orbitMeasure n x, frequency y n = frequency x n := by
  have hE : MeasurableSet {y : Board | frequency y n = frequency x n} :=
    measurableSet_eq_fun (measurable_frequency n) measurable_const
  exact (mem_ae_iff_prob_eq_one hE).mpr (orbitMeasure_full n x hE
    (fun _ hy => frequency_of_mem_orbitLevel hy))

theorem orbitMeasure_map_swap (x : Board) {i j n : ℕ} (hi : i < n) (hj : j < n) :
    (orbitMeasure n x).map (rho (Equiv.swap i j)) = orbitMeasure n x := by
  let σ : OrbitPerm := ⟨Equiv.swap i j, ((Set.finite_singleton j).insert i).subset (by
    intro k hk
    by_contra h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
    exact hk (Equiv.swap_apply_of_ne_of_ne h.1 h.2))⟩
  have hm (y : Board) : rho σ.val y ∈ orbitLevel n y :=
    mem_orbitLevel.mpr ⟨σ, fun k hk =>
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), rfl⟩
  have hmi (y : Board) : rho σ.inv.val y ∈ orbitLevel n y := hm y
  ext E hE
  rw [Measure.map_apply (measurable_rho _) hE, orbitMeasure_apply n x (measurable_rho _ hE),
    orbitMeasure_apply n x hE, orbitLevel_filter_card n x σ hm hmi]

private theorem sampling_step_bound {u v p m n : ℝ} {k : ℕ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hstep : p * u = m / n * u + (1 - m / n) * v)
    (hprev : |u - p ^ k| ≤ m ^ 2 / n) :
    |v - p ^ (k+1)| ≤ (m + 1) ^ 2 / n := by
  have huv : |v - u| ≤ 1 := abs_le.mpr
    ⟨by linarith [hu.1, hu.2, hv.1, hv.2], by linarith [hu.1, hu.2, hv.1, hv.2]⟩
  have he : v - p ^ (k+1) = p * (u - p ^ k) + m / n * (v - u) := by
    rw [pow_succ]
    linarith
  rw [he]
  calc
    _ ≤ |p * (u - p ^ k)| + |m / n * (v - u)| := abs_add_le _ _
    _ ≤ 1 * (m ^ 2 / n) + m / n * 1 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hp.1, abs_of_nonneg (div_nonneg hm hn)]
      exact add_le_add (mul_le_mul hp.2 hprev (abs_nonneg _) zero_le_one)
        (mul_le_mul_of_nonneg_left huv (div_nonneg hm hn))
    _ ≤ _ := by
      rw [one_mul, mul_one, ← add_div]
      exact div_le_div_of_nonneg_right (by nlinarith) hn

/-- The error of sampling a fixed all-heads event, uniformly in the board. -/
theorem orbitMeasure_headsOn_bound (x : Board) {n : ℕ} (s : Finset ℕ)
    (hs : s ⊆ Finset.range n) :
    |(orbitMeasure n x).real (headsOn s) - frequency x n ^ s.card| ≤
      (s.card : ℝ) ^ 2 / n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hss : s ⊆ Finset.range n := (Finset.subset_insert _ _).trans hs
    have hin := Finset.mem_range.mp (hs (Finset.mem_insert_self i s))
    have he := Exchangeable.real_headsOn_step s (j := i) (n := n)
      (fun j hj => orbitMeasure_map_swap x hj hin) hss hin hi (orbitMeasure_frequency_ae n x)
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    exact sampling_step_bound ⟨measureReal_nonneg, measureReal_le_one⟩
      ⟨measureReal_nonneg, measureReal_le_one⟩ (frequency_mem_Icc x n) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) he (ih hss)

theorem tendsto_orbit_headsOn_sub_bern (x : Board) (s : Finset ℕ) :
    Tendsto (fun n => (orbitMeasure n x).real (headsOn s) -
      (bern (Exchangeable.empiricalBias n x)).real (headsOn s)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat ((s.card : ℝ) ^ 2))
  obtain ⟨N, hN⟩ := s.exists_nat_subset_range
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.norm_eq_abs, measureReal_def (bern _), bern_headsOn,
    ENNReal.toReal_ofReal (pow_nonneg (Exchangeable.empiricalBias n x).property.1 _)]
  exact orbitMeasure_headsOn_bound x s (hN.trans (Finset.range_mono hn))

end Prognostics.Borel
