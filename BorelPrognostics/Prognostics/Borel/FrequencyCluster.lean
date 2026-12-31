import Prognostics.Borel.Frequency
import Prognostics.Borel.CompressionOrbit
import Mathlib.Topology.Order.LiminfLimsup

/-!
# An invariant Borel cluster point of empirical frequencies

Finite coordinate permutations eventually preserve every prefix average.
Taking a liminf therefore selects an invariant accumulation point on *all*
boards, including boards without a limiting frequency.
-/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section
namespace Prognostics.Borel

theorem frequency_eventuallyEq (σ : OrbitPerm) (x : Board) :
    frequency (rho σ.val x) =ᶠ[atTop] frequency x := by
  obtain ⟨N, hN⟩ := σ.property.bddAbove
  filter_upwards [eventually_gt_atTop N] with n hn
  have hfix {i : ℕ} (hi : n ≤ i) : σ.val i = i := by
    by_contra h
    have hle : i ≤ N := hN h
    omega
  unfold frequency
  congr 1
  refine Finset.sum_bij (fun i _ => σ.val i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi ⊢
    by_contra! h
    have he : σ.val i = i := σ.val.injective (hfix h)
    omega
  · exact fun _ _ _ _ h => σ.val.injective h
  · intro j hj
    obtain ⟨i, rfl⟩ := σ.val.surjective j
    refine ⟨i, ?_, rfl⟩
    rw [Finset.mem_range] at hj ⊢
    by_contra! h
    rw [hfix h] at hj
    omega
  · exact fun _ _ => rfl

theorem frequencySet_invariant (σ : OrbitPerm) (p : Bias) :
    rho σ.val ⁻¹' frequencySet p = frequencySet p := by
  ext x
  exact tendsto_congr' (frequency_eventuallyEq σ x)

private theorem liminf_frequency_subseq (x : Board) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => frequency x (φ n)) atTop (𝓝 (liminf (frequency x) atTop)) := by
  have hu : IsBoundedUnder (· ≤ ·) atTop (frequency x) :=
    isBoundedUnder_of_eventually_le (a := 1)
      (Eventually.of_forall fun n => (frequency_mem_Icc x n).2)
  have hl : IsBoundedUnder (· ≥ ·) atTop (frequency x) :=
    isBoundedUnder_of_eventually_ge (a := 0)
      (Eventually.of_forall fun n => (frequency_mem_Icc x n).1)
  obtain ⟨ψ, hψ, htop⟩ := exists_seq_tendsto_liminf hu.isCoboundedUnder_ge hl
  obtain ⟨φ, hφ, hcomp⟩ := strictMono_subseq_of_tendsto_atTop htop
  exact ⟨ψ ∘ φ, hcomp, hψ.comp hφ.tendsto_atTop⟩

private theorem liminf_frequency_mem (x : Board) :
    liminf (frequency x) atTop ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨φ, _, hφ⟩ := liminf_frequency_subseq x
  exact isClosed_Icc.mem_of_tendsto hφ
    (Eventually.of_forall fun n => frequency_mem_Icc x (φ n))

/-- The smallest accumulation point of the prefix frequencies. -/
def clusterBias (x : Board) : Bias :=
  ⟨liminf (frequency x) atTop, liminf_frequency_mem x⟩

theorem measurable_clusterBias : Measurable clusterBias :=
  (Measurable.liminf measurable_frequency).subtype_mk

theorem clusterBias_invariant (σ : OrbitPerm) (x : Board) :
    clusterBias (rho σ.val x) = clusterBias x :=
  Subtype.ext (liminf_congr (frequency_eventuallyEq σ x))

theorem clusterBias_subseq (x : Board) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => frequency x (φ n)) atTop (𝓝 (clusterBias x).val) :=
  liminf_frequency_subseq x

theorem clusterBias_of_mem_frequencySet {x : Board} {p : Bias}
    (hx : x ∈ frequencySet p) : clusterBias x = p := by
  change Tendsto (frequency x) atTop (𝓝 p.val) at hx
  exact Subtype.ext hx.liminf_eq

theorem clusterBias_ae (p : Bias) : ∀ᵐ x ∂bern p, clusterBias x = p :=
  (frequencySet_ae p).mono fun _ hx => clusterBias_of_mem_frequencySet hx

end Prognostics.Borel
