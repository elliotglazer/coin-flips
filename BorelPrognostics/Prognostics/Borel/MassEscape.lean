import Prognostics.Borel.MassTails
import Prognostics.Borel.CompressionOrbit
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # From the absence of an invariant probability to counting obstructions

For an orbit with no counting obstruction, take a weak cluster point of
the uniform measures of its increasing finite suborbits. It is invariant.
Weak convergence controls clopen cylinders. A π-system induction extends
this to any one prescribed Borel event outside countably many obstructions.
No measurable choice of cluster points is needed.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section
namespace Prognostics.Borel

namespace MassExhaustion

private def emptyTest : MassExhaustion :=
  ⟨∅, fun _ => ∅, fun _ => MeasurableSet.empty, monotone_const, by simp⟩

variable (M : ℕ → Board → Measure Board) [∀ n x, IsProbabilityMeasure (M n x)]

/-- Bundling the finite orbit probabilities equips their space with the weak topology. -/
def prob (x : Board) (n : ℕ) : ProbabilityMeasure Board := ⟨M n x, inferInstance⟩

private def Controlled (E : Event) : Prop :=
  ∃ t : ℕ → MassExhaustion, ∀ x : Board, (∀ i, x ∉ (t i).escapes M) →
    ∀ (L : Filter ℕ), L ≤ atTop → ∀ μ : ProbabilityMeasure Board,
      Tendsto (prob M x) L (𝓝 μ) →
        Tendsto (fun n => (M n x).real E) L (𝓝 ((μ : Measure Board).real E))

private theorem controlled_clopen {E : Event} (hE : IsClopen E) : Controlled M E := by
  refine ⟨fun _ => emptyTest, ?_⟩
  intro x _ L _ μ hμ
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμ
    (show (μ : Measure Board) (frontier E) = 0 by rw [hE.frontier_eq, measure_empty])
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h

private theorem controlled_borel {E : Event} (hE : MeasurableSet E) : Controlled M E := by
  refine MeasurableSpace.induction_on_inter (C := fun A _ => Controlled M A)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
    (controlled_clopen M isClopen_empty) ?_ ?_ ?_ E hE
  · intro A hA
    obtain ⟨s, S, _, rfl⟩ := (mem_measurableCylinders A).mp hA
    exact controlled_clopen M ((isClopen_discrete S).preimage s.continuous_restrict)
  · intro A hA ih
    obtain ⟨t, ht⟩ := ih
    refine ⟨t, ?_⟩
    intro x hx L hL μ hμ
    have h := ht x hx L hL μ hμ
    simp only [measureReal_compl hA, probReal_univ]
    exact tendsto_const_nhds.sub h
  · intro A hd hA ih
    simp only [Controlled] at ih
    choose t ht using ih
    let U := partialUnions A hA
    let family : ℕ → ℕ → MassExhaustion
      | 0 => U.tail
      | i + 1 => t i
    refine ⟨fun n => family (Nat.unpair n).1 (Nat.unpair n).2, ?_⟩
    intro x hx L hL μ hμ
    have hx' (i j : ℕ) : x ∉ (family i j).escapes M := by
      simpa only [Nat.unpair_pair] using hx (Nat.pair i j)
    refine U.tendsto_carrier (M := M) (x := x) (μ := (μ : Measure Board)) hL ?_ (hx' 0)
    exact tendsto_partialUnions (ν := fun n => M n x) hA hd
      (fun i => ht i x (hx' (i+1)) L hL μ hμ)

/-- Maps that fix the orbit probabilities eventually fix every weak cluster point. -/
theorem exchangeable_limit {x : Board} {L : Filter ℕ} [L.NeBot] (hL : L ≤ atTop)
    {μ : ProbabilityMeasure Board} (hμ : Tendsto (prob M x) L (𝓝 μ))
    (hfix : ∀ σ : OrbitPerm, ∀ᶠ n in atTop, (M n x).map (rho σ.val) = M n x) :
    Exchangeable (μ : Measure Board) := by
  intro σ A hA
  have hc : Continuous (rho σ.val) :=
    continuous_pi fun i => continuous_apply (σ.val i)
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ hc
  have heq : μ.map hc.measurable.aemeasurable = μ := by
    refine tendsto_nhds_unique_of_eventuallyEq hmap hμ ?_
    filter_upwards [(hfix σ).filter_mono hL] with n hn
    exact Subtype.ext hn
  rw [← ProbabilityMeasure.map_apply' μ hc.measurable.aemeasurable hA, heq]

end MassExhaustion

/-- An invariant Borel set that supports no invariant probability is
covered by countably many finite doubling obstructions. -/
theorem mass_escape_cover (M : ℕ → Board → Measure Board)
    [∀ n x, IsProbabilityMeasure (M n x)]
    (hfix : ∀ x : Board, ∀ σ : OrbitPerm, ∀ᶠ n in atTop, (M n x).map (rho σ.val) = M n x)
    (X : Event) (hX : MeasurableSet X) (hon : ∀ x ∈ X, ∀ n, M n x X = 1)
    (hno : ¬ ∃ μ : Measure Board, IsProbabilityMeasure μ ∧ Exchangeable μ ∧ μ X = 1) :
    ∃ t : ℕ → MassExhaustion, X ⊆ ⋃ i, (t i).escapes M := by
  obtain ⟨t, ht⟩ := MassExhaustion.controlled_borel M hX
  refine ⟨t, ?_⟩
  intro x hx
  by_contra h
  have hout : ∀ i, x ∉ (t i).escapes M := fun i hi => h (mem_iUnion.mpr ⟨i, hi⟩)
  obtain ⟨μ, φ, hφ, hμ⟩ := CompactSpace.tendsto_subseq (MassExhaustion.prob M x)
  let L := Filter.map φ atTop
  have hL : L ≤ atTop := hφ.tendsto_atTop
  have hw : Tendsto (MassExhaustion.prob M x) L (𝓝 μ) := by
    rw [Tendsto, show L = Filter.map φ atTop from rfl, Filter.map_map]
    exact hμ
  refine hno ⟨μ, inferInstance, MassExhaustion.exchangeable_limit M hL hw (hfix x), ?_⟩
  have hlim := ht x hout L hL μ hw
  have hone : (μ : Measure Board).real X = 1 := by
    apply tendsto_nhds_unique hlim
    simp only [Measure.real, hon x hx, ENNReal.toReal_one]
    exact tendsto_const_nhds
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ X), ← Measure.real, hone, ENNReal.ofReal_one]

end Prognostics.Borel
