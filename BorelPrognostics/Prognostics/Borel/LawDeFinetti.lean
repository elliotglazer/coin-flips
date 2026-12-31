import Prognostics.Borel.LawMoments
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # Binary de Finetti theorem for finite-coordinate exchangeability

Compactness of probability measures on the closed unit interval supplies a
cluster point of the empirical-bias distributions. All of its moments are
fixed by the masses of all-heads events. These events form a generating
π-system on binary boards, so their masses identify the required mixture.
-/

open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Prognostics.Borel

namespace Exchangeable

def empiricalLaw (μ : Measure Board) [IsProbabilityMeasure μ] (n : ℕ) :
    ProbabilityMeasure Bias :=
  ⟨μ.map (empiricalBias n),
    Measure.isProbabilityMeasure_map (measurable_empiricalBias n).aemeasurable⟩

variable {μ : Measure Board} [IsProbabilityMeasure μ]

theorem empiricalLaw_integral (k n : ℕ) :
    (∫ p : Bias, p.val ^ k ∂(empiricalLaw μ n : Measure Bias)) =
      ∫ x : Board, frequency x n ^ k ∂μ := by
  exact integral_map (measurable_empiricalBias n).aemeasurable
    (f := fun p : Bias => p.val ^ k) (by fun_prop)

/-- Every weak cluster point of the empirical laws yields the original law by mixing. -/
theorem eq_bind_bern_of_clusterPt (h : Exchangeable μ) {ν : ProbabilityMeasure Bias}
    (hν : ClusterPt ν (Filter.map (empiricalLaw μ) atTop)) :
    μ = (ν : Measure Bias).bind bern := by
  haveI : NeBot (𝓝 ν ⊓ Filter.map (empiricalLaw μ) atTop) := hν
  apply ext_headsOn
  intro s
  let J : ProbabilityMeasure Bias → ℝ :=
    fun η => ∫ p : Bias, p.val ^ s.card ∂(η : Measure Bias)
  have hJ : Continuous J :=
    ProbabilityMeasure.continuous_integral_continuousMap
      (⟨fun p : Bias => p.val ^ s.card, by fun_prop⟩ : ContinuousMap Bias ℝ)
  have hT : Tendsto J (Filter.map (empiricalLaw μ) atTop) (𝓝 (μ.real (headsOn s))) := by
    rw [Filter.tendsto_map'_iff]
    simp only [J, Function.comp_def, empiricalLaw_integral]
    exact h.tendsto_frequency_moment s
  have he : J ν = μ.real (headsOn s) :=
    tendsto_nhds_unique ((hJ.tendsto ν).mono_left
      (show 𝓝 ν ⊓ Filter.map (empiricalLaw μ) atTop ≤ 𝓝 ν from inf_le_left))
      (hT.mono_left inf_le_right)
  rw [bind_bern_headsOn]
  change μ (headsOn s) = ENNReal.ofReal (J ν)
  rw [he, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem exists_bind_bern (h : Exchangeable μ) :
    ∃ ν : Measure Bias, IsProbabilityMeasure ν ∧ μ = ν.bind bern := by
  obtain ⟨ν, hν⟩ := exists_clusterPt_of_compactSpace (Filter.map (empiricalLaw μ) atTop)
  exact ⟨ν, ν.property, h.eq_bind_bern_of_clusterPt hν⟩

end Exchangeable

/-- The binary de Finetti input used in the orbit-compression argument. -/
theorem deFinetti : DeFinetti := by
  intro μ hμ he
  obtain ⟨ν, hν, h⟩ := he.exists_bind_bern
  refine ⟨ν, hν, fun A hA => ?_⟩
  rw [h, Measure.bind_apply hA measurable_bern.aemeasurable]

end Prognostics.Borel
