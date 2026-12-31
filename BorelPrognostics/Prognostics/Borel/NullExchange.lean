import Prognostics.Borel.CompressionOrbit
import Prognostics.Borel.LawProduct

/-!
# Invariant events of positive exchangeable probability

Restriction to an invariant Borel set and normalization preserve
exchangeability. This elementary argument works without a zero-one law.
-/

open Set MeasureTheory
noncomputable section
namespace Prognostics.Borel

theorem Exchangeable.normalize_restrict {μ : Measure Board} [IsProbabilityMeasure μ]
    (he : Exchangeable μ) {X : Event} (hX : MeasurableSet X)
    (hinv : ∀ σ : OrbitPerm, rho σ.val ⁻¹' X = X) (hx : μ X ≠ 0) :
    ∃ ν : Measure Board, IsProbabilityMeasure ν ∧ Exchangeable ν ∧ ν X = 1 := by
  let ν := (μ X)⁻¹ • μ.restrict X
  have hu : μ X ≠ ⊤ := measure_ne_top _ _
  have hν : IsProbabilityMeasure ν := by
    constructor
    unfold ν
    rw [Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, ENNReal.inv_mul_cancel hx hu]
  refine ⟨ν, hν, ?_, ?_⟩
  · intro σ A hA
    have hpre : (rho σ.val ⁻¹' A) ∩ X = rho σ.val ⁻¹' (A ∩ X) := by
      rw [preimage_inter, hinv]
    unfold ν
    rw [Measure.smul_apply, Measure.smul_apply,
      Measure.restrict_apply (measurable_rho _ hA), Measure.restrict_apply hA,
      hpre, he σ _ (hA.inter hX)]
  · unfold ν
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hX, inter_self,
      ENNReal.inv_mul_cancel hx hu]

/-- Absence of an invariant probability on X forces every Bernoulli law
to give X zero mass. -/
theorem bern_zero_of_no_exchangeable {X : Event} (hX : MeasurableSet X)
    (hinv : ∀ σ : OrbitPerm, rho σ.val ⁻¹' X = X)
    (hno : ¬ ∃ μ : Measure Board, IsProbabilityMeasure μ ∧ Exchangeable μ ∧ μ X = 1)
    (p : Bias) : bern p X = 0 := by
  have he : Exchangeable (bern p) :=
    fun σ _ hA => bern_preimage p σ.val.injective hA
  by_contra hx
  exact hno (he.normalize_restrict hX hinv hx)

end Prognostics.Borel
