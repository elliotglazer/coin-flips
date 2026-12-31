import Prognostics.Borel.FrequencyMixture
import Prognostics.Borel.LawDeFinetti
import Prognostics.Borel.LawProduct

/-!
# Canonical representation of exchangeable probability laws

The de Finetti measure is the law of the empirical limit. In particular the
empirical distributions converge weakly to that measure, and every fixed
countable family of injective coordinate selections has the same limiting
frequency almost surely.
-/

open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Prognostics.Borel

theorem exchangeable_bind_bern (ν : Measure Bias) : Exchangeable (ν.bind bern) := by
  intro σ E hE
  rw [Measure.bind_apply (hE.preimage (measurable_rho σ.val)) measurable_bern.aemeasurable,
    Measure.bind_apply hE measurable_bern.aemeasurable]
  exact lintegral_congr_ae (Eventually.of_forall fun p => bern_preimage p σ.val.injective hE)

namespace Exchangeable

variable {μ : Measure Board} [IsProbabilityMeasure μ]

/-- Canonical de Finetti formula with the empirical limit as parameter. -/
theorem eq_estimate_bind_bern (h : Exchangeable μ) :
    μ = (μ.map estimate).bind bern := by
  obtain ⟨ν, _, he⟩ := h.exists_bind_bern
  rw [he, map_estimate_bind_bern]

theorem existsUnique_mixing (h : Exchangeable μ) :
    ∃! ν : Measure Bias, IsProbabilityMeasure ν ∧
      ∀ E : Event, MeasurableSet E → μ E = ∫⁻ p, bern p E ∂ν := by
  refine ⟨μ.map estimate,
    ⟨Measure.isProbabilityMeasure_map measurable_estimate.aemeasurable,
      eq_bind_bern_iff.mp h.eq_estimate_bind_bern⟩, ?_⟩
  rintro ν ⟨_, hν⟩
  exact (map_estimate_of_mixture hν).symm

/-- The whole sequence converges weakly to the mixing distribution. -/
theorem tendsto_empiricalLaw (h : Exchangeable μ) :
    Tendsto (empiricalLaw μ) atTop
      (𝓝 (⟨μ.map estimate, Measure.isProbabilityMeasure_map measurable_estimate.aemeasurable⟩ :
        ProbabilityMeasure Bias)) := by
  apply tendsto_nhds_of_unique_mapClusterPt
  intro ν hν
  apply Subtype.ext
  change (ν : Measure Bias) = μ.map estimate
  rw [h.eq_bind_bern_of_clusterPt hν, map_estimate_bind_bern]

theorem ae_frequencyAgreeAll (h : Exchangeable μ)
    {ι : Type*} [Countable ι] {t : ι → ℕ → ℕ} (ht : ∀ i, Function.Injective (t i)) :
    ∀ᵐ x ∂μ, x ∈ frequencyAgreeAll t := by
  rw [h.eq_estimate_bind_bern]
  exact bind_bern_frequencyAgreeAll_ae _ ht

theorem ae_frequencyDomain (h : Exchangeable μ) : ∀ᵐ x ∂μ, x ∈ frequencyDomain := by
  filter_upwards [h.ae_frequencyAgreeAll (t := fun _ : Unit => (id : ℕ → ℕ))
    (fun _ => Function.injective_id)] with x hx
  obtain ⟨p, hp, _⟩ := hx
  exact mem_frequencyDomain_iff.mpr ⟨p, hp⟩

theorem ae_tendsto_frequency (h : Exchangeable μ) :
    ∀ᵐ x ∂μ, Tendsto (frequency x) atTop (𝓝 (estimate x).val) :=
  h.ae_frequencyDomain.mono fun _ hx => mem_frequencySet_estimate hx

theorem preimage_rho (h : Exchangeable μ) {t : ℕ → ℕ} (ht : Function.Injective t)
    {E : Event} (hE : MeasurableSet E) : μ (rho t ⁻¹' E) = μ E := by
  have hf := eq_bind_bern_iff.mp h.eq_estimate_bind_bern
  rw [hf _ (hE.preimage (measurable_rho t)), hf E hE]
  exact lintegral_congr_ae (Eventually.of_forall fun p => bern_preimage p ht hE)

/-- Location of every atomic Bernoulli component, without normalization. -/
theorem restrict_frequencySet (h : Exchangeable μ) (p : Bias) :
    μ.restrict (frequencySet p) = μ (frequencySet p) • bern p := by
  rw [h.eq_estimate_bind_bern, restrict_bind_bern_frequencySet, bind_bern_frequencySet]

theorem restrict_biasEvent (h : Exchangeable μ) {D : Set Bias} (hD : MeasurableSet D) :
    μ.restrict (biasEvent D) = ((μ.map estimate).restrict D).bind bern := by
  calc
    _ = ((μ.map estimate).bind bern).restrict (biasEvent D) :=
      congrArg (fun ν : Measure Board => ν.restrict (biasEvent D)) h.eq_estimate_bind_bern
    _ = _ := restrict_bind_bern _ hD

theorem eq_bern_of_estimate (h : Exchangeable μ) {p : Bias}
    (hp : ∀ᵐ x ∂μ, estimate x = p) : μ = bern p := by
  have hc : estimate =ᵐ[μ] fun _ => p := hp
  calc
    μ = (μ.map estimate).bind bern := h.eq_estimate_bind_bern
    _ = bern p := by
      rw [Measure.map_congr hc, Measure.map_const, measure_univ, one_smul,
        Measure.dirac_bind measurable_bern]

theorem eq_bern_of_absolutelyContinuous (h : Exchangeable μ) {p : Bias}
    (hp : μ ≪ bern p) : μ = bern p :=
  h.eq_bern_of_estimate (hp.ae_le (estimate_ae p))

end Exchangeable

theorem exchangeable_iff_eq_estimate_bind_bern {μ : Measure Board} [IsProbabilityMeasure μ] :
    Exchangeable μ ↔ μ = (μ.map estimate).bind bern := by
  refine ⟨Exchangeable.eq_estimate_bind_bern, ?_⟩
  intro h
  rw [h]
  exact exchangeable_bind_bern _

end Prognostics.Borel
