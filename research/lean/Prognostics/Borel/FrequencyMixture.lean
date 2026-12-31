import Prognostics.Borel.FrequencyAgreement
import Prognostics.Borel.LawKernel

/-!
# Identifiability and localization of Bernoulli mixtures

The empirical limit recovers the mixing law.  Restricting a mixture to a
Borel bias event is exactly restriction of the mixing measure before mixing.
No finiteness assumption on the mixing measure is needed.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Prognostics.Borel

theorem map_estimate_bern (p : Bias) : (bern p).map estimate = Measure.dirac p := by
  have h : estimate =ᵐ[bern p] fun _ => p := estimate_ae p
  rw [Measure.map_congr h, Measure.map_const, measure_univ, one_smul]

/-- Recover the mixing measure, even when it is not finite. -/
theorem map_estimate_bind_bern (ν : Measure Bias) :
    (ν.bind bern).map estimate = ν := by
  have h : Measure.map estimate ∘ bern = Measure.dirac := funext map_estimate_bern
  rw [Measure.bind, ← Measure.join_map_map measurable_estimate,
    Measure.map_map (Measure.measurable_map _ measurable_estimate) measurable_bern,
    h, Measure.join_map_dirac]

theorem bind_bern_injective : Function.Injective (fun ν : Measure Bias => ν.bind bern) :=
  Function.LeftInverse.injective (g := fun μ : Measure Board => μ.map estimate)
    map_estimate_bind_bern

theorem eq_bind_bern_iff {μ : Measure Board} {ν : Measure Bias} :
    μ = ν.bind bern ↔ ∀ E : Event, MeasurableSet E → μ E = ∫⁻ p, bern p E ∂ν := by
  constructor
  · rintro rfl E hE
    exact Measure.bind_apply hE measurable_bern.aemeasurable
  · intro h
    ext E hE
    exact (h E hE).trans (Measure.bind_apply hE measurable_bern.aemeasurable).symm

theorem map_estimate_of_mixture {μ : Measure Board} {ν : Measure Bias}
    (h : ∀ E : Event, MeasurableSet E → μ E = ∫⁻ p, bern p E ∂ν) :
    μ.map estimate = ν := by
  rw [eq_bind_bern_iff.mpr h, map_estimate_bind_bern]

theorem mixing_unique {μ : Measure Board} {ν ξ : Measure Bias}
    (hν : ∀ E : Event, MeasurableSet E → μ E = ∫⁻ p, bern p E ∂ν)
    (hξ : ∀ E : Event, MeasurableSet E → μ E = ∫⁻ p, bern p E ∂ξ) : ν = ξ :=
  (map_estimate_of_mixture hν).symm.trans (map_estimate_of_mixture hξ)

theorem bern_inter_biasEvent (p : Bias) (E : Event) (D : Set Bias) :
    bern p (E ∩ biasEvent D) = D.indicator (fun a => bern a E) p := by
  classical
  by_cases hp : p ∈ D
  · rw [indicator_of_mem hp]
    apply measure_congr
    filter_upwards [biasEvent_ae_iff p D] with x hx
    exact propext ⟨fun h => h.1, fun h => ⟨h, hx.mpr hp⟩⟩
  · rw [indicator_of_notMem hp]
    exact measure_mono_null inter_subset_right (bern_biasEvent_of_notMem hp)

/-- Localization at a Borel family of limiting frequencies. -/
theorem restrict_bind_bern (ν : Measure Bias) {D : Set Bias} (hD : MeasurableSet D) :
    (ν.bind bern).restrict (biasEvent D) = (ν.restrict D).bind bern := by
  ext E hE
  rw [Measure.restrict_apply hE,
    Measure.bind_apply (hE.inter (measurableSet_biasEvent hD)) measurable_bern.aemeasurable,
    Measure.bind_apply hE measurable_bern.aemeasurable, ← lintegral_indicator hD]
  exact lintegral_congr_ae (Filter.Eventually.of_forall fun p => bern_inter_biasEvent p E D)

/-- Restricting to a single empirical frequency extracts just its atomic component. -/
theorem restrict_bind_bern_frequencySet (ν : Measure Bias) (p : Bias) :
    (ν.bind bern).restrict (frequencySet p) = ν {p} • bern p := by
  rw [← biasEvent_singleton, restrict_bind_bern ν (measurableSet_singleton p),
    Measure.restrict_singleton, Measure.bind_smul, Measure.dirac_bind measurable_bern]

theorem bind_bern_univ (ν : Measure Bias) : ν.bind bern univ = ν univ := by
  rw [Measure.bind_apply MeasurableSet.univ measurable_bern.aemeasurable]
  simp

theorem bind_bern_biasEvent (ν : Measure Bias) {D : Set Bias} (hD : MeasurableSet D) :
    ν.bind bern (biasEvent D) = ν D := by
  calc
    _ = (ν.bind bern).restrict (biasEvent D) univ := by simp
    _ = (ν.restrict D).bind bern univ := by rw [restrict_bind_bern ν hD]
    _ = ν D := by rw [bind_bern_univ]; simp

theorem bind_bern_frequencySet (ν : Measure Bias) (p : Bias) :
    ν.bind bern (frequencySet p) = ν {p} := by
  rw [← biasEvent_singleton, bind_bern_biasEvent ν (measurableSet_singleton p)]

theorem bind_bern_zero_iff (ν : Measure Bias) {E : Event} (hE : MeasurableSet E) :
    ν.bind bern E = 0 ↔ ∀ᵐ p ∂ν, bern p E = 0 := by
  rw [Measure.bind_apply hE measurable_bern.aemeasurable,
    lintegral_eq_zero_iff (measurable_bern_apply hE)]
  rfl

/-- Every mixture inherits the simultaneous selection strong law. -/
theorem bind_bern_frequencyAgreeAll_ae (ν : Measure Bias)
    {ι : Type*} [Countable ι] {t : ι → ℕ → ℕ} (ht : ∀ i, Function.Injective (t i)) :
    ∀ᵐ x ∂ν.bind bern, x ∈ frequencyAgreeAll t :=
  ae_iff.mpr ((bind_bern_zero_iff ν (measurableSet_frequencyAgreeAll t).compl).mpr
    (Filter.Eventually.of_forall fun p => ae_iff.mp (frequencyAgreeAll_ae p ht)))

theorem bind_bern_le_iff {ν ξ : Measure Bias} :
    ν.bind bern ≤ ξ.bind bern ↔ ν ≤ ξ := by
  constructor
  · intro h
    simpa only [map_estimate_bind_bern] using Measure.map_mono h measurable_estimate
  · intro h
    apply Measure.le_iff.mpr
    intro E hE
    rw [Measure.bind_apply hE measurable_bern.aemeasurable,
      Measure.bind_apply hE measurable_bern.aemeasurable]
    exact lintegral_mono' h le_rfl

theorem bind_bern_absolutelyContinuous_iff {ν ξ : Measure Bias} :
    ν.bind bern ≪ ξ.bind bern ↔ ν ≪ ξ := by
  constructor
  · intro h
    simpa only [map_estimate_bind_bern] using h.map measurable_estimate
  · intro h
    apply Measure.AbsolutelyContinuous.mk
    intro E hE
    rw [bind_bern_zero_iff ξ hE, bind_bern_zero_iff ν hE]
    exact fun hξ => h.ae_le hξ

theorem bind_bern_mutuallySingular_iff {ν ξ : Measure Bias} :
    ν.bind bern ⟂ₘ ξ.bind bern ↔ ν ⟂ₘ ξ := by
  constructor
  · rintro ⟨E, hE, hν, hξ⟩
    refine ⟨{p | bern p E ≠ 0},
      (measurableSet_eq_fun (measurable_bern_apply hE) measurable_const).compl,
      ae_iff.mp ((bind_bern_zero_iff ν hE).mp hν), ?_⟩
    apply ae_iff.mp
    filter_upwards [(bind_bern_zero_iff ξ hE.compl).mp hξ] with p hp
    intro hp'
    have hu := measure_add_measure_compl hE (μ := bern p)
    rw [hp, hp', add_zero, measure_univ] at hu
    exact zero_ne_one hu
  · rintro ⟨D, hD, hν, hξ⟩
    refine ⟨estimate ⁻¹' D, hD.preimage measurable_estimate, ?_, ?_⟩
    · rw [← Measure.map_apply measurable_estimate hD, map_estimate_bind_bern, hν]
    · change ξ.bind bern (estimate ⁻¹' Dᶜ) = 0
      rw [← Measure.map_apply measurable_estimate hD.compl, map_estimate_bind_bern, hξ]

theorem bern_mutuallySingular {p q : Bias} (hpq : p ≠ q) : bern p ⟂ₘ bern q :=
  ⟨frequencySet q, measurableSet_frequencySet q, bern_frequencySet_ne hpq,
    ae_iff.mp (frequencySet_ae q)⟩

end Prognostics.Borel
