import Prognostics.Borel.FrequencyExchangeable
import Prognostics.Borel.FrequencyCluster
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Measure.Typeclasses.ZeroOne

/-!
# Invariant events and empirical bias

Conditioning on a positive invariant event leaves exchangeability intact.
Under a single Bernoulli law the empirical bias still has its original
constant value after conditioning, so uniqueness gives the zero-one law.
Consequently each invariant Borel event agrees, simultaneously modulo
every Bernoulli law, with one Borel event of the empirical limit.
-/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Prognostics.Borel

theorem Exchangeable.cond {μ : Measure Board} (hμ : Exchangeable μ)
    {E : Event} (hE : MeasurableSet E)
    (hi : ∀ σ : OrbitPerm, rho σ.val ⁻¹' E = E) :
    Exchangeable (ProbabilityTheory.cond μ E) := by
  intro σ A hA
  have hpre : E ∩ rho σ.val ⁻¹' A = rho σ.val ⁻¹' (E ∩ A) := by
    rw [preimage_inter, hi]
  rw [cond_apply hE, cond_apply hE, hpre, hμ σ _ (hE.inter hA)]

/-- The binary Hewitt–Savage zero-one law, including the degenerate biases. -/
theorem bern_invariant_zero_one (p : Bias) {E : Event} (hE : MeasurableSet E)
    (hi : ∀ σ : OrbitPerm, rho σ.val ⁻¹' E = E) : bern p E = 0 ∨ bern p E = 1 := by
  by_cases h : bern p E = 0
  · exact Or.inl h
  right
  have he : Exchangeable (bern p) := fun σ _ hA => bern_preimage p σ.val.injective hA
  letI : IsProbabilityMeasure (ProbabilityTheory.cond (bern p) E) := cond_isProbabilityMeasure h
  have hc : ProbabilityTheory.cond (bern p) E = bern p :=
    (he.cond hE hi).eq_bern_of_absolutelyContinuous cond_absolutelyContinuous
  exact (congrArg (fun μ : Measure Board => μ E) hc.symm).trans
    (cond_apply_self h (measure_ne_top _ _))

/-- Biases at which an invariant event has full mass. -/
def fullBiases (E : Event) : Set Bias := {p | bern p E = 1}

theorem measurableSet_fullBiases {E : Event} (hE : MeasurableSet E) :
    MeasurableSet (fullBiases E) :=
  measurableSet_eq_fun (measurable_bern_apply hE) measurable_const

theorem bern_invariant_ae_biasEvent (p : Bias) {E : Event} (hE : MeasurableSet E)
    (hi : ∀ σ : OrbitPerm, rho σ.val ⁻¹' E = E) :
    E =ᵐ[bern p] biasEvent (fullBiases E) := by
  rcases bern_invariant_zero_one p hE hi with h | h
  · have hs : ∀ᵐ x ∂bern p, x ∉ E := ae_iff.mpr (by simpa using h)
    have hp : p ∉ fullBiases E := fun hp => zero_ne_one (h.symm.trans hp)
    filter_upwards [hs, biasEvent_ae_iff p (fullBiases E)] with x hx hxp
    exact propext ⟨fun h' => (hx h').elim, fun h' => (hp (hxp.mp h')).elim⟩
  · have hs : ∀ᵐ x ∂bern p, x ∈ E := (mem_ae_iff_prob_eq_one hE).mpr h
    filter_upwards [hs, biasEvent_ae_iff p (fullBiases E)] with x hx hxp
    exact propext ⟨fun _ => hxp.mpr h, fun _ => hx⟩

theorem biasEvent_invariant (σ : OrbitPerm) (D : Set Bias) :
    rho σ.val ⁻¹' biasEvent D = biasEvent D := by
  ext x
  have h (p : Bias) : rho σ.val x ∈ frequencySet p ↔ x ∈ frequencySet p := by
    rw [← mem_preimage, frequencySet_invariant]
  simp only [mem_preimage, biasEvent, mem_setOf_eq, h]

namespace Exchangeable

variable {μ : Measure Board} [IsProbabilityMeasure μ]

theorem invariant_ae_biasEvent (hμ : Exchangeable μ) {E : Event} (hE : MeasurableSet E)
    (hi : ∀ σ : OrbitPerm, rho σ.val ⁻¹' E = E) :
    E =ᵐ[μ] biasEvent (fullBiases E) := by
  have hD := measurableSet_biasEvent (measurableSet_fullBiases hE)
  rw [ae_eq_set]
  constructor
  · exact deFinetti.zero (hE.diff hD)
      (fun p => (ae_eq_set.mp (bern_invariant_ae_biasEvent p hE hi)).1) inferInstance hμ
  · exact deFinetti.zero (hD.diff hE)
      (fun p => (ae_eq_set.mp (bern_invariant_ae_biasEvent p hE hi)).2) inferInstance hμ

/-- Under an exchangeable law the joint mass on an invariant event is obtained
by restricting the mixing measure to the biases on which it holds. -/
theorem restrict_invariant (hμ : Exchangeable μ) {E : Event} (hE : MeasurableSet E)
    (hi : ∀ σ : OrbitPerm, rho σ.val ⁻¹' E = E) :
    μ.restrict E = ((μ.map estimate).restrict (fullBiases E)).bind bern := by
  rw [Measure.restrict_congr_set (hμ.invariant_ae_biasEvent hE hi)]
  exact hμ.restrict_biasEvent (measurableSet_fullBiases hE)

theorem biasEvent_mass (hμ : Exchangeable μ) {D : Set Bias} (hD : MeasurableSet D) :
    μ (biasEvent D) = μ.map estimate D := by
  calc
    μ (biasEvent D) = (μ.map estimate).bind bern (biasEvent D) :=
      congrArg (fun ν : Measure Board => ν (biasEvent D)) hμ.eq_estimate_bind_bern
    _ = _ := bind_bern_biasEvent _ hD

theorem existsUnique_bern_of_bias_zero_one (hμ : Exchangeable μ)
    (h : ∀ D : Set Bias, MeasurableSet D → μ (biasEvent D) = 0 ∨ μ (biasEvent D) = 1) :
    ∃! p : Bias, μ = bern p := by
  letI : IsProbabilityMeasure (μ.map estimate) :=
    Measure.isProbabilityMeasure_map measurable_estimate.aemeasurable
  letI : IsZeroOneMeasure (μ.map estimate) := by
    constructor
    intro D hD
    rw [← hμ.biasEvent_mass hD]
    exact h D hD
  obtain ⟨p, hp⟩ := IsZeroOneMeasure.exists_eq_dirac (μ := μ.map estimate)
  have he : μ = bern p := by
    calc
      μ = (μ.map estimate).bind bern := hμ.eq_estimate_bind_bern
      _ = bern p := by rw [hp, Measure.dirac_bind measurable_bern]
  refine ⟨p, he, ?_⟩
  intro q hq
  have hdir := congrArg (Measure.map estimate) (hq.symm.trans he)
  rwa [map_estimate_bern, map_estimate_bern, dirac_eq_dirac_iff] at hdir

/-- Among exchangeable probability laws, the ergodic ones are exactly the
Bernoulli products. It suffices to test invariance under finite permutations. -/
theorem invariant_zero_one_iff (hμ : Exchangeable μ) :
    (∀ E : Event, MeasurableSet E → (∀ σ : OrbitPerm, rho σ.val ⁻¹' E = E) →
      μ E = 0 ∨ μ E = 1) ↔ ∃! p : Bias, μ = bern p := by
  constructor
  · intro h
    exact hμ.existsUnique_bern_of_bias_zero_one fun D hD =>
      h _ (measurableSet_biasEvent hD) (fun σ => biasEvent_invariant σ D)
  · rintro ⟨p, hp, _⟩ E hE hi
    rw [hp]
    exact bern_invariant_zero_one p hE hi

end Exchangeable
end Prognostics.Borel
