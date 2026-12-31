import Prognostics.Borel.Nullity
import Prognostics.Borel.NullCriterion
import Prognostics.Borel.NullQuota
import Prognostics.Borel.CompressionAllocation

/-!
# Universal Bernoulli nullity for every section order

First we prove the compression criterion for the specific finite-permutation
action used here. Then we apply the quota construction to the saturation of
an arbitrary universally null Borel event. This argument needs no general
theorem about countable Borel equivalence relations or exchangeable mixtures.
-/

open Set MeasureTheory
noncomputable section
namespace Prognostics.Borel

theorem orbitCompressible_iff_bern_null {X : Event} (hX : MeasurableSet X)
    (hinv : ∀ σ : OrbitPerm, rho σ.val ⁻¹' X = X) :
    OrbitCompressible X ↔ ∀ p : Bias, bern p X = 0 := by
  constructor
  · intro hc p
    have he : Exchangeable (bern p) := fun σ _ hA => bern_preimage p σ.val.injective hA
    exact he.compressible_zero hX hc
  · intro h0
    obtain ⟨q⟩ := quota_of_bern_null hX hinv h0
    exact q.compress hX

/-- Nadkarni's criterion specialized to the finite-permutation action. -/
theorem orbitCompressible_iff_no_exchangeable {X : Event} (hX : MeasurableSet X)
    (hinv : ∀ σ : OrbitPerm, rho σ.val ⁻¹' X = X) :
    OrbitCompressible X ↔
      ¬ ∃ μ : Measure Board, IsProbabilityMeasure μ ∧ Exchangeable μ ∧ μ X = 1 := by
  constructor
  · rintro hc ⟨μ, hμ, he, hfull⟩
    exact zero_ne_one ((he.compressible_zero hX hc).symm.trans hfull)
  · intro hno
    exact (orbitCompressible_iff_bern_null hX hinv).mpr
      (bern_zero_of_no_exchangeable hX hinv hno)

theorem nadkarni : Nadkarni :=
  fun _ hX hinv => (orbitCompressible_iff_no_exchangeable hX hinv).mpr

/-- The null-event consequence of de Finetti for arbitrary finite measures,
deduced directly from the compression criterion. -/
theorem Exchangeable.zero_of_bern_null {μ : Measure Board} [IsFiniteMeasure μ]
    (he : Exchangeable μ) {E : Event} (hE : MeasurableSet E)
    (hz : ∀ p : Bias, bern p E = 0) : μ E = 0 := by
  have hm := measurableSet_saturation hE
  have hc := (orbitCompressible_iff_bern_null hm (invariant_saturation E)).mpr
    (fun p => bern_saturation_zero hE p (hz p))
  exact measure_mono_null (subset_saturation E) (he.compressible_zero hm hc)

namespace SectionOrder
variable {r : Ranking} (hr : SectionOrder r)
include hr

/-- The auxiliary nullity theorem under coordinate selection. -/
theorem universalNullity_of_selection (hs : Selection r) : UniversalNullity r := by
  intro E hE hzero
  have hm := measurableSet_saturation hE
  obtain ⟨q⟩ := quota_of_bern_null hm (invariant_saturation E)
    (fun p => bern_saturation_zero hE p (hzero p))
  exact hr.null_mono hE hm (subset_saturation E) (hr.quota_null hs hm q)

theorem copyNullity : CopyNullity r := by
  intro j hj hc E hE hzero
  exact (hr.copy hj hc).universalNullity_of_selection (hr.copy_selection hj hc) hE hzero

/-- Every universally Bernoulli-null Borel event is null in every section
order. Positivity, cancellation, permutations, and sections suffice. -/
theorem universalNullity : UniversalNullity r :=
  hr.universalNullity_of_aux hr.copyNullity

end SectionOrder
end Prognostics.Borel
