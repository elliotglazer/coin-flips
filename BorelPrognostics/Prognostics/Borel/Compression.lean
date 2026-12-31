import Prognostics.Borel.CompressionDefect
import Prognostics.Borel.CalcSigma
import Prognostics.Borel.LawProduct
import Prognostics.Borel.NullSupport

/-! ## From universal Bernoulli nullity to sparse nullity

The arguments here separate the countable-equivalence-relation input
and the exchangeability input. Neither theorem is postulated as an axiom.
-/
open MeasureTheory Set Function
noncomputable section
namespace Prognostics.Borel

theorem bern_saturation_zero {E : Event} (hE : MeasurableSet E) (p : Bias)
    (hz : bern p E = 0) : bern p (saturation E) = 0 :=
  measure_iUnion_null fun σ : OrbitPerm => (bern_preimage p σ.val.injective hE).trans hz

theorem no_exchangeable_on_saturation (hd : DeFinetti) {E : Event}
    (hE : MeasurableSet E) (hz : ∀ p : Bias, bern p E = 0) :
    ¬ ∃ μ : Measure Board, IsProbabilityMeasure μ ∧ Exchangeable μ ∧ μ (saturation E) = 1 := by
  rintro ⟨μ, hμ, he, hfull⟩
  have hzero := hd.zero (measurableSet_saturation hE)
    (fun p => bern_saturation_zero hE p (hz p)) hμ he
  exact zero_ne_one (hzero.symm.trans hfull)

namespace SectionOrder
variable {r : Ranking} (hr : SectionOrder r)
include hr

theorem null_saturation (hs : Selection r) {A : Event}
    (hA : MeasurableSet A) (hn : Null r A) : Null r (saturation A) := by
  apply hr.null_iUnion_countable hs (fun σ : OrbitPerm => rho σ.val ⁻¹' A)
    (fun σ => hA.preimage (measurable_rho σ.val))
  intro σ
  exact hr.trans (hA.preimage (measurable_rho σ.val)) hA MeasurableSet.empty
    (hr.perm σ.val hA).2 hn

/-- Universal nullity under full selection. -/
theorem selection_universal_nullity (hs : Selection r) (hN : Nadkarni) (hd : DeFinetti) :
    UniversalNullity r := by
  intro E hE hz
  have hX := measurableSet_saturation hE
  obtain ⟨f, hf, hmap, hi, ha, hmiss⟩ := hN (saturation E) hX
    (invariant_saturation E) (no_exchangeable_on_saturation hd hE hz)
  obtain ⟨g, hg⟩ := OrbitInjection.extend hX hf hmap hi ha
  rw [← hg] at hmiss
  exact hr.null_mono hE (measurableSet_saturation g.measurableSet_defect)
    ((subset_saturation E).trans hmiss)
    (hr.null_saturation hs g.measurableSet_defect (hr.compression_defect hs g))

/-- A section preorder need not have full selection invariance globally.
Every copy with infinitely many unused coordinates does have it. -/
theorem aux_null (hN : Nadkarni) (hd : DeFinetti) : CopyNullity r := by
  intro j hj hc E hE hzero
  have h := (hr.copy hj hc).selection_universal_nullity (hr.copy_selection hj hc) hN hd
    hE hzero
  exact h

theorem compression_sparse_nullity (hN : Nadkarni) (hd : DeFinetti) : SparseNullity r :=
  (hr.aux_null hN hd).sparse bern_preimage

end SectionOrder
end Prognostics.Borel
