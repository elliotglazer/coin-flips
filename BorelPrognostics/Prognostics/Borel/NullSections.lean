import Prognostics.Borel.LawMaps
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.MeasureTheory.Measure.Prod

/-!
# A single Borel exceptional set for all biases

The section measure depends measurably both on the bias and on the frozen
odd coordinates.  Substitution of a measurable bias estimator therefore gives
one measurable exceptional set.  The Fubini argument below works one bias at
a time, so there is no uncountable intersection of conull sets.
-/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace Prognostics.Borel

theorem measurable_section_mass (hbern : Measurable bern) {E : Event}
    (hE : MeasurableSet E) :
    Measurable (fun z : Bias × Board => bern z.1 (sect E z.2)) := by
  let κ : Kernel (Bias × Board) Board := ⟨bern ∘ Prod.fst, hbern.comp measurable_fst⟩
  have hm : Measurable (fun z : (Bias × Board) × Board => interleave z.2 z.1.2) :=
    measurable_interleave.comp (measurable_snd.prodMk measurable_fst.snd)
  exact Kernel.measurable_kernel_prodMk_left_of_finite (κ := κ) (hm hE)
    (fun z => by change IsFiniteMeasure (bern z.1); infer_instance)

/-- The inner integral is zero almost everywhere when a Borel interleaving
event has zero product measure. -/
theorem ae_sect_zero_of_prod {p : Bias} {E : Event} (hE : MeasurableSet E)
    (hprod : (bern p).prod (bern p)
      ((fun z : Board × Board => interleave z.1 z.2) ⁻¹' E) = 0) :
    ∀ᵐ y ∂bern p, bern p (sect E y) = 0 := by
  have hm := measurable_interleave hE
  rw [Measure.prod_apply_symm hm,
    lintegral_eq_zero_iff (measurable_measure_prodMk_right hm)] at hprod
  exact hprod

/-- Exceptional odd boards, measured at the bias read from that board. -/
def badSections (e : Board → Bias) (E : Event) : Event :=
  {y | bern (e y) (sect E y) ≠ 0}

theorem measurableSet_badSections (hbern : Measurable bern)
    {e : Board → Bias} (he : Measurable e) {E : Event} (hE : MeasurableSet E) :
    MeasurableSet (badSections e E) :=
  (measurableSet_eq_fun ((measurable_section_mass hbern hE).comp (he.prodMk measurable_id))
    measurable_const).compl

theorem badSections_null {e : Board → Bias} {p : Bias}
    (he : ∀ᵐ y ∂bern p, e y = p) {E : Event}
    (hsec : ∀ᵐ y ∂bern p, bern p (sect E y) = 0) :
    bern p (badSections e E) = 0 := by
  have h : ∀ᵐ y ∂bern p, bern (e y) (sect E y) = 0 := by
    filter_upwards [he, hsec] with y hy hz
    rw [hy]
    exact hz
  exact ae_iff.mp h

end Prognostics.Borel
