import Prognostics.Borel.Basic

/-! # Measurability of the Bernoulli family and its endpoint laws

The proof uses two generating systems. Finite-dimensional boxes give measurable
finite products, and finite-dimensional cylinders then give all Borel events.
-/

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Prognostics.Borel

private theorem coin_measurable : Measurable coin := by
  unfold coin
  exact (measurable_subtype_coe.ennreal_ofReal.smul_measure _).add
    ((measurable_const.sub measurable_subtype_coe).ennreal_ofReal.smul_measure _)

private theorem coin_product_measurable (ι : Type) [Fintype ι] :
    Measurable (fun p : Bias => Measure.pi (fun _ : ι => coin p)) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_pi.symm isPiSystem_pi ?_
  rintro _ ⟨s, hs, rfl⟩
  simp only [Measure.pi_pi]
  exact Finset.measurable_fun_prod _ fun i _ =>
    (Measure.measurable_coe (show MeasurableSet (s i) from hs i (Set.mem_univ i))).comp
      coin_measurable

/-- The Bernoulli product varies measurably with the bias. -/
@[fun_prop] theorem measurable_bern : Measurable bern := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_
  intro E hE
  obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders E).mp hE
  simp only [bern, fun p : Bias => Measure.infinitePi_cylinder
    (fun _ : ℕ => coin p) (s := s) (S := S) hS]
  exact (Measure.measurable_coe hS).comp (coin_product_measurable s)

theorem measurable_bern_apply {E : Event} (hE : MeasurableSet E) :
    Measurable (fun p => bern p E) :=
  (Measure.measurable_coe hE).comp measurable_bern

theorem bern_head (p : Bias) : bern p {x | x 0 = true} = ENNReal.ofReal p.val := by
  change bern p ((fun x : Board => x 0) ⁻¹' {true}) = _
  rw [← Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _),
    bern, Measure.infinitePi_map_eval]
  simp [coin]

@[simp] theorem bern_zero : bern 0 = Measure.dirac (fun _ => false) := by
  have h : coin 0 = Measure.dirac false := by simp [coin]
  unfold bern
  simp only [h]
  exact Measure.infinitePi_dirac (fun _ : ℕ => false)

@[simp] theorem bern_one : bern 1 = Measure.dirac (fun _ => true) := by
  have h : coin 1 = Measure.dirac true := by simp [coin]
  unfold bern
  simp only [h]
  exact Measure.infinitePi_dirac (fun _ : ℕ => true)

theorem bern_endpoint {p : Bias} (hp : p.val = 0 ∨ p.val = 1) (E : Event) :
    bern p E = 0 ∨ bern p E = 1 := by
  classical
  rcases hp with hp | hp
  · rw [show p = 0 from Subtype.ext hp, bern_zero, Measure.dirac_apply]
    by_cases hx : (fun _ : ℕ => false) ∈ E <;> simp [hx]
  · rw [show p = 1 from Subtype.ext hp, bern_one, Measure.dirac_apply]
    by_cases hx : (fun _ : ℕ => true) ∈ E <;> simp [hx]

end Prognostics.Borel
