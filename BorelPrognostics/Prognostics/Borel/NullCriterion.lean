import Prognostics.Borel.NullExchange

/-!
# Why a compression excludes invariant probability

An injective map moving each board by a finite coordinate permutation has
full-measure range for any finite exchangeable measure. Partition into Borel
pieces by the first permutation sending a board to its image. Injectivity is
what makes the image pieces disjoint as well.
-/

open Set Function MeasureTheory
open scoped Classical
noncomputable section
namespace Prognostics.Borel

def OrbitCompressible (X : Event) : Prop :=
  ∃ f : Board → Board, Measurable f ∧ MapsTo f X X ∧ InjOn f X ∧
    (∀ x ∈ X, ∃ σ : OrbitPerm, f x = rho σ.val x) ∧
    X ⊆ saturation (X \ (f '' X))

namespace Exchangeable
variable {μ : Measure Board} (he : Exchangeable μ)
include he

theorem measure_range_orbitInjection (f : OrbitInjection) :
    μ (range f.toFun) = μ univ := by
  obtain ⟨σ, hs⟩ := exists_surjective_nat OrbitPerm
  have h (x : Board) : ∃ n, f.toFun x = rho (σ n).val x := by
    obtain ⟨τ, ht⟩ := f.acts x
    obtain ⟨n, rfl⟩ := hs τ
    exact ⟨n, ht⟩
  let d (x : Board) := Nat.find (h x)
  have hd : Measurable d :=
    measurable_find h fun _ => measurableSet_eq_fun f.measurable (measurable_rho _)
  let A (i : ℕ) : Event := {x | d x = i}
  let B (i : ℕ) : Event := rho (σ i).inv.val ⁻¹' A i
  have hA (i) : MeasurableSet (A i) := hd (measurableSet_singleton i)
  have hB (i) : MeasurableSet (B i) := measurable_rho _ (hA i)
  have hact (i) (x : Board) (hx : x ∈ A i) : f.toFun x = rho (σ i).val x := by
    rw [← (show d x = i from hx)]
    exact Nat.find_spec (h x)
  have hback (i) (y : Board) (hy : y ∈ B i) :
      f.toFun (rho (σ i).inv.val y) = y := by
    rw [hact i _ hy]
    exact funext fun j => congrArg y ((σ i).val.symm_apply_apply j)
  have disA : Pairwise (Function.onFun Disjoint A) :=
    fun i j hij => disjoint_left.mpr fun x hi hj =>
      hij ((show d x = i from hi).symm.trans hj)
  have disB : Pairwise (Function.onFun Disjoint B) := by
    intro i j hij
    refine disjoint_left.mpr fun y hi hj => ?_
    have hxy := f.injective ((hback i y hi).trans (hback j y hj).symm)
    exact disjoint_left.mp (disA hij) (show rho (σ i).inv.val y ∈ A i from hi)
      (hxy.symm ▸ (show rho (σ j).inv.val y ∈ A j from hj))
  have hdom : ⋃ i, A i = univ := eq_univ_of_forall fun x => mem_iUnion.mpr ⟨d x, rfl⟩
  have hrange : range f.toFun = ⋃ i, B i := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      refine mem_iUnion.mpr ⟨d x, ?_⟩
      change d (rho (σ (d x)).inv.val (f.toFun x)) = d x
      rw [hact (d x) x rfl]
      exact congrArg d (funext fun j => congrArg x ((σ (d x)).val.apply_symm_apply j))
    · intro hy
      obtain ⟨i, hi⟩ := mem_iUnion.mp hy
      exact ⟨_, hback i y hi⟩
  calc
    _ = ∑' i, μ (B i) := by rw [hrange, measure_iUnion disB hB]
    _ = ∑' i, μ (A i) := tsum_congr (fun i => he (σ i).inv _ (hA i))
    _ = μ univ := by rw [← measure_iUnion disA hA, hdom]

theorem orbit_defect_zero [IsFiniteMeasure μ] (f : OrbitInjection) :
    μ f.defect = 0 := by
  have hm : MeasurableSet (range f.toFun) := by
    simpa only [OrbitInjection.defect, compl_compl] using f.measurableSet_defect.compl
  rw [OrbitInjection.defect, measure_compl hm (measure_ne_top μ _),
    he.measure_range_orbitInjection f, tsub_self]

/-- A complete section of zero mass has a saturation of zero mass. -/
theorem compressible_zero [IsFiniteMeasure μ] {X : Event} (hX : MeasurableSet X)
    (hc : OrbitCompressible X) : μ X = 0 := by
  obtain ⟨f, hf, hmap, hi, ha, hmiss⟩ := hc
  obtain ⟨g, hg⟩ := OrbitInjection.extend hX hf hmap hi ha
  rw [← hg] at hmiss
  exact measure_mono_null hmiss (measure_iUnion_null fun σ : OrbitPerm =>
    (he σ _ g.measurableSet_defect).trans (he.orbit_defect_zero g))

end Exchangeable
end Prognostics.Borel
