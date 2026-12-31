import Prognostics.Borel.OrbitSamplingHeads

/-! # Finite orbit sampling for arbitrary cylinders

Removing one coordinate of the support reduces a test to its two Boolean
sections, keeping the coordinates tested for heads separate. This gives the
sampling limit for every fixed finitely supported event.
-/

open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Prognostics.Borel

private def fixBit (C : Event) (i : ℕ) (b : Bool) : Event :=
  (fun x : Board => Function.update x i b) ⁻¹' C

private theorem fixBit_meas {C : Event} (hC : MeasurableSet C) (i : ℕ) (b : Bool) :
    MeasurableSet (fixBit C i b) :=
  hC.preimage measurable_update_left

private theorem fixBit_supported {C : Event} {s : Finset ℕ} {i : ℕ}
    (h : Supported (↑(insert i s) : Set ℕ) C) (b : Bool) :
    Supported (s : Set ℕ) (fixBit C i b) := by
  intro x y he
  apply h
  intro j hj
  by_cases hij : j = i
  · subst j
    simp
  · have hj' : j ∈ s := (Finset.mem_insert.mp hj).resolve_left hij
    simp only [Function.update_of_ne hij, he hj']

private theorem fixBit_partition (C : Event) (s : Finset ℕ) (i : ℕ) :
    C ∩ headsOn s =
      (fixBit C i true ∩ headsOn (insert i s)) ∪
        ((fixBit C i false ∩ headsOn s) \ (fixBit C i false ∩ headsOn (insert i s))) := by
  ext x
  have he : x ∈ fixBit C i (x i) ↔ x ∈ C := by
    simp only [fixBit, Set.mem_preimage, Function.update_eq_self]
  cases hi : x i <;> rw [hi] at he <;>
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_diff, mem_headsOn_insert, he, hi,
      Bool.false_eq_true, false_and, true_and, and_false, false_or, not_false_eq_true, and_true,
      and_not_self, or_false]

private theorem real_fixBit (μ : Measure Board) [IsFiniteMeasure μ]
    {C : Event} (hC : MeasurableSet C) (s : Finset ℕ) (i : ℕ) :
    μ.real (C ∩ headsOn s) =
      μ.real (fixBit C i true ∩ headsOn (insert i s)) +
        (μ.real (fixBit C i false ∩ headsOn s) -
          μ.real (fixBit C i false ∩ headsOn (insert i s))) := by
  have hsub : fixBit C i false ∩ headsOn (insert i s) ⊆ fixBit C i false ∩ headsOn s :=
    fun _ hx => ⟨hx.1, (mem_headsOn_insert.mp hx.2).2⟩
  have hd : Disjoint (fixBit C i true ∩ headsOn (insert i s))
      ((fixBit C i false ∩ headsOn s) \ (fixBit C i false ∩ headsOn (insert i s))) :=
    Set.disjoint_left.mpr fun _ hx hy => hy.2 ⟨hy.1.1, hx.2⟩
  have hf := fixBit_meas hC i false
  have hfi := hf.inter (measurableSet_headsOn (insert i s))
  rw [fixBit_partition C s i, measureReal_union hd ((hf.inter (measurableSet_headsOn s)).diff hfi),
    measureReal_diff hsub hfi]

private theorem tendsto_orbit_inter_headsOn (x : Board) (C : Event)
    (s t : Finset ℕ) (hC : MeasurableSet C) (hS : Supported (t : Set ℕ) C) :
    Tendsto (fun n => (orbitMeasure n x).real (C ∩ headsOn s) -
      (bern (Exchangeable.empiricalBias n x)).real (C ∩ headsOn s)) atTop (𝓝 0) := by
  induction t using Finset.induction_on generalizing C s with
  | empty =>
    rcases C.eq_empty_or_nonempty with he | ⟨y, hy⟩
    · simp [he]
    · have he : C = Set.univ := Set.eq_univ_of_forall fun z =>
        (hS (x := y) (y := z) (by simp)).mp hy
      rw [he, Set.univ_inter]
      exact tendsto_orbit_headsOn_sub_bern x s
  | @insert i t _ ih =>
    have ht := ih (fixBit C i true) (insert i s) (fixBit_meas hC _ _) (fixBit_supported hS _)
    have hf := ih (fixBit C i false) s (fixBit_meas hC _ _) (fixBit_supported hS _)
    have hfi := ih (fixBit C i false) (insert i s) (fixBit_meas hC _ _) (fixBit_supported hS _)
    have hm := ht.add (hf.sub hfi)
    rw [sub_zero, add_zero] at hm
    refine hm.congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [real_fixBit _ hC s i, real_fixBit (bern _) hC s i]
    ring

/-- Sampling approximation for any fixed event on finitely many coordinates. -/
theorem tendsto_orbit_finite_sub_bern (x : Board) (C : Event) {s : Finset ℕ}
    (hC : MeasurableSet C) (hS : Supported (s : Set ℕ) C) :
    Tendsto (fun n => (orbitMeasure n x).real C -
      (bern (Exchangeable.empiricalBias n x)).real C) atTop (𝓝 0) := by
  simpa only [headsOn_empty, Set.inter_univ] using tendsto_orbit_inter_headsOn x C ∅ s hC hS

/-- Sampling approximation for a cylinder on the first k coordinates. -/
theorem tendsto_orbitLevel_sub_bern (x : Board) (C : Event) {k : ℕ}
    (hC : MeasurableSet C) (hS : Supported (Finset.range k : Set ℕ) C) :
    Tendsto (fun n => (orbitMeasure n x).real C -
      (bern (Exchangeable.empiricalBias n x)).real C) atTop (𝓝 0) :=
  tendsto_orbit_finite_sub_bern x C hC hS

end Prognostics.Borel
