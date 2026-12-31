import Prognostics.Borel.SparsePrefix

/-! # Continuity of clopen test probabilities on the bias interval -/

open MeasureTheory Set
open scoped Topology
noncomputable section
namespace Prognostics.Borel

/-- A clopen test on binary boards is decided by some fixed finite prefix. -/
theorem clopen_supported_prefix {C : Event} (hC : IsClopen C) :
    ∃ k : ℕ, Supported (Finset.range k : Set ℕ) C := by
  let U (k : ℕ) : Event := {x | PiNat.cylinder x k ⊆ C}
  have ho (k : ℕ) : IsOpen (U k) := by
    apply Sparse.isOpen_of_prefix (n := k)
    intro x y hxy
    have h : PiNat.cylinder x k = PiNat.cylinder y k :=
      PiNat.mem_cylinder_iff_eq.mp (PiNat.mem_cylinder_iff.mpr (fun i hi => hxy hi))
    simp only [U, mem_setOf_eq, h]
  have hu : Monotone U := fun i j hij x hx => (PiNat.cylinder_anti x hij).trans hx
  have hc : C ⊆ ⋃ k, U k := by
    intro x hx
    obtain ⟨k, _, hk⟩ := Sparse.exists_firstHit hC.isOpen hx 0
    exact mem_iUnion.mpr ⟨k, hk.2.1⟩
  obtain ⟨k, hk⟩ := hC.isClosed.isCompact.elim_directed_cover U ho hc hu.directed_le
  refine ⟨k, ?_⟩
  intro x y hxy
  constructor
  · intro hx
    exact hk hx (PiNat.mem_cylinder_iff.mpr fun i hi => (hxy (Finset.mem_range.mpr hi)).symm)
  · intro hy
    exact hk hy (PiNat.mem_cylinder_iff.mpr fun i hi => hxy (Finset.mem_range.mpr hi))

private theorem continuous_coin_real (b : Bool) :
    Continuous (fun p : Bias => (coin p).real {b}) := by
  cases b
  · have h (p : Bias) : (coin p).real {false} = 1 - p.val := by
      simp [Measure.real, coin, ENNReal.toReal_ofReal (sub_nonneg.mpr p.property.2)]
    simp only [h]
    exact continuous_const.sub continuous_subtype_val
  · have h (p : Bias) : (coin p).real {true} = p.val := by
      simp [Measure.real, coin, ENNReal.toReal_ofReal p.property.1]
    simp only [h]
    exact continuous_subtype_val

/-- The finite-dimensional evaluation is a finite sum of products of
one-coordinate probabilities. This includes both endpoints. -/
theorem continuous_bern_real_of_finset {C : Event} {s : Finset ℕ}
    (hS : Supported (s : Set ℕ) C) :
    Continuous (fun p : Bias => (bern p).real C) := by
  classical
  let A : Set (s → Bool) := (fun x : Board => s.restrict x) '' C
  let F := A.toFinset
  have he : C = cylinder (α := fun _ : ℕ => Bool) s (↑F) := by
    ext x
    rw [mem_cylinder]
    change x ∈ C ↔ s.restrict x ∈ A.toFinset
    rw [Set.mem_toFinset]
    constructor
    · exact fun hx => ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, heq⟩
      exact (hS (x := y) (y := x) fun i hi => congrFun heq ⟨i, hi⟩).mp hy
  have formula (p : Bias) :
      (bern p).real C = ∑ b ∈ F, ∏ i : s, (coin p).real {b i} := by
    rw [he, Measure.real, bern, Measure.infinitePi_cylinder _
      F.finite_toSet.measurableSet, ← Measure.real, ← sum_measureReal_singleton]
    exact Finset.sum_congr rfl fun b _ => by
      rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
      rfl
  simp only [formula]
  exact continuous_finsetSum _ fun b _ =>
    continuous_finsetProd _ fun i _ => continuous_coin_real (b i)

theorem continuous_bern_real_of_clopen {C : Event} (hC : IsClopen C) :
    Continuous (fun p : Bias => (bern p).real C) := by
  obtain ⟨_, h⟩ := clopen_supported_prefix hC
  exact continuous_bern_real_of_finset h

end Prognostics.Borel
