import Prognostics.Borel.Basic

/-!
# Calculus of Borel comparisons

These rules use only reflexivity, transitivity, positivity and cancellation.
The binary addition rule allows the source of one comparison to overlap the
target of the other. In particular no disjointness of the two unions is needed.
-/

noncomputable section
open Set
namespace Prognostics.Borel

/-- Invariance under selection of any injection of the coordinates (S). -/
def Selection (r : Ranking) : Prop :=
  ∀ {t : ℕ → ℕ}, Function.Injective t → ∀ {E : Event}, MeasurableSet E →
    Tied r E (rho t ⁻¹' E)

namespace SectionOrder

variable {r : Ranking} (hr : SectionOrder r) {A B C D N : Event}

private theorem union_remove (A B : Event) : A ∪ (B \ A) = A ∪ B := by
  ext x
  simp only [mem_union, mem_diff]
  grind

include hr

theorem tied_refl (hA : MeasurableSet A) : Tied r A A :=
  ⟨hr.refl hA, hr.refl hA⟩

theorem equiv_trans (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)
    (eAB : Tied r A B) (eBC : Tied r B C) : Tied r A C :=
  ⟨hr.trans hA hB hC eAB.1 eBC.1, hr.trans hC hB hA eBC.2 eAB.2⟩

theorem mono (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B) : r A B := by
  have h := (hr.cancel hA MeasurableSet.empty (hB.diff hA) (disjoint_empty A)
    disjoint_sdiff_right).mp (hr.pos (hB.diff hA))
  rwa [union_empty, union_remove, union_eq_self_of_subset_left hAB] at h

theorem null_mono (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B)
    (nB : Null r B) : Null r A :=
  hr.trans hA hB MeasurableSet.empty (hr.mono hA hB hAB) nB

theorem null_cancel (hB : MeasurableSet B) (hA : MeasurableSet A)
    (d : Disjoint B A) (h : r (B ∪ A) B) : Null r A :=
  (hr.cancel hB hA MeasurableSet.empty d (disjoint_empty B)).mpr (by rwa [union_empty])

theorem null_sdiff (hA : MeasurableSet A) (hB : MeasurableSet B) (hBA : B ⊆ A)
    (h : r A B) : Null r (A \ B) := by
  apply hr.null_cancel hB (hA.diff hB) disjoint_sdiff_right
  rwa [union_remove, union_eq_self_of_subset_left hBA]

theorem null_absorb (hA : MeasurableSet A) (hN : MeasurableSet N) (nN : Null r N) :
    Tied r (A ∪ N) A := by
  have h := (hr.cancel hA (hN.diff hA) MeasurableSet.empty disjoint_sdiff_right
    (disjoint_empty A)).mp (hr.null_mono (hN.diff hA) hN (fun _ hx => hx.1) nN)
  rw [union_empty, union_remove] at h
  exact ⟨h, hr.mono hA (hA.union hN) subset_union_left⟩

theorem null_remove (hA : MeasurableSet A) (hN : MeasurableSet N) (nN : Null r N) :
    Tied r (A \ N) A := by
  have hsub : A ⊆ (A \ N) ∪ N := by
    intro x hx
    by_cases hn : x ∈ N
    · exact Or.inr hn
    · exact Or.inl ⟨hx, hn⟩
  exact ⟨hr.mono (hA.diff hN) hA (fun _ hx => hx.1),
    hr.trans hA ((hA.diff hN).union hN) (hA.diff hN)
      (hr.mono hA ((hA.diff hN).union hN) hsub) (hr.null_absorb (hA.diff hN) hN nN).1⟩

theorem null_union (hA : MeasurableSet A) (hB : MeasurableSet B)
    (nA : Null r A) (nB : Null r B) : Null r (A ∪ B) :=
  hr.trans (hA.union hB) hA MeasurableSet.empty (hr.null_absorb hA hB nB).1 nA

/-- Add comparisons, allowing overlaps between a left side and a right side. -/
theorem union_le_union (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) (hD : MeasurableSet D)
    (dAC : Disjoint A C) (dBD : Disjoint B D) (ab : r A B) (cd : r C D) :
    r (A ∪ C) (B ∪ D) := by
  have h₁ := (hr.cancel (hC.diff hB) hA hB
    (disjoint_left.mpr fun _ hx => disjoint_left.mp dAC.symm hx.1) disjoint_sdiff_left).mp ab
  have h₂ := (hr.cancel (hB.diff hC) hC hD disjoint_sdiff_left
    (disjoint_left.mpr fun _ hx => disjoint_left.mp dBD hx.1)).mp cd
  have eq : (B \ C) ∪ C = (C \ B) ∪ B := by
    ext x
    simp only [mem_union, mem_diff]
    grind
  rw [eq] at h₂
  have h₃ := hr.trans ((hC.diff hB).union hA) ((hC.diff hB).union hB)
    ((hB.diff hC).union hD) h₁ h₂
  have l : Disjoint (B ∩ C) ((C \ B) ∪ A) := by
    apply disjoint_left.mpr
    rintro x ⟨hb, hc⟩ (hx | hx)
    · exact hx.2 hb
    · exact disjoint_left.mp dAC hx hc
  have u : Disjoint (B ∩ C) ((B \ C) ∪ D) := by
    apply disjoint_left.mpr
    rintro x ⟨hb, hc⟩ (hx | hx)
    · exact hx.2 hc
    · exact disjoint_left.mp dBD hb hx
  have h₄ := (hr.cancel (hB.inter hC) ((hC.diff hB).union hA)
    ((hB.diff hC).union hD) l u).mp h₃
  have ll : (B ∩ C) ∪ ((C \ B) ∪ A) = A ∪ C := by
    ext x
    simp only [mem_union, mem_diff, mem_inter_iff]
    grind
  have uu : (B ∩ C) ∪ ((B \ C) ∪ D) = B ∪ D := by
    ext x
    simp only [mem_union, mem_diff, mem_inter_iff]
    grind
  rwa [ll, uu] at h₄

theorem union_tied_union (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) (hD : MeasurableSet D)
    (dAC : Disjoint A C) (dBD : Disjoint B D) (ab : Tied r A B) (cd : Tied r C D) :
    Tied r (A ∪ C) (B ∪ D) :=
  ⟨hr.union_le_union hA hB hC hD dAC dBD ab.1 cd.1,
   hr.union_le_union hB hA hD hC dBD dAC ab.2 cd.2⟩

variable {ι : Type*}

omit hr in
private theorem union_insert [DecidableEq ι] (s : Finset ι) (a : ι) (A : ι → Event) :
    (⋃ i ∈ insert a s, A i) = A a ∪ ⋃ i ∈ s, A i := by
  change (⋃ i ∈ ((insert a s : Finset ι) : Set ι), A i) = _
  rw [Finset.coe_insert, Set.biUnion_insert]
  rfl

theorem null_biUnion (s : Finset ι) (A : ι → Event)
    (hA : ∀ i ∈ s, MeasurableSet (A i)) (nA : ∀ i ∈ s, Null r (A i)) :
    Null r (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [Null] using hr.refl (MeasurableSet.empty (α := Board))
  | @insert i s _ ih =>
    rw [union_insert]
    have hs := fun j (hj : j ∈ s) => hA j (Finset.mem_insert_of_mem hj)
    exact hr.null_union (hA _ (Finset.mem_insert_self ..)) (s.measurableSet_biUnion hs)
      (nA _ (Finset.mem_insert_self ..)) (ih hs (fun j hj => nA j (Finset.mem_insert_of_mem hj)))

omit hr in
private theorem disjoint_insert [DecidableEq ι] {s : Finset ι} {i : ι} {A : ι → Event}
    (hi : i ∉ s) (d : ((insert i s : Finset ι) : Set ι).PairwiseDisjoint A) :
    (s : Set ι).PairwiseDisjoint A ∧ Disjoint (A i) (⋃ j ∈ s, A j) := by
  rw [Finset.coe_insert, pairwiseDisjoint_insert] at d
  exact ⟨d.1, disjoint_iUnion_right.mpr fun j => disjoint_iUnion_right.mpr fun hj =>
    d.2 j hj (fun he => hi (he ▸ hj))⟩

theorem biUnion_le_biUnion (s : Finset ι) (A B : ι → Event)
    (hA : ∀ i ∈ s, MeasurableSet (A i)) (hB : ∀ i ∈ s, MeasurableSet (B i))
    (dA : (s : Set ι).PairwiseDisjoint A) (dB : (s : Set ι).PairwiseDisjoint B)
    (hle : ∀ i ∈ s, r (A i) (B i)) : r (⋃ i ∈ s, A i) (⋃ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr.refl (MeasurableSet.empty (α := Board))
  | @insert i s hi ih =>
    rw [union_insert, union_insert]
    have ha := fun j (hj : j ∈ s) => hA j (Finset.mem_insert_of_mem hj)
    have hb := fun j (hj : j ∈ s) => hB j (Finset.mem_insert_of_mem hj)
    obtain ⟨da, d⟩ := disjoint_insert hi dA
    obtain ⟨db, e⟩ := disjoint_insert hi dB
    exact hr.union_le_union (hA _ (Finset.mem_insert_self ..)) (hB _ (Finset.mem_insert_self ..))
      (s.measurableSet_biUnion ha) (s.measurableSet_biUnion hb) d e
      (hle _ (Finset.mem_insert_self ..)) (ih ha hb da db (fun j hj =>
        hle j (Finset.mem_insert_of_mem hj)))

theorem biUnion_tied_biUnion (s : Finset ι) (A B : ι → Event)
    (hA : ∀ i ∈ s, MeasurableSet (A i)) (hB : ∀ i ∈ s, MeasurableSet (B i))
    (dA : (s : Set ι).PairwiseDisjoint A) (dB : (s : Set ι).PairwiseDisjoint B)
    (heq : ∀ i ∈ s, Tied r (A i) (B i)) : Tied r (⋃ i ∈ s, A i) (⋃ i ∈ s, B i) :=
  ⟨hr.biUnion_le_biUnion s A B hA hB dA dB fun i hi => (heq i hi).1,
   hr.biUnion_le_biUnion s B A hB hA dB dA fun i hi => (heq i hi).2⟩

/-- Borel equidecomposition by finitely many coordinate permutations. -/
theorem equidecompose (s : Finset ι) (A : ι → Event) (σ : ι → Equiv.Perm ℕ)
    (hA : ∀ i ∈ s, MeasurableSet (A i)) (dA : (s : Set ι).PairwiseDisjoint A)
    (dB : (s : Set ι).PairwiseDisjoint (fun i => rho (σ i) ⁻¹' A i)) :
    Tied r (⋃ i ∈ s, A i) (⋃ i ∈ s, rho (σ i) ⁻¹' A i) :=
  hr.biUnion_tied_biUnion s A _ hA (fun i hi => (hA i hi).preimage (measurable_rho (σ i)))
    dA dB fun i hi => hr.perm (σ i) (hA i hi)

end SectionOrder
end Prognostics.Borel
