import Prognostics.Borel.MatchingAlgebra

/-!
# A finite greedy Borel matching

Process the finitely many labels in order. All still available edges of the
current label are disjoint, because the label acts by a bijection. At the end
each edge meets a chosen vertex. This gives a simultaneous quantitative bound
for every invariant law, without any choice made using the law.
-/

open MeasureTheory Set
open scoped Classical
noncomputable section
namespace Prognostics.Borel.Matching.Partial

variable {W : Finset Move} {A B : Event}

def single (π : Move) (X : Event) (hm : MeasurableSet X) (hl : X ⊆ A)
    (hr : rho π ⁻¹' X ⊆ B) : Partial W A B where
  piece τ := if τ = π then X else ∅
  meas τ _ := by split <;> first | exact hm | exact MeasurableSet.empty
  left τ _ := by split <;> first | exact hl | exact empty_subset _
  right τ _ := by
    by_cases h : τ = π
    · subst τ
      simpa using hr
    · simp [h]
  disj_left := by
    intro τ _ σ _ hne
    change Disjoint (if τ = π then X else ∅) (if σ = π then X else ∅)
    by_cases h : τ = π
    · subst τ
      simp [Ne.symm hne]
    · simp [h]
  disj_right := by
    intro τ _ σ _ hne
    change Disjoint (rho τ ⁻¹' (if τ = π then X else ∅))
      (rho σ ⁻¹' (if σ = π then X else ∅))
    by_cases h : τ = π
    · subst τ
      simp [Ne.symm hne]
    · simp [h]

theorem single_source {π : Move} (hπ : π ∈ W) {X : Event} {hm hl hr} :
    (single (A := A) (B := B) (W := W) π X hm hl hr).source = X := by
  ext x
  simp [source, single, hπ]

theorem single_target {π : Move} (hπ : π ∈ W) {X : Event} {hm hl hr} :
    (single (A := A) (B := B) (W := W) π X hm hl hr).target = rho π ⁻¹' X := by
  ext x
  simp [target, single, hπ]

theorem greedy_on {S T : Event} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hs : S ⊆ A) (ht : T ⊆ B) (L : Finset Move) (hL : L ⊆ W) :
    ∃ P : Partial W A B, P.source ⊆ S ∧ P.target ⊆ T ∧
      ∀ π ∈ L, ∀ y ∈ T, rho π y ∈ S → rho π y ∈ P.source ∨ y ∈ P.target := by
  induction L using Finset.induction_on with
  | empty => exact ⟨empty _ _ _, by simp, by simp, by simp⟩
  | @insert π L _ ih =>
    have hπ : π ∈ W := hL (Finset.mem_insert_self ..)
    obtain ⟨P, hps, hpt, hmax⟩ := ih (fun _ h => hL (Finset.mem_insert_of_mem h))
    let X := (S \ P.source) ∩ (rho π.symm ⁻¹' (T \ P.target))
    have hm : MeasurableSet X := (hS.diff P.source_meas).inter
      ((hT.diff P.target_meas).preimage (measurable_rho _))
    have hl : X ⊆ S \ P.source := inter_subset_left
    have hr : rho π ⁻¹' X ⊆ T \ P.target := by
      intro y hy
      have hh : rho π.symm (rho π y) ∈ T \ P.target := hy.2
      rwa [rho_symm_left] at hh
    let D : Partial W A B := single π X hm (hl.trans (diff_subset.trans hs))
      (hr.trans (diff_subset.trans ht))
    have hd : D.source = X := single_source hπ
    have he : D.target = rho π ⁻¹' X := single_target hπ
    have ds : Disjoint P.source D.source := by
      rw [hd]
      exact disjoint_sdiff_right.mono_right hl
    have dt : Disjoint P.target D.target := by
      rw [he]
      exact disjoint_sdiff_right.mono_right hr
    refine ⟨P.glue D ds dt, ?_⟩
    rw [glue_source, glue_target, hd, he]
    refine ⟨union_subset hps (hl.trans diff_subset), union_subset hpt (hr.trans diff_subset), ?_⟩
    intro τ hτ y hy hx
    rcases Finset.mem_insert.mp hτ with hEq | hτ
    · subst τ
      by_cases hy' : y ∈ P.target
      · exact Or.inr (Or.inl hy')
      by_cases hx' : rho π y ∈ P.source
      · exact Or.inl (Or.inl hx')
      refine Or.inl (Or.inr ⟨⟨hx, hx'⟩, ?_⟩)
      rw [mem_preimage, rho_symm_left]
      exact ⟨hy, hy'⟩
    · exact (hmax τ hτ y hy hx).imp Or.inl Or.inl

theorem greedy (W : Finset Move) {S T : Event} (hS : MeasurableSet S)
    (hT : MeasurableSet T) (hs : S ⊆ A) (ht : T ⊆ B) :
    ∃ P : Partial W A B, P.source ⊆ S ∧ P.target ⊆ T ∧
      ∀ p : Bias, (bern p).real (neighborhood W S ∩ T) ≤
        (W.card + 1) * (bern p).real P.target := by
  obtain ⟨P, hps, hpt, hmax⟩ := greedy_on hS hT hs ht W (Finset.Subset.refl _)
  refine ⟨P, hps, hpt, ?_⟩
  intro p
  have hs' : neighborhood W S ∩ T ⊆ neighborhood W P.source ∪ P.target := by
    rintro y ⟨hy, ht'⟩
    obtain ⟨π, hπ, hx⟩ := mem_iUnion₂.mp hy
    exact (hmax π hπ y ht' hx).imp_left fun h => mem_iUnion₂.mpr ⟨π, hπ, h⟩
  calc
    _ ≤ (bern p).real (neighborhood W P.source ∪ P.target) := measureReal_mono hs'
    _ ≤ (bern p).real (neighborhood W P.source) + (bern p).real P.target :=
      measureReal_union_le _ _
    _ ≤ _ := by
      rw [add_mul, one_mul, ← P.equal_mass p]
      exact add_le_add (neighborhood_bound W p P.source_meas) le_rfl

end Prognostics.Borel.Matching.Partial
