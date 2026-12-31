import Prognostics.Borel.MatchingAlgebra

/-!
# Alternating reachability in a finite Borel graph

The search starts at unmatched sources. It follows all graph edges to the
right and only matched edges back to the left. An unmatched target newly
reached at step n+1 is the endpoint of an augmenting path of length 2n+1.
-/

open MeasureTheory Set
noncomputable section
namespace Prognostics.Borel.Matching.Partial

variable {W : Finset Move} {A B : Event} (M : Partial W A B)

def before : ℕ → Event
  | 0 => ∅
  | n+1 => neighborhood W ((A \ M.source) ∪ M.pull (before n))

def reach (n : ℕ) : Event := (A \ M.source) ∪ M.pull (M.before n)

@[simp] theorem before_zero : M.before 0 = ∅ := rfl
theorem before_succ (n : ℕ) : M.before (n+1) = neighborhood W (M.reach n) := rfl
@[simp] theorem reach_zero : M.reach 0 = A \ M.source := by simp [reach]

theorem before_meas (hA : MeasurableSet A) (n : ℕ) : MeasurableSet (M.before n) := by
  induction n with
  | zero => exact .empty
  | succ n ih =>
    exact neighborhood_meas W ((hA.diff M.source_meas).union (M.pull_meas ih))

theorem reach_meas (hA : MeasurableSet A) (n : ℕ) : MeasurableSet (M.reach n) :=
  (hA.diff M.source_meas).union (M.pull_meas (M.before_meas hA n))

theorem reach_subset (n : ℕ) : M.reach n ⊆ A :=
  union_subset diff_subset ((M.pull_subset _).trans M.source_subset)

theorem before_mono : Monotone M.before := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact empty_subset _
  | succ n ih => exact neighborhood_mono W (union_subset_union (Subset.refl _) (M.pull_mono ih))

theorem reach_mono : Monotone M.reach :=
  fun _ _ h => union_subset_union (Subset.refl _) (M.pull_mono (M.before_mono h))

theorem mem_reach_iff {π : Move} (hπ : π ∈ W) {y : Board}
    (hy : rho π y ∈ M.piece π) (n : ℕ) :
    rho π y ∈ M.reach n ↔ y ∈ M.before n := by
  rw [reach, mem_union, M.mem_pull_iff hπ hy, rho_symm_left]
  exact or_iff_right fun h => h.2 (M.source_of_piece hπ hy)

/-- All new targets at step n+1. -/
def layer (n : ℕ) : Event := M.before (n+1) \ M.before n

/-- Left vertices first visited at step n. -/
def fresh : ℕ → Event
  | 0 => A \ M.source
  | n+1 => M.reach (n+1) \ M.reach n

theorem fresh_meas (hA : MeasurableSet A) (n : ℕ) : MeasurableSet (M.fresh n) := by
  cases n with
  | zero => exact hA.diff M.source_meas
  | succ n => exact (M.reach_meas hA _).diff (M.reach_meas hA _)

theorem fresh_subset (n : ℕ) : M.fresh n ⊆ M.reach n := by
  cases n with
  | zero => exact subset_union_left
  | succ n => exact diff_subset

theorem fresh_succ_matched (n : ℕ) : M.fresh (n+1) ⊆ M.source := by
  intro x hx
  rcases hx.1 with h | h
  · exact False.elim (hx.2 (Or.inl h))
  · exact M.pull_subset _ h

theorem layer_subset_neighbors (n : ℕ) : M.layer n ⊆ neighborhood W (M.fresh n) := by
  cases n with
  | zero =>
    rw [layer, before_succ, reach_zero]
    exact diff_subset
  | succ n =>
    rintro y ⟨hy, hy'⟩
    obtain ⟨π, hπ, hp⟩ := mem_iUnion₂.mp (show y ∈ neighborhood W (M.reach (n+1)) from hy)
    exact mem_iUnion₂.mpr ⟨π, hπ, hp, fun hx => hy' (mem_iUnion₂.mpr ⟨π, hπ, hx⟩)⟩

theorem target_of_fresh (n : ℕ) {S : Event} (hS : MeasurableSet S)
    (hs : S ⊆ M.fresh (n+1)) : (M.keep S hS).target ⊆ M.layer n := by
  intro y hy
  obtain ⟨π, hπ, hx, hx'⟩ := mem_iUnion₂.mp hy
  exact ⟨(M.mem_reach_iff hπ hx _).mp (hs hx').1,
    fun h => (hs hx').2 ((M.mem_reach_iff hπ hx _).mpr h)⟩

def defect (n : ℕ) : Event := M.layer n ∩ (B \ M.target)

theorem defect_meas (hA : MeasurableSet A) (hB : MeasurableSet B) (n : ℕ) :
    MeasurableSet (M.defect n) :=
  ((M.before_meas hA _).diff (M.before_meas hA _)).inter (hB.diff M.target_meas)

def NoShort (p : Bias) (k : ℕ) : Prop :=
  ∀ i ≤ k, bern p (M.defect i) = 0

theorem noShort_null (p : Bias) (k : ℕ) (h : M.NoShort p k) (i : ℕ) (hi : i ≤ k + 1) :
    bern p ((M.before i ∩ B) \ M.target) = 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    have sub : ((M.before (i+1) ∩ B) \ M.target) ⊆
        ((M.before i ∩ B) \ M.target) ∪ M.defect i := by
      rintro y ⟨⟨hy, hb⟩, ht⟩
      by_cases hy' : y ∈ M.before i
      · exact Or.inl ⟨⟨hy', hb⟩, ht⟩
      · exact Or.inr ⟨⟨hy, hy'⟩, hb, ht⟩
    exact measure_mono_null sub (measure_union_null (ih (by omega)) (h i (by omega)))

end Prognostics.Borel.Matching.Partial
