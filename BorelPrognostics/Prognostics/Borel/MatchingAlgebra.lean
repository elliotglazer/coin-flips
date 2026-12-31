import Prognostics.Borel.MatchingCover
import Prognostics.Borel.LawProduct

/-!
# Restrictions and unions of Borel matchings

We use partial matchings with the same ambient graph throughout. A restriction
at one shore gives a Borel set at the other shore of exactly the same mass.
These operations permit augmenting a whole Borel family of disjoint paths.
-/

open MeasureTheory Set
open scoped Classical
noncomputable section
namespace Prognostics.Borel.Matching

@[simp] theorem rho_symm_left (π : Move) (x : Board) : rho π.symm (rho π x) = x := by
  ext n
  simp [rho]

@[simp] theorem rho_symm_right (π : Move) (x : Board) : rho π (rho π.symm x) = x := by
  ext n
  simp [rho]

theorem neighborhood_mono (W : Finset Move) {S T : Event} (h : S ⊆ T) :
    neighborhood W S ⊆ neighborhood W T := by
  intro x hx
  obtain ⟨π, hπ, hπx⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨π, hπ, h hπx⟩

theorem neighborhood_bound (W : Finset Move) (p : Bias) {S : Event} (hS : MeasurableSet S) :
    (bern p).real (neighborhood W S) ≤ W.card * (bern p).real S := by
  refine (measureReal_biUnion_finset_le W (fun π => rho π ⁻¹' S)).trans ?_
  simp only [Measure.real, fun π : Move => bern_preimage p π.injective hS,
    Finset.sum_const, nsmul_eq_mul, le_refl]

namespace Partial

variable {W : Finset Move} {A B : Event} (M : Partial W A B)

theorem source_of_piece {π : Move} (hπ : π ∈ W) : M.piece π ⊆ M.source :=
  fun _ h => mem_iUnion₂.mpr ⟨π, hπ, h⟩

theorem target_of_piece {π : Move} (hπ : π ∈ W) : rho π ⁻¹' M.piece π ⊆ M.target :=
  fun _ h => mem_iUnion₂.mpr ⟨π, hπ, h⟩

theorem equal_mass (p : Bias) : (bern p).real M.source = (bern p).real M.target :=
  congrArg ENNReal.toReal (M.measure_source_eq_target (bern p)
    fun π _ _ h => bern_preimage p π.injective h)

def IsPart (N M : Partial W A B) : Prop := ∀ π ∈ W, N.piece π ⊆ M.piece π

variable {M} {N K : Partial W A B}

theorem IsPart.source (h : N.IsPart M) : N.source ⊆ M.source :=
  iUnion₂_subset fun π hπ => (h π hπ).trans (M.source_of_piece hπ)

theorem IsPart.target (h : N.IsPart M) : N.target ⊆ M.target :=
  iUnion₂_subset fun π hπ => (preimage_mono (h π hπ)).trans (M.target_of_piece hπ)

theorem IsPart.trans (h : K.IsPart N) (h' : N.IsPart M) : K.IsPart M :=
  fun π hπ => (h π hπ).trans (h' π hπ)

variable (M)

def empty (W : Finset Move) (A B : Event) : Partial W A B where
  piece _ := ∅
  meas _ _ := .empty
  left _ _ := empty_subset _
  right _ _ := empty_subset _
  disj_left := fun _ _ _ _ _ => disjoint_empty _
  disj_right := fun _ _ _ _ _ => disjoint_empty _

@[simp] theorem empty_source : (empty W A B).source = ∅ := by simp [source, empty]
@[simp] theorem empty_target : (empty W A B).target = ∅ := by simp [target, empty]
theorem empty_part : (empty W A B).IsPart M := fun _ _ => empty_subset _

/-- Pull a set back along matched edges. -/
def pull (T : Event) : Event := ⋃ π ∈ W, M.piece π ∩ rho π.symm ⁻¹' T

theorem pull_meas {T : Event} (hT : MeasurableSet T) : MeasurableSet (M.pull T) :=
  MeasurableSet.biUnion W.countable_toSet fun π hπ =>
    (M.meas π hπ).inter (hT.preimage (measurable_rho _))

theorem pull_subset (T : Event) : M.pull T ⊆ M.source :=
  iUnion₂_subset fun _ hπ => inter_subset_left.trans (M.source_of_piece hπ)

theorem pull_mono {S T : Event} (h : S ⊆ T) : M.pull S ⊆ M.pull T := by
  intro x hx
  obtain ⟨π, hπ, hxπ, hxS⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨π, hπ, hxπ, h hxS⟩

@[simp] theorem pull_empty : M.pull ∅ = ∅ := by simp [pull]

theorem mem_pull_iff {x : Board} {π : Move} (hπ : π ∈ W) (hx : x ∈ M.piece π) (T : Event) :
    x ∈ M.pull T ↔ rho π.symm x ∈ T := by
  constructor
  · intro h
    obtain ⟨τ, hτ, hxτ, ht⟩ := mem_iUnion₂.mp h
    have e : π = τ := Classical.byContradiction fun he => Set.disjoint_left.mp (M.disj_left hπ hτ he) hx hxτ
    subst τ
    exact ht
  · exact fun h => mem_iUnion₂.mpr ⟨π, hπ, hx, h⟩

def keep (S : Event) (hS : MeasurableSet S) : Partial W A B where
  piece π := M.piece π ∩ S
  meas π hπ := (M.meas π hπ).inter hS
  left π hπ := inter_subset_left.trans (M.left π hπ)
  right π hπ := (preimage_mono inter_subset_left).trans (M.right π hπ)
  disj_left := fun _ hπ _ hτ h =>
    (M.disj_left hπ hτ h).mono inter_subset_left inter_subset_left
  disj_right := fun _ hπ _ hτ h => (M.disj_right hπ hτ h).mono
    (preimage_mono inter_subset_left) (preimage_mono inter_subset_left)

theorem keep_part {S : Event} (hS : MeasurableSet S) : (M.keep S hS).IsPart M :=
  fun _ _ => inter_subset_left

theorem keep_source {S : Event} (hS : MeasurableSet S) :
    (M.keep S hS).source = M.source ∩ S := by
  ext x
  simp only [source, keep, mem_iUnion, mem_inter_iff]
  exact ⟨fun ⟨π, hπ, hx, hs⟩ => ⟨⟨π, hπ, hx⟩, hs⟩,
    fun ⟨⟨π, hπ, hx⟩, hs⟩ => ⟨π, hπ, hx, hs⟩⟩


theorem IsPart.at_label {M N : Partial W A B} (h : N.IsPart M) {π : Move}
    (hπ : π ∈ W) {x : Board} (hx : x ∈ M.piece π) :
    x ∈ N.source ↔ x ∈ N.piece π := by
  refine ⟨fun hh => ?_, fun hx' => N.source_of_piece hπ hx'⟩
  obtain ⟨τ, hτ, ht⟩ := mem_iUnion₂.mp hh
  have he : π = τ := Classical.byContradiction fun e =>
    Set.disjoint_left.mp (M.disj_left hπ hτ e) hx (h τ hτ ht)
  subst τ
  exact ht

theorem IsPart.at_target {M N : Partial W A B} (h : N.IsPart M) {π : Move}
    (hπ : π ∈ W) {y : Board} (hy : rho π y ∈ M.piece π) :
    y ∈ N.target ↔ rho π y ∈ N.piece π := by
  refine ⟨fun hh => ?_, fun hy' => N.target_of_piece hπ hy'⟩
  obtain ⟨τ, hτ, ht⟩ := mem_iUnion₂.mp hh
  have he : π = τ := Classical.byContradiction fun e =>
    Set.disjoint_left.mp (M.disj_right hπ hτ e) (show y ∈ rho π ⁻¹' M.piece π from hy)
      (h τ hτ ht)
  subst τ
  exact ht

theorem keep_target_iff {S : Event} (hS : MeasurableSet S) {π : Move}
    (hπ : π ∈ W) {y : Board} (hy : rho π y ∈ M.piece π) :
    y ∈ (M.keep S hS).target ↔ rho π y ∈ S :=
  ((M.keep_part hS).at_target hπ hy).trans (and_iff_right hy)

def keepRight (T : Event) (hT : MeasurableSet T) : Partial W A B :=
  M.keep _ (M.pull_meas hT)

theorem keepRight_part {T : Event} (hT : MeasurableSet T) : (M.keepRight T hT).IsPart M :=
  M.keep_part _

theorem keepRight_source {T : Event} (hT : MeasurableSet T) :
    (M.keepRight T hT).source = M.pull T := by
  rw [keepRight, keep_source, inter_eq_self_of_subset_right (M.pull_subset T)]

theorem keepRight_target {T : Event} (hT : MeasurableSet T) :
    (M.keepRight T hT).target = M.target ∩ T := by
  ext y
  by_cases hy : y ∈ M.target
  · obtain ⟨π, hπ, hp⟩ := mem_iUnion₂.mp hy
    have hpy : rho π y ∈ M.piece π := hp
    rw [keepRight, M.keep_target_iff _ hπ hpy, M.mem_pull_iff hπ hpy, rho_symm_left,
      mem_inter_iff, and_iff_right (M.target_of_piece hπ hp)]
  · exact iff_of_false (fun h => hy ((M.keepRight_part hT).target h)) (fun h => hy h.1)

theorem mass_pull (p : Bias) {T : Event} (hT : MeasurableSet T) :
    (bern p).real (M.pull T) = (bern p).real (M.target ∩ T) := by
  rw [← M.keepRight_source hT, ← M.keepRight_target hT]
  exact (M.keepRight _ hT).equal_mass p

def remove (N : Partial W A B) : Partial W A B := M.keep N.sourceᶜ N.source_meas.compl

theorem remove_source : (M.remove N).source = M.source \ N.source :=
  M.keep_source _

theorem remove_target (h : N.IsPart M) : (M.remove N).target = M.target \ N.target := by
  ext y
  by_cases hy : y ∈ M.target
  · obtain ⟨π, hπ, hp⟩ := mem_iUnion₂.mp hy
    have hpy : rho π y ∈ M.piece π := hp
    rw [remove, M.keep_target_iff _ hπ hpy, mem_compl_iff, h.at_label hπ hpy, mem_diff,
      and_iff_right (M.target_of_piece hπ hp), h.at_target hπ hpy]
  · exact iff_of_false (fun h => hy ((M.keep_part N.source_meas.compl).target h)) (fun h => hy h.1)

variable (N)
def glue (ds : Disjoint M.source N.source) (dt : Disjoint M.target N.target) :
    Partial W A B where
  piece π := M.piece π ∪ N.piece π
  meas π hπ := (M.meas π hπ).union (N.meas π hπ)
  left π hπ := union_subset (M.left π hπ) (N.left π hπ)
  right π hπ := union_subset (M.right π hπ) (N.right π hπ)
  disj_left := by
    intro π hπ τ hτ h
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨M.disj_left hπ hτ h,
      ds.mono (M.source_of_piece hπ) (N.source_of_piece hτ)⟩, disjoint_union_right.mpr
      ⟨ds.symm.mono (N.source_of_piece hπ) (M.source_of_piece hτ), N.disj_left hπ hτ h⟩⟩
  disj_right := by
    intro π hπ τ hτ h
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨M.disj_right hπ hτ h,
      dt.mono (M.target_of_piece hπ) (N.target_of_piece hτ)⟩, disjoint_union_right.mpr
      ⟨dt.symm.mono (N.target_of_piece hπ) (M.target_of_piece hτ), N.disj_right hπ hτ h⟩⟩

theorem glue_source {ds dt} : (M.glue N ds dt).source = M.source ∪ N.source := by
  ext x
  simp only [source, glue, mem_iUnion, mem_union]
  grind

theorem glue_target {ds dt} : (M.glue N ds dt).target = M.target ∪ N.target := by
  ext x
  simp only [target, glue, mem_iUnion, mem_union, mem_preimage]
  grind

end Partial
end Prognostics.Borel.Matching
