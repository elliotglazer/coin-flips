import Prognostics.Borel.MatchingStep
import Prognostics.Borel.MatchingPack

/-!
# One quantitative Borel augmentation

For each newly reached layer choose a pack ending in unmatched targets. Remove
the old edges of that pack and insert its new edges. The cost of the change is
bounded by the number of newly matched targets times the number of left layers.
-/

open MeasureTheory Set
noncomputable section
namespace Prognostics.Borel.Matching.Partial

variable {W : Finset Move} {A B : Event} {M : Partial W A B}

theorem Pack.augment {i : ℕ} (q : M.Pack i (M.defect i)) : ∃ N, M.Improved N i := by
  have df : Disjoint M.target q.finish := disjoint_sdiff_right.mono_right
    (q.finish_sub.trans inter_subset_right)
  have ds : Disjoint (M.remove q.old).source q.new.source := by
    rw [remove_source]
    exact (disjoint_union_right.mpr ⟨disjoint_sdiff_left,
      disjoint_sdiff_right.mono_left diff_subset⟩).mono_right q.start
  have dt : Disjoint (M.remove q.old).target q.new.target := by
    rw [remove_target _ q.sub, q.ends]
    exact disjoint_union_right.mpr ⟨disjoint_sdiff_left, df.mono_left diff_subset⟩
  let N := (M.remove q.old).glue q.new ds dt
  have he : N.target = M.target ∪ q.finish := by
    rw [show N = (M.remove q.old).glue q.new ds dt from rfl, glue_target,
      remove_target _ q.sub, q.ends, ← union_assoc, diff_union_of_subset q.sub.target]
  have hl : M.lost N ⊆ q.old.source := by
    intro x hx
    obtain ⟨π, _, hπ, hn⟩ := mem_iUnion₂.mp hx
    by_contra h
    exact hn (Or.inl ⟨hπ, h⟩)
  have gain (p : Bias) :
      (bern p).real N.target - (bern p).real M.target = (bern p).real q.finish := by
    rw [he, measureReal_union df q.finish_meas, add_sub_cancel_left]
  refine ⟨N, ⟨?_, ?_, ?_⟩⟩
  · rw [he]
    exact subset_union_left
  · intro p
    rw [gain]
    exact (measureReal_mono (hl.trans q.retained)).trans (q.cost p)
  · intro p
    rw [gain]
    exact q.gain p

theorem augment (hA : MeasurableSet A) (hB : MeasurableSet B)
    (M : Partial W A B) (i : ℕ) : ∃ N, M.Improved N i := by
  obtain ⟨q⟩ := M.exists_pack hA i (M.defect_meas hA hB i) inter_subset_left
    (inter_subset_right.trans diff_subset)
  exact q.augment

end Prognostics.Borel.Matching.Partial
