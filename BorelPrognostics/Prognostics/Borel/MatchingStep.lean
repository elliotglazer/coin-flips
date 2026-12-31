import Prognostics.Borel.MatchingReach

/-!
# Quantitative contract for one Borel augmentation

The matching gains some previously unmatched targets and changes a controlled
number of source labels. Each assertion holds for the same update, for all biases.
-/

open MeasureTheory Set
noncomputable section
namespace Prognostics.Borel.Matching.Partial

variable {W : Finset Move} {A B : Event} (M N : Partial W A B)

/-- Sources which had a label and have lost it in the new matching. -/
def lost : Event := ⋃ π ∈ W, M.piece π \ N.piece π

theorem lost_meas : MeasurableSet (M.lost N) :=
  MeasurableSet.biUnion W.countable_toSet fun π hπ => (M.meas π hπ).diff (N.meas π hπ)

theorem bad_eq : M.bad N = (A \ M.source) ∪ M.lost N := rfl

structure Improved (i : ℕ) : Prop where
  grows : M.target ⊆ N.target
  cost : ∀ p : Bias, (bern p).real (M.lost N) ≤
    (i + 1) * ((bern p).real N.target - (bern p).real M.target)
  gain : ∀ p : Bias, (bern p).real (M.defect i) ≤
    ((W.card : ℝ) + 1) ^ (i + 1) * ((bern p).real N.target - (bern p).real M.target)

end Prognostics.Borel.Matching.Partial
