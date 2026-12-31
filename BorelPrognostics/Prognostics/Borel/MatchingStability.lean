import Prognostics.Borel.MatchingStep
import Prognostics.Borel.LawProduct

/-!
# Stability of finite alternating searches

Summably many losses of edge labels imply eventual agreement with the limit,
almost everywhere. A fixed search depth uses just finitely many tests of labels
on coordinate permutations, so this agreement extends to its defect set.
-/

open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace Prognostics.Borel.Matching.Partial

variable {W : Finset Move} {A B : Event} {p : Bias}

def Stable (p : Bias) (E : ℕ → Event) (F : Event) : Prop :=
  ∀ᵐ x ∂bern p, ∀ᶠ n in atTop, x ∈ E n ↔ x ∈ F

namespace Stable

variable {E G : ℕ → Event} {F H : Event}

theorem const (p : Bias) (E : Event) : Stable p (fun _ => E) E :=
  Eventually.of_forall fun _ => Eventually.of_forall fun _ => Iff.rfl

theorem inter (he : Stable p E F) (hg : Stable p G H) :
    Stable p (fun n => E n ∩ G n) (F ∩ H) := by
  filter_upwards [he, hg] with x hx hy
  filter_upwards [hx, hy] with n h1 h2
  exact and_congr h1 h2

theorem union (he : Stable p E F) (hg : Stable p G H) :
    Stable p (fun n => E n ∪ G n) (F ∪ H) := by
  filter_upwards [he, hg] with x hx hy
  filter_upwards [hx, hy] with n h1 h2
  exact or_congr h1 h2

theorem diff (he : Stable p E F) (hg : Stable p G H) :
    Stable p (fun n => E n \ G n) (F \ H) := by
  filter_upwards [he, hg] with x hx hy
  filter_upwards [hx, hy] with n h1 h2
  exact and_congr h1 (not_congr h2)

theorem reindex (he : Stable p E F) (π : Move) :
    Stable p (fun n => rho π ⁻¹' E n) (rho π ⁻¹' F) :=
  (measurePreserving_rho p π.injective).quasiMeasurePreserving.ae he

theorem finite_union {E : Move → ℕ → Event} {F : Move → Event}
    (h : ∀ π ∈ W, Stable p (E π) (F π)) :
    Stable p (fun n => ⋃ π ∈ W, E π n) (⋃ π ∈ W, F π) := by
  have hall : ∀ᵐ x ∂bern p, ∀ π ∈ (W : Set Move),
      ∀ᶠ n in atTop, x ∈ E π n ↔ x ∈ F π :=
    (ae_ball_iff W.countable_toSet).mpr h
  filter_upwards [hall] with x hx
  have hlate : ∀ᶠ n in atTop, ∀ π ∈ (W : Set Move), x ∈ E π n ↔ x ∈ F π :=
    (eventually_all_finite W.finite_toSet).mpr hx
  filter_upwards [hlate] with n hn
  constructor
  · intro he
    obtain ⟨π, hπ, h'⟩ := mem_iUnion₂.mp he
    exact mem_iUnion₂.mpr ⟨π, hπ, (hn π hπ).mp h'⟩
  · intro hf
    obtain ⟨π, hπ, h'⟩ := mem_iUnion₂.mp hf
    exact mem_iUnion₂.mpr ⟨π, hπ, (hn π hπ).mpr h'⟩

end Stable

variable (P : ℕ → Partial W A B)

theorem persists {x : Board} {π : Move} (hπ : π ∈ W)
    {m : ℕ} (hm : x ∈ (P m).piece π)
    (hl : ∀ n ≥ m, x ∉ (P n).lost (P (n+1))) :
    x ∈ (limit P).piece π := by
  refine eventually_atTop.mpr ⟨m, ?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hm
  | succ n hn ih =>
    by_contra h
    exact hl n hn (mem_iUnion₂.mpr ⟨π, hπ, ih, h⟩)

theorem lost_limit_subset :
    (P 0).lost (limit P) ⊆ ⋃ n, (P n).lost (P (n+1)) := by
  intro x hx
  obtain ⟨π, hπ, h0, h1⟩ := mem_iUnion₂.mp hx
  by_contra h
  exact h1 (persists P hπ h0 fun n _ hn => h (mem_iUnion.mpr ⟨n, hn⟩))

theorem stable_piece (hl : (∑' n, bern p ((P n).lost (P (n+1)))) ≠ ∞)
    (π : Move) (hπ : π ∈ W) :
    Stable p (fun n => (P n).piece π) ((limit P).piece π) := by
  filter_upwards [ae_eventually_notMem hl] with x hx
  obtain ⟨m, hm⟩ := eventually_atTop.mp hx
  by_cases h : x ∈ (limit P).piece π
  · filter_upwards [show ∀ᶠ n in atTop, x ∈ (P n).piece π from h] with n hn
    exact iff_of_true hn h
  · filter_upwards [eventually_ge_atTop m] with n hn
    exact iff_of_false (fun he => h (persists P hπ he fun j hj => hm j (hn.trans hj))) h

theorem stable_defect (hl : (∑' n, bern p ((P n).lost (P (n+1)))) ≠ ∞)
    (i : ℕ) : Stable p (fun n => (P n).defect i) ((limit P).defect i) := by
  have hs := stable_piece P hl
  have sy : Stable p (fun n => (P n).source) (limit P).source :=
    Stable.finite_union (E := fun π n => (P n).piece π) hs
  have st : Stable p (fun n => (P n).target) (limit P).target :=
    Stable.finite_union (E := fun π n => rho π ⁻¹' (P n).piece π)
      (fun π hπ => (hs π hπ).reindex π)
  have hb (j : ℕ) : Stable p (fun n => (P n).before j) ((limit P).before j) := by
    induction j with
    | zero => exact .const p ∅
    | succ j ih =>
      have hp : Stable p (fun n => (P n).pull ((P n).before j))
          ((limit P).pull ((limit P).before j)) :=
        Stable.finite_union (E := fun π n =>
          (P n).piece π ∩ rho π.symm ⁻¹' (P n).before j)
          (fun π hπ => (hs π hπ).inter (ih.reindex π.symm))
      have hr : Stable p (fun n => (P n).reach j) ((limit P).reach j) :=
        ((Stable.const p A).diff sy).union hp
      exact Stable.finite_union (E := fun π n => rho π ⁻¹' (P n).reach j)
        (fun π _ => hr.reindex π)
  exact ((hb (i+1)).diff (hb i)).inter ((Stable.const p B).diff st)

end Prognostics.Borel.Matching.Partial
