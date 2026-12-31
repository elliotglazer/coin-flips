import Prognostics.Borel.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Limits of finite Borel matchings

The two sides of the graph are separate copies of the board, so their underlying events
may overlap.  The edge with label π joins x on the left to y on the right when
x = ρ(π)y.  Recording the label in each piece also settles ties between parallel edges.
A summable bound on the points with no current label or a changing label is enough to
take the limit.  The limit is defined before choosing a measure.
-/

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable section
namespace Prognostics.Borel

def UniformExpansion : Prop :=
  ∃ Q : Finset (Equiv.Perm ℕ), ∀ p : Bias, 0 < p.val → p.val < 1 →
    ∀ Y : Event, MeasurableSet Y →
      min (8 * (bern p).real Y) (15 / 16) ≤ (bern p).real (⋃ π ∈ Q, rho π ⁻¹' Y)

namespace Matching

abbrev Move := Equiv.Perm ℕ

def neighborhood (W : Finset Move) (Y : Event) : Event := ⋃ π ∈ W, rho π ⁻¹' Y

def Expands (μ : Measure Board) (W : Finset Move) (A B : Event) : Prop :=
  ∀ Y : Event, MeasurableSet Y → Y ⊆ A →
    μ.real B / 2 < μ.real (neighborhood W Y ∩ B) ∨
    2 * μ.real Y ≤ μ.real (neighborhood W Y ∩ B)

structure Partial (W : Finset Move) (A B : Event) where
  piece : Move → Event
  meas : ∀ π ∈ W, MeasurableSet (piece π)
  left : ∀ π ∈ W, piece π ⊆ A
  right : ∀ π ∈ W, (rho π ⁻¹' piece π) ⊆ B
  disj_left : (W : Set Move).PairwiseDisjoint piece
  disj_right : (W : Set Move).PairwiseDisjoint (fun π => rho π ⁻¹' piece π)

variable {W : Finset Move} {A B : Event}

namespace Partial

def source (M : Partial W A B) : Event := ⋃ π ∈ W, M.piece π
def target (M : Partial W A B) : Event := ⋃ π ∈ W, rho π ⁻¹' M.piece π

theorem source_meas (M : Partial W A B) : MeasurableSet M.source :=
  MeasurableSet.biUnion W.countable_toSet M.meas

theorem image_meas (M : Partial W A B) (π : Move) (hπ : π ∈ W) :
    MeasurableSet (rho π ⁻¹' M.piece π) :=
  (M.meas π hπ).preimage (measurable_rho π)

theorem target_meas (M : Partial W A B) : MeasurableSet M.target :=
  MeasurableSet.biUnion W.countable_toSet M.image_meas

theorem source_subset (M : Partial W A B) : M.source ⊆ A :=
  iUnion₂_subset M.left

theorem target_subset (M : Partial W A B) : M.target ⊆ B :=
  iUnion₂_subset M.right

theorem measure_source_eq_target (M : Partial W A B) (μ : Measure Board)
    (hp : ∀ π ∈ W, ∀ S : Event, MeasurableSet S → μ (rho π ⁻¹' S) = μ S) :
    μ M.source = μ M.target := by
  unfold source target
  rw [measure_biUnion_finset M.disj_left M.meas, measure_biUnion_finset M.disj_right M.image_meas]
  exact Finset.sum_congr rfl fun π hπ => (hp π hπ _ (M.meas π hπ)).symm

/-- An unmatched source or a source whose label is lost at the next stage. -/
def bad (M N : Partial W A B) : Event :=
  (A \ M.source) ∪ ⋃ π ∈ W, (M.piece π \ N.piece π)

def eventualPiece (M : ℕ → Partial W A B) (π : Move) : Event :=
  {x | ∀ᶠ n in atTop, x ∈ (M n).piece π}

theorem eventualPiece_meas (M : ℕ → Partial W A B) (π : Move) (hπ : π ∈ W) :
    MeasurableSet (eventualPiece M π) := by
  simp only [eventualPiece, eventually_atTop, setOf_exists, setOf_forall, setOf_mem_eq]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun m =>
    MeasurableSet.iInter fun _ => (M m).meas π hπ

/-- The same Borel matching works for each measure separately. -/
def limit (M : ℕ → Partial W A B) : Partial W A B where
  piece := eventualPiece M
  meas := eventualPiece_meas M
  left π hπ _ hx := by
    obtain ⟨n, hn⟩ := (show ∀ᶠ n in atTop, _ from hx).exists
    exact (M n).left π hπ hn
  right π hπ _ hx := by
    obtain ⟨n, hn⟩ := (show ∀ᶠ n in atTop, _ from hx).exists
    exact (M n).right π hπ hn
  disj_left := by
    intro π hπ τ hτ hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hp : ∀ᶠ n in atTop, x ∈ (M n).piece π := hx
    obtain ⟨n, hn, hn'⟩ := (hp.and (show ∀ᶠ n in atTop, x ∈ (M n).piece τ from hy)).exists
    exact Set.disjoint_left.mp ((M n).disj_left hπ hτ hne) hn hn'
  disj_right := by
    intro π hπ τ hτ hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hp : ∀ᶠ n in atTop, rho π x ∈ (M n).piece π := hx
    obtain ⟨n, hn, hn'⟩ :=
      (hp.and (show ∀ᶠ n in atTop, rho τ x ∈ (M n).piece τ from hy)).exists
    exact Set.disjoint_left.mp ((M n).disj_right hπ hτ hne)
      (show x ∈ rho π ⁻¹' (M n).piece π from hn) hn'

theorem mem_limit_source (M : ℕ → Partial W A B) {x : Board} (hx : x ∈ A)
    (h : ∀ᶠ n in atTop, x ∉ (M n).bad (M (n + 1))) :
    x ∈ (limit M).source := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp h
  have hmem : x ∈ (M n).source := by
    by_contra he
    exact hn n le_rfl (Or.inl ⟨hx, he⟩)
  obtain ⟨π, hπ, hxπ⟩ := mem_iUnion₂.mp hmem
  refine mem_iUnion₂.mpr ⟨π, hπ, eventually_atTop.mpr ⟨n, ?_⟩⟩
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact hxπ
  | succ m hm ih =>
    by_contra he
    exact hn m hm (Or.inr (mem_iUnion₂.mpr ⟨π, hπ, ih, he⟩))

theorem measure_unmatched_limit (M : ℕ → Partial W A B) {μ : Measure Board}
    (h : (∑' n, μ ((M n).bad (M (n + 1)))) ≠ ∞) :
    μ (A \ (limit M).source) = 0 := by
  refine measure_mono_null ?_ (ae_iff.mp (ae_eventually_notMem h))
  exact fun _ hx ht => hx.2 (mem_limit_source M hx.1 ht)

theorem summable_bad (M : ℕ → Partial W A B) {μ : Measure Board}
    {C r : ℝ} (hr : ‖r‖ < 1)
    (h : ∀ n : ℕ, μ ((M n).bad (M (n + 1))) ≤ ENNReal.ofReal (C * ((n + 1) * r ^ n))) :
    (∑' n, μ ((M n).bad (M (n + 1)))) ≠ ∞ := by
  have hs : Summable (fun n : ℕ => C * ((n + 1) * r ^ n)) := by
    simpa only [pow_one, add_mul, one_mul] using
      ((summable_pow_mul_geometric_of_norm_lt_one 1 hr).add
        (summable_geometric_of_norm_lt_one hr)).mul_left C
  exact ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum h)

end Partial
end Matching

open Matching in
/-- Quantitative input from the Borel augmenting-path procedure. Only one-sided change
bounds are needed. The constants and rate may depend on the measure. -/
def AugmentingMatchings : Prop :=
  ∀ W : Finset Move, (∀ π ∈ W, π.symm ∈ W) →
    ∀ A B : Event, MeasurableSet A → MeasurableSet B →
      ∃ M : ℕ → Partial W A B,
        ∀ p : Bias, 0 < p.val → p.val < 1 → 0 < (bern p).real A → bern p A = bern p B →
        Expands (bern p) W A B → Expands (bern p) W B A →
        ∃ C r : ℝ, ‖r‖ < 1 ∧ ∀ n : ℕ, bern p ((M n).bad (M (n + 1))) ≤
          ENNReal.ofReal (C * ((n + 1) * r ^ n))

end Prognostics.Borel
