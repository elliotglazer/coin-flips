import Prognostics.Borel.SparseRegular

/-!
# A jointly measurable summable prefix cover

A single sequence of Borel tests on (bias, board) suffices simultaneously for all
Bernoulli laws. At each fixed bias every point of the given universally null
event is hit arbitrarily late, with total test probability as small as desired.
-/

open MeasureTheory Filter Set
open scoped ENNReal Function

noncomputable section
namespace Prognostics.Borel.SparseParam

/-- Delay a prefix code until stage k. -/
def delayed (A : ℕ → Joint) (k n : ℕ) : Joint :=
  if k ≤ n then A n else ∅

/-- Enter a delayed code at exactly stage n. -/
def entry (A : ℕ → Joint) (k n : ℕ) : Joint :=
  delayed A k n \ ⋃ i ∈ Iio n, delayed A k i

theorem prefix_delayed {A : ℕ → Joint} (hA : ∀ n, Prefix n (A n)) (k n : ℕ) :
    Prefix n (delayed A k n) := by
  unfold delayed
  split
  · exact hA n
  · exact Prefix.empty n

theorem prefix_entry {A : ℕ → Joint} (hA : ∀ n, Prefix n (A n)) (k n : ℕ) :
    Prefix n (entry A k n) :=
  (prefix_delayed hA k n).diff (Prefix.biUnion fun i hi =>
    (prefix_delayed hA k i).mono (le_of_lt (show i < n from hi)))

theorem entry_subset (A : ℕ → Joint) (k n : ℕ) :
    entry A k n ⊆ ⋃ i, A i := by
  refine Subset.trans diff_subset ?_
  unfold delayed
  split
  · exact subset_iUnion _ _
  · exact empty_subset _

theorem exists_entry {A : ℕ → Joint} (hm : Monotone A) (k : ℕ)
    {z : Bias × Board} (hz : z ∈ ⋃ i, A i) :
    ∃ n ≥ k, z ∈ entry A k n := by
  classical
  obtain ⟨m, hzm⟩ := mem_iUnion.mp hz
  have h : ∃ n, z ∈ delayed A k n := by
    refine ⟨max k m, ?_⟩
    rw [delayed, if_pos (le_max_left _ _)]
    exact hm (le_max_right _ _) hzm
  have he := Nat.find_spec h
  have hge : k ≤ Nat.find h := by
    by_contra hlt
    rw [delayed, if_neg hlt] at he
    exact he
  refine ⟨Nat.find h, hge, he, ?_⟩
  intro hx
  obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hx
  exact Nat.find_min h hi hzi

theorem pairwise_entry (A : ℕ → Joint) (k : ℕ) (p : Bias) :
    Pairwise (Disjoint on fun n => fiber (entry A k n) p) := by
  intro i j hij
  refine disjoint_left.mpr ?_
  intro x hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact hj.2 (mem_iUnion₂.mpr ⟨i, h, hi.1⟩)
  · exact hi.2 (mem_iUnion₂.mpr ⟨j, h, hj.1⟩)

theorem tsum_entry {A : ℕ → Joint} (hA : ∀ n, Prefix n (A n)) (k : ℕ) (p : Bias) :
    ∑' n, bern p (fiber (entry A k n) p) ≤ bern p (fiber (⋃ i, A i) p) := by
  rw [← measure_iUnion (pairwise_entry A k p) (fun n =>
    (prefix_entry hA k n).1.preimage measurable_prodMk_left)]
  exact measure_mono (iUnion_subset fun n => preimage_mono (entry_subset A k n))

theorem joint_cover {E : Event} (hE : MeasurableSet E) (h0 : ∀ p, bern p E = 0)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ C : ℕ → Joint, (∀ n, Prefix n (C n)) ∧
      ∀ p, E ⊆ limsup (fun n => fiber (C n) p) atTop ∧
        ∑' n, bern p (fiber (C n) p) < ε := by
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  choose U hu hcov using fun k => upper_borel hE (δ k) (hδ k)
  unfold Coded at hu
  choose A hmono hA hcode using hu
  let D (k n : ℕ) := entry (A k) k n
  let C (n : ℕ) := ⋃ k, D k n
  refine ⟨C, fun n => Prefix.iUnion (fun k => prefix_entry (hA k) k n), fun p => ⟨?_, ?_⟩⟩
  · intro x hx
    rw [mem_limsup_iff_frequently_mem, frequently_atTop]
    intro k
    have hz : (p, x) ∈ ⋃ i, A k i := by
      rw [hcode k]
      exact (hcov k p).1 hx
    obtain ⟨n, hn, hx'⟩ := exists_entry (hmono k) k hz
    exact ⟨n, hn, mem_iUnion.mpr ⟨k, hx'⟩⟩
  · have hrow (k : ℕ) : (∑' n, bern p (fiber (D k n) p)) ≤ δ k := by
      have h := tsum_entry (hA k) k p
      rw [hcode k] at h
      have h' := (hcov k p).2
      rw [excess, measure_diff_null (h0 p)] at h'
      exact h.trans h'.le
    have hcol (n : ℕ) :
        bern p (fiber (C n) p) ≤ ∑' k, bern p (fiber (D k n) p) := by
      have heq : fiber (C n) p = ⋃ k, fiber (D k n) p := by
        simp only [fiber, C, preimage_iUnion]
      rw [heq]
      exact measure_iUnion_le _
    calc
      _ ≤ ∑' n, ∑' k, bern p (fiber (D k n) p) := ENNReal.tsum_le_tsum hcol
      _ = ∑' k, ∑' n, bern p (fiber (D k n) p) := ENNReal.tsum_comm
      _ ≤ ∑' k, δ k := ENNReal.tsum_le_tsum hrow
      _ < ε := hsum

end Prognostics.Borel.SparseParam

namespace Prognostics.Borel

open SparseParam ProbabilityTheory

theorem measurable_bern_family {A : Bias → Event}
    (hA : MeasurableSet {z : Bias × Board | z.2 ∈ A z.1}) :
    Measurable (fun p => bern p (A p)) := by
  let κ : Kernel Bias Board := ⟨bern, measurable_bern⟩
  exact Kernel.measurable_kernel_prodMk_left_of_finite (κ := κ) hA
    (fun p => by change IsFiniteMeasure (bern p); infer_instance)

/-- Jointly measurable prefix tests of arbitrarily small total probability. -/
theorem parametric_prefix_cover_lt {E : Event} (hE : MeasurableSet E)
    (h0 : ∀ p, bern p E = 0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ C : Bias → ℕ → Event, (∀ n, MeasurableSet {z : Bias × Board | z.2 ∈ C z.1 n}) ∧
      ∀ p, (∀ n, Supported (Iio n) (C p n)) ∧ E ⊆ limsup (C p) atTop ∧
        ∑' n, bern p (C p n) < ε := by
  obtain ⟨C, hC, hcov⟩ := joint_cover hE h0 hε
  exact ⟨fun p n => fiber (C n) p, fun n => (hC n).1, fun p => ⟨fun n => (hC n).2 p, hcov p⟩⟩

/-- The probability budget used by the finite compression argument. -/
theorem parametric_prefix_cover {E : Event} (hE : MeasurableSet E)
    (h0 : ∀ p, bern p E = 0) :
    ∃ C : Bias → ℕ → Event, (∀ n, MeasurableSet {z : Bias × Board | z.2 ∈ C z.1 n}) ∧
      ∀ p, (∀ n, Supported (Iio n) (C p n)) ∧ E ⊆ limsup (C p) atTop ∧
        ∑' n, bern p (C p n) < (1 / 4 : ℝ≥0∞) :=
  parametric_prefix_cover_lt hE h0 (ENNReal.div_pos_iff.mpr ⟨one_ne_zero, ENNReal.ofNat_ne_top⟩)

end Prognostics.Borel
