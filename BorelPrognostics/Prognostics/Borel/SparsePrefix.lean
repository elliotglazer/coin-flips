import Prognostics.Borel.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Summable prefix covers on the Cantor cube

Partition the kth open cover by the first witnessing prefix of length at least k.
The length constraint forces arbitrarily late hits without any assumption on atom sizes.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology Function

noncomputable section
namespace Prognostics.Borel.Sparse

theorem isOpen_of_prefix {n : ℕ} {E : Event}
    (hE : Supported (Iio n) E) : IsOpen E := by
  refine (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).isOpen_iff.mpr ?_
  intro x hx
  refine ⟨PiNat.cylinder x n, ⟨x, n, rfl⟩, PiNat.self_mem_cylinder x n, ?_⟩
  intro y hy
  apply (hE (x := y) (y := x) ?_).mpr hx
  exact fun i hi => PiNat.mem_cylinder_iff.mp hy i hi

/-- A prefix of length exactly `n` first witnesses membership in `U`,
among the prefixes of length at least `k`. -/
def firstHit (U : Event) (k n : ℕ) : Event :=
  {x | k ≤ n ∧ PiNat.cylinder x n ⊆ U ∧
    ∀ i < n, k ≤ i → ¬ PiNat.cylinder x i ⊆ U}

theorem supported_firstHit (U : Event) (k n : ℕ) :
    Supported (Iio n) (firstHit U k n) := by
  intro x y hxy
  have heq (i : ℕ) (hi : i ≤ n) : PiNat.cylinder x i = PiNat.cylinder y i :=
    PiNat.mem_cylinder_iff_eq.mp (PiNat.mem_cylinder_iff.mpr
      (fun j hj => hxy (hj.trans_le hi)))
  simp only [firstHit, mem_setOf_eq]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · rw [heq n le_rfl]
  · exact forall_congr' fun i => forall_congr' fun hi => by rw [heq i hi.le]

theorem firstHit_subset (U : Event) (k n : ℕ) : firstHit U k n ⊆ U :=
  fun x hx => hx.2.1 (PiNat.self_mem_cylinder x n)

theorem pairwise_disjoint_firstHit (U : Event) (k : ℕ) :
    Pairwise (Disjoint on fun n => firstHit U k n) := by
  intro m n hmn
  apply Set.disjoint_left.mpr
  intro x hm hn
  rcases lt_or_gt_of_ne hmn with h | h
  · exact hn.2.2 m h hm.1 hm.2.1
  · exact hm.2.2 n h hn.1 hn.2.1

theorem exists_firstHit {U : Event} (ho : IsOpen U) {x : Board} (hx : x ∈ U) (k : ℕ) :
    ∃ n ≥ k, x ∈ firstHit U k n := by
  classical
  obtain ⟨_, ⟨y, i, rfl⟩, hy, hU⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open hx ho
  rw [← PiNat.mem_cylinder_iff_eq.mp hy] at hU
  have he : ∃ n, k ≤ n ∧ PiNat.cylinder x n ⊆ U :=
    ⟨max k i, le_max_left _ _, (PiNat.cylinder_anti x (le_max_right _ _)).trans hU⟩
  obtain ⟨hkn, hn⟩ := Nat.find_spec he
  exact ⟨Nat.find he, hkn, hkn, hn, fun j hj hkj h => Nat.find_min he hj ⟨hkj, h⟩⟩

theorem tsum_firstHit_le (μ : Measure Board) (U : Event) (k : ℕ) :
    ∑' n, μ (firstHit U k n) ≤ μ U := by
  rw [← measure_iUnion (pairwise_disjoint_firstHit U k)
    (fun n => (isOpen_of_prefix (supported_firstHit U k n)).measurableSet)]
  exact measure_mono (iUnion_subset (firstHit_subset U k))

theorem supported_union {s : Set ℕ} {E : ℕ → Event} (hE : ∀ i, Supported s (E i)) :
    Supported s (⋃ i, E i) := by
  intro x y hxy
  rw [mem_iUnion, mem_iUnion]
  exact exists_congr fun i => hE i hxy

/-- A null set, even if nonmeasurable, lies in the limsup of prefix events whose
measures have finite sum. The measure need only be outer regular. -/
theorem summable_prefix_cover {μ : Measure Board} [Measure.OuterRegular μ]
    {N : Event} (hN : μ N = 0) :
    ∃ F : ℕ → Event, (∀ i, Supported (Iio i) (F i)) ∧
      (∑' i, μ (F i)) ≠ ∞ ∧ N ⊆ limsup F atTop := by
  have hs (k : ℕ) : μ N < (2⁻¹ : ℝ≥0∞) ^ k := by
    rw [hN]
    exact pos_iff_ne_zero.mpr (pow_ne_zero k (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top).ne')
  choose U hNU ho hμ using fun k => N.exists_isOpen_lt_of_lt _ (hs k)
  let D (k i : ℕ) := firstHit (U k) k i
  refine ⟨fun i => ⋃ k, D k i,
    fun i => supported_union (fun k => supported_firstHit (U k) k i), ?_, ?_⟩
  · apply ne_top_of_le_ne_top (b := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top
    calc
      _ ≤ ∑' i, ∑' k, μ (D k i) := ENNReal.tsum_le_tsum fun i => measure_iUnion_le _
      _ = ∑' k, ∑' i, μ (D k i) := ENNReal.tsum_comm
      _ ≤ ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k :=
        ENNReal.tsum_le_tsum fun k => (tsum_firstHit_le μ (U k) k).trans (hμ k).le
      _ = 2 := ENNReal.tsum_geometric_two
  · intro x hx
    rw [mem_limsup_iff_frequently_mem, frequently_atTop]
    intro k
    obtain ⟨n, hkn, hn⟩ := exists_firstHit (ho k) (hNU k hx) k
    exact ⟨n, hkn, mem_iUnion.mpr ⟨k, hn⟩⟩

end Prognostics.Borel.Sparse
