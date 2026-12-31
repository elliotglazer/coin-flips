import Prognostics.Borel.SparseDelete

/-!
# Thinning a summable prefix cover

For each k the kth block retains the coordinates from a k through a (k + 2) - 1.
It absorbs all prefix lengths in [a (k + 1), a (k + 2)). The cutoff a (k + 1)
is chosen after bounding the cost of deleting the first a k coordinates.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section
namespace Prognostics.Borel.Sparse

/-- The part of a prefix cover with lengths in a specified band. -/
def band (F : ℕ → Event) (n m : ℕ) : Event :=
  ⋃ i ∈ Ico n m, F i

theorem supported_band {F : ℕ → Event} (hF : ∀ i, Supported (Iio i) (F i)) (n m : ℕ) :
    Supported (Iio m) (band F n m) := by
  intro x y hxy
  simp only [band, mem_iUnion]
  refine exists_congr fun i => exists_congr fun hi => hF i ?_
  exact fun j hj => hxy (lt_trans hj hi.2)

/-- A block event uses only the two consecutive intervals numbered k and k + 1. -/
def block (F : ℕ → Event) (a : ℕ → ℕ) (k : ℕ) : Event :=
  erasePrefix (a k) (band F (a (k + 1)) (a (k + 2)))

theorem supported_block {F : ℕ → Event} (hF : ∀ i, Supported (Iio i) (F i))
    (a : ℕ → ℕ) (k : ℕ) :
    Supported (Ico (a k) (a (k + 2))) (block F a k) :=
  supported_erasePrefix (supported_band hF _ _)

theorem measurableSet_block {F : ℕ → Event} (hF : ∀ i, Supported (Iio i) (F i))
    (a : ℕ → ℕ) (k : ℕ) : MeasurableSet (block F a k) :=
  (isOpen_of_prefix (n := a (k + 2))
    (fun _ _ hxy => supported_block hF a k (fun _ hj => hxy hj.2))).measurableSet

/-- Grouping consecutive ranges of prefix lengths preserves arbitrarily late hits. -/
theorem limsup_subset_bands {F B : ℕ → Event} {a : ℕ → ℕ} (ha : StrictMono a)
    (hB : ∀ k, band F (a (k + 1)) (a (k + 2)) ⊆ B k) :
    limsup F atTop ⊆ limsup B atTop := by
  classical
  intro x hx
  rw [mem_limsup_iff_frequently_mem, frequently_atTop] at hx ⊢
  intro k
  obtain ⟨i, hki, hi⟩ := hx (a (k + 1))
  have ex : ∃ j, i < a j := ⟨i + 1, (Nat.lt_succ_self i).trans_le (ha.id_le _)⟩
  let t := Nat.find ex
  have ht : i < a t := Nat.find_spec ex
  have hkt : k + 1 < t := ha.lt_iff_lt.mp (hki.trans_lt ht)
  let l := t - 2
  have hl : l + 2 = t := by omega
  have hl₁ : a (l + 1) ≤ i := le_of_not_gt (Nat.find_min ex (show l + 1 < t by omega))
  have hl₂ : i < a (l + 2) := by rwa [hl]
  refine ⟨l, by omega, hB l ?_⟩
  exact mem_iUnion₂.mpr ⟨i, ⟨hl₁, hl₂⟩, hi⟩

theorem limsup_subset_block {F : ℕ → Event} {a : ℕ → ℕ} (ha : StrictMono a) :
    limsup F atTop ⊆ limsup (block F a) atTop :=
  limsup_subset_bands ha (fun _ => subset_erasePrefix _ _)

/-- Summability implies the measure of the union of the remaining events tends to zero. -/
theorem tendsto_measure_tail {μ : Measure Board} [IsFiniteMeasure μ] {F : ℕ → Event}
    (hF : ∀ i, MeasurableSet (F i)) (hμ : (∑' i, μ (F i)) ≠ ∞) :
    Tendsto (fun m : ℕ => μ (⋃ i ≥ m, F i)) atTop (𝓝 0) := by
  let T (m : ℕ) := ⋃ i ≥ m, F i
  have hT : Antitone T := by
    intro n m hnm x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i, hnm.trans hi, hxi⟩
  have hI : (⋂ m, T m) = limsup F atTop := by
    ext x
    simp only [T, mem_limsup_iff_frequently_mem, frequently_atTop, mem_iInter, mem_iUnion,
      exists_prop]
  have hm (m : ℕ) : MeasurableSet (T m) :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hF i
  have h := tendsto_measure_iInter_atTop (μ := μ) (fun m => (hm m).nullMeasurableSet)
    hT ⟨0, measure_ne_top μ _⟩
  rw [hI, measure_limsup_atTop_eq_zero hμ] at h
  exact h

/-- No uniform bound in n is needed. For each fixed n there must be some positive
coefficient controlling the cost of erasing n initial bits. -/
def BoundedDeletion (μ : Measure Board) : Prop :=
  ∀ n : ℕ, ∃ c : ℝ≥0∞, 0 < c ∧
    ∀ E : Event, MeasurableSet E → c * μ (erasePrefix n E) ≤ μ E

/-- Each selected band has room in the summability budget for a prescribed
inflation of its measure. The permitted factor can depend both on the stage
and on the previous cutoff. The two-step spacing leaves infinitely many gaps
between the selected cutoffs themselves. At each stage an arbitrary infinite
set of allowable cutoff locations may be prescribed. -/
theorem exists_small_bands {μ : Measure Board} [IsFiniteMeasure μ]
    {F : ℕ → Event} (hF : ∀ i, Supported (Iio i) (F i))
    (hμ : (∑' i, μ (F i)) ≠ ∞)
    (allowed : ℕ → Set ℕ) (hall : ∀ k, (allowed k).Infinite)
    (c : ℕ → ℕ → ℝ≥0∞) (hc : ∀ k n, 0 < c k n) :
    ∃ a : ℕ → ℕ, (∀ k, a k + 2 ≤ a (k + 1)) ∧
      (∀ k, a (k + 1) ∈ allowed k) ∧
      ∀ B : ℕ → Event, (∀ k, c k (a k) * μ (B k) ≤ μ (band F (a (k + 1)) (a (k + 2)))) →
        (∑' k, μ (B k)) ≠ ∞ := by
  let T (m : ℕ) := ⋃ i ≥ m, F i
  have ht := tendsto_measure_tail (fun i => (isOpen_of_prefix (hF i)).measurableSet) hμ
  have choose_cut (k n : ℕ) :
      ∃ m ≥ n + 2, m ∈ allowed k ∧ μ (T m) < c k n * (2⁻¹ : ℝ≥0∞) ^ k := by
    have he : 0 < c k n * (2⁻¹ : ℝ≥0∞) ^ k :=
      pos_iff_ne_zero.mpr (mul_ne_zero (hc k n).ne'
        (pow_ne_zero k (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top).ne'))
    obtain ⟨b, hb⟩ := eventually_atTop.mp
      ((eventually_ge_atTop (n + 2)).and (ht.eventually (Iio_mem_nhds he)))
    obtain ⟨m, hm, hbm⟩ := (hall k).exists_gt b
    exact ⟨m, (hb m hbm.le).1, hm, (hb m hbm.le).2⟩
  choose step hs hallowed hstep using choose_cut
  let a : ℕ → ℕ := Nat.rec 0 step
  refine ⟨a, fun k => hs k (a k), fun k => hallowed k (a k), ?_⟩
  intro B hB
  apply ne_top_of_le_ne_top (b := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top
  rw [← ENNReal.tsum_geometric_two]
  apply ENNReal.tsum_le_tsum
  intro k
  have hsub : band F (a (k + 1)) (a (k + 2)) ⊆ T (a (k + 1)) := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i, hi.1, hxi⟩
  apply le_of_not_gt
  intro h
  exact (not_le_of_gt (hstep k (a k)))
    (((mul_le_mul_right h.le _).trans (hB k)).trans (measure_mono hsub))

theorem exists_cutoffs {μ : Measure Board} [IsFiniteMeasure μ] (hd : BoundedDeletion μ)
    {F : ℕ → Event} (hF : ∀ i, Supported (Iio i) (F i))
    (hμ : (∑' i, μ (F i)) ≠ ∞) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∑' k, μ (block F a k)) ≠ ∞ := by
  unfold BoundedDeletion at hd
  choose c hc hdel using hd
  obtain ⟨a, hstep, _, ha⟩ := exists_small_bands hF hμ (fun _ => univ)
    (fun _ => infinite_univ) (fun _ n => c n) (fun _ n => hc n)
  have hinc : StrictMono a := strictMono_nat_of_lt_succ fun k => by
    have := hstep k
    omega
  refine ⟨a, hinc, ha (block F a) ?_⟩
  exact fun k => hdel (a k) _ (isOpen_of_prefix (supported_band hF _ _)).measurableSet

end Prognostics.Borel.Sparse
