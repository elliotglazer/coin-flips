import Prognostics.Borel.RepresentationOrbit

/-! ## Matching by invariant quotas on increasing finite orbits

Each point requests two distinct targets in its own orbit. Requests have
natural-number labels. A label may be served at level n if its requests
in that class fit its allotted fraction of the available population.

At larger levels the earlier allocations are still internal to each
larger class. For a label that is currently over its quota, the bound
for requests already served is inherited by summing over subclasses.
Consequently all labels eligible at the current level can be served
simultaneously, using previously unclaimed targets.
-/
open MeasureTheory Set Function Classical
noncomputable section
namespace Prognostics.Borel

/-- A measurable, orbit-invariant system of budgets for twice as many
requests as points in A. The budgets depend on the orbit. -/
structure OrbitQuota (A : Event) where
  label : Board → ℕ
  share : ℕ → Board → ℝ
  measurable_label : Measurable label
  measurable_share : ∀ i, Measurable (share i)
  share_nonneg : ∀ i x, 0 ≤ share i x
  invariant : ∀ i (σ : OrbitPerm) x, share i (rho σ.val x) = share i x
  budget : ∀ x (s : Finset ℕ), ∑ i ∈ s, share i x ≤ 1
  available : ∀ x ∈ A, ∃ n,
    2 * (((orbitLevel n x).filter (fun y => y ∈ A ∧ label y = label x)).card : ℝ)
      ≤ share (label x) x * (((orbitLevel n x).filter (· ∈ A)).card : ℝ)

namespace OrbitQuota
variable {A : Event} (q : OrbitQuota A)

def count (U : Finset Board) (S : Event) := (U.filter (· ∈ S)).card

def group (S : Event) (i : ℕ) : Event := S ∩ {x | q.label x = i}

def eligible (n i : ℕ) : Event :=
  {x | 2 * (count (orbitLevel n x) (q.group A i) : ℝ) ≤
    q.share i x * (count (orbitLevel n x) A : ℝ)}

def served (n : ℕ) : Event := {x | x ∈ A ∧ ∃ m < n, x ∈ q.eligible m (q.label x)}

theorem served_subset (n : ℕ) : q.served n ⊆ A := fun _ hx => hx.1

theorem served_mono : Monotone q.served := by
  rintro n m hn x ⟨hx, k, hk, he⟩
  exact ⟨hx, k, hk.trans_le hn, he⟩

theorem served_zero : q.served 0 = ∅ := by
  ext x
  simp [served]

theorem served_cover {x : Board} (hx : x ∈ A) : ∃ n, x ∈ q.served n := by
  obtain ⟨n, hn⟩ := q.available x hx
  refine ⟨n+1, hx, n, Nat.lt_succ_self _, ?_⟩
  simpa only [eligible, mem_setOf_eq, count, group, mem_inter_iff] using hn

theorem invariant_level {n : ℕ} {x y : Board} (hy : y ∈ orbitLevel n x) (i : ℕ) :
    q.share i y = q.share i x := by
  obtain ⟨σ, rfl⟩ := mem_orbitLevel_orbit hy
  exact q.invariant i σ x

theorem eligible_level {n i : ℕ} {x y : Board} (hy : y ∈ orbitLevel n x) :
    y ∈ q.eligible n i ↔ x ∈ q.eligible n i := by
  simp only [eligible, mem_setOf_eq, q.invariant_level hy, orbitLevel_eq hy]

theorem count_le {U : Finset Board} {S T : Event} (h : ∀ x ∈ U, x ∈ S → x ∈ T) :
    count U S ≤ count U T := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hu, hs⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hu, h x hu hs⟩

/-- Sum over the smaller level classes partitioning a larger one. -/
private theorem partition_count (x : Board) {m n : ℕ} (hmn : m ≤ n) (S : Event) :
    (count (orbitLevel n x) S : ℝ) =
      ∑ V ∈ (orbitLevel n x).image (orbitLevel m), (count V S : ℝ) := by
  let U := orbitLevel n x
  have hh : ((U.filter (· ∈ S) : Finset Board) : Set Board).MapsTo (orbitLevel m)
      (U.image (orbitLevel m)) :=
    fun _ hy => Finset.mem_image_of_mem _ (Finset.mem_filter.mp hy).1
  unfold count
  rw [Finset.card_eq_sum_card_fiberwise hh, Nat.cast_sum]
  refine Finset.sum_congr rfl ?_
  intro V hV
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hV
  have he : (U.filter (· ∈ S)).filter (fun z => orbitLevel m z = orbitLevel m y) =
      (orbitLevel m y).filter (· ∈ S) := by
    ext z
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨_, hs⟩, he⟩
      exact ⟨orbitLevel_eq_iff.mp he.symm, hs⟩
    · rintro ⟨hz, hs⟩
      exact ⟨⟨mem_orbitLevel_trans hy (orbitLevel_mono y hmn hz), hs⟩,
        (orbitLevel_eq hz).symm⟩
  rw [he]

private theorem label_count (U : Finset Board) (S : Event) :
    (count U S : ℝ) = ∑ i ∈ (U.filter (· ∈ S)).image q.label,
      (count U (q.group S i) : ℝ) := by
  unfold count
  rw [Finset.card_eq_sum_card_image q.label (U.filter (· ∈ S)), Nat.cast_sum]
  simp only [Finset.filter_filter, group, mem_inter_iff, mem_setOf_eq]

def fits (i : ℕ) (x : Board) (U : Finset Board) (B : Event) : Prop :=
  2 * (count U (q.group B i) : ℝ) ≤ q.share i x * (count U A : ℝ)

private theorem fits_larger {i m n : ℕ} {B : Event} (hmn : m ≤ n)
    (h : ∀ y, q.fits i y (orbitLevel m y) B) (x : Board) :
    q.fits i x (orbitLevel n x) B := by
  unfold fits
  rw [partition_count x hmn (q.group B i), partition_count x hmn A,
    Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro V hv
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
  rw [← q.invariant_level hy i]
  exact h y

private theorem fits_step {i n : ℕ} {x : Board}
    (hp : q.fits i x (orbitLevel n x) (q.served n)) :
    q.fits i x (orbitLevel n x) (q.served (n+1)) := by
  by_cases he : x ∈ q.eligible n i
  · apply le_trans _ (show q.fits i x (orbitLevel n x) A from he)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Nat.cast_le.mpr (count_le fun _ _ hy => ⟨hy.1.1, hy.2⟩)
  · apply le_trans _ hp
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine Nat.cast_le.mpr (count_le ?_)
    rintro y hy ⟨⟨hA,m,hm,hg⟩, hl⟩
    refine ⟨⟨hA,m,?_,hg⟩,hl⟩
    by_contra h
    have hmn : m = n := by omega
    subst m
    change q.label y = i at hl
    rw [hl] at hg
    exact he ((q.eligible_level hy).mp hg)

private theorem fits_served (i n : ℕ) (x : Board) :
    q.fits i x (orbitLevel n x) (q.served n) := by
  induction n generalizing x with
  | zero =>
    unfold fits
    rw [q.served_zero]
    have hz : count (orbitLevel 0 x) (q.group ∅ i) = 0 := by simp [count, group]
    rw [hz, Nat.cast_zero, mul_zero]
    exact mul_nonneg (q.share_nonneg i x) (Nat.cast_nonneg _)
  | succ n ih =>
    exact q.fits_larger (Nat.le_succ n) (fun y => q.fits_step (ih y)) x

/-- The total demand of all old and new requests in a level class fits
in the available population of that class. -/
theorem capacity (n : ℕ) (x : Board) :
    2 * count (orbitLevel n x) (q.served (n+1)) ≤ count (orbitLevel n x) A := by
  let U := orbitLevel n x
  let s := (U.filter (· ∈ q.served (n+1))).image q.label
  have ha : 2 * (count U (q.served (n+1)) : ℝ) ≤ (count U A : ℝ) := by
    rw [q.label_count, Finset.mul_sum]
    calc
      _ ≤ ∑ i ∈ s, q.share i x * (count U A : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        exact q.fits_step (q.fits_served i n x)
      _ = (∑ i ∈ s, q.share i x) * (count U A : ℝ) := (Finset.sum_mul ..).symm
      _ ≤ (count U A : ℝ) := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (q.budget x s) (Nat.cast_nonneg (α := ℝ) (count U A))
  exact_mod_cast ha

end OrbitQuota
end Prognostics.Borel
