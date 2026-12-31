import Prognostics.Borel.SparseBlocks
import Prognostics.Borel.LawProduct
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Preorder.Finite
import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated

/-!
# Splitting overlapping blocks into sparse families

The kth event occupies only intervals k and k + 1 of a strictly increasing
partition. A step of q ≥ 3 leaves at least one unused interval after each
selected block. Thus a split into three families already suffices, and the
four-family construction is the special case q = 4.
-/

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable section
namespace Prognostics.Borel.Sparse

variable {q : ℕ}

/-- The limsup of the events whose indices are congruent to r modulo q. -/
def hits (B : ℕ → Event) (r : Fin q) : Event :=
  limsup (fun j => B (q * j + r.val)) atTop

/-- All coordinates potentially examined by the blocks of residue r. -/
def coords (a : ℕ → ℕ) (r : Fin q) : Set ℕ :=
  ⋃ j, Ico (a (q * j + r.val)) (a (q * j + r.val + 2))

theorem hits_subset_limsup (B : ℕ → Event) (r : Fin q) :
    hits B r ⊆ limsup B atTop := by
  intro x hx
  unfold hits at hx
  rw [mem_limsup_iff_frequently_mem, frequently_atTop] at hx ⊢
  intro m
  obtain ⟨j, hj, h⟩ := hx m
  have hq : 0 < q := (Nat.zero_le r.val).trans_lt r.isLt
  exact ⟨q * j + r.val, hj.trans ((Nat.le_mul_of_pos_left j hq).trans
    (Nat.le_add_right _ _)), h⟩

theorem limsup_subset_iUnion_hits (B : ℕ → Event) (hq : 0 < q) :
    limsup B atTop ⊆ ⋃ r : Fin q, hits B r := by
  intro x hx
  rw [mem_limsup_iff_frequently_mem] at hx
  have hf : ∃ᶠ k : ℕ in atTop, ∃ r : Fin q, x ∈ B (q * (k / q) + r.val) := by
    apply hx.mono
    intro k hk
    refine ⟨⟨k % q, Nat.mod_lt k hq⟩, ?_⟩
    change x ∈ B (q * (k / q) + k % q)
    rwa [Nat.div_add_mod]
  obtain ⟨r, hr⟩ := frequently_exists.mp hf
  refine mem_iUnion.mpr ⟨r, ?_⟩
  rw [hits, mem_limsup_iff_frequently_mem, frequently_atTop]
  intro m
  obtain ⟨k, hk, h⟩ := frequently_atTop.mp hr (m * q)
  exact ⟨k / q, (Nat.le_div_iff_mul_le hq).mpr hk, h⟩

theorem infinite_coords {a : ℕ → ℕ} (ha : StrictMono a) (r : Fin q) :
    (coords a r).Infinite := by
  refine Set.infinite_of_forall_exists_gt fun m => ?_
  have hq : 0 < q := (Nat.zero_le r.val).trans_lt r.isLt
  have hm := Nat.le_mul_of_pos_left (m + 1) hq
  refine ⟨a (q * (m + 1) + r.val), mem_iUnion.mpr ⟨m + 1, le_rfl, ha (by omega)⟩, ?_⟩
  refine lt_of_lt_of_le ?_ (ha.id_le _)
  simp only [id_eq]
  omega

theorem gap {a : ℕ → ℕ} (ha : StrictMono a) (r : Fin q) (hq : 2 < q) (m : ℕ) :
    a (q * m + r.val + 2) ∉ coords a r := by
  intro hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  have h₁ := ha.le_iff_le.mp hj.1
  have h₂ := ha.lt_iff_lt.mp hj.2
  rcases le_or_gt j m with h | h
  · have := Nat.mul_le_mul_left q h
    omega
  · have := Nat.mul_le_mul_left q (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at this
    omega

theorem infinite_compl_coords {a : ℕ → ℕ} (ha : StrictMono a) (r : Fin q) (hq : 2 < q) :
    (coords a r)ᶜ.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun m => ?_
  have hm := Nat.le_mul_of_pos_left m (show 0 < q by omega)
  refine ⟨a (q * m + r.val + 2), gap ha r hq m, ?_⟩
  refine lt_of_lt_of_le ?_ (ha.id_le _)
  simp only [id_eq]
  omega

theorem supported_hits {a : ℕ → ℕ} {B : ℕ → Event}
    (hB : ∀ k, Supported (Ico (a k) (a (k + 2))) (B k)) (r : Fin q) :
    Supported (coords a r) (hits B r) := by
  intro x y hxy
  simp only [hits, mem_limsup_iff_frequently_mem, frequently_atTop]
  refine forall_congr' fun m => exists_congr fun j => and_congr_right fun _ => hB _ ?_
  exact fun i hi => hxy (mem_iUnion.mpr ⟨j, hi⟩)

/-- Every outer regular finite measure with bounded prefix deletion admits sparse
null covers. This applies to arbitrary null sets, including nonmeasurable ones. -/
theorem cover_of_boundedDeletion {μ : Measure Board} [IsFiniteMeasure μ]
    [Measure.OuterRegular μ] (hd : BoundedDeletion μ) {N : Event} (hN : μ N = 0)
    (hq : 2 < q) :
    ∃ (M : Fin q → Event) (s : Fin q → Set ℕ), (N ⊆ ⋃ i, M i) ∧
      ∀ i, MeasurableSet (M i) ∧ μ (M i) = 0 ∧ (s i).Infinite ∧
        ((s i)ᶜ).Infinite ∧ Supported (s i) (M i) := by
  obtain ⟨F, hF, hμ, hcov⟩ := summable_prefix_cover hN
  obtain ⟨a, ha, hsum⟩ := exists_cutoffs hd hF hμ
  have hlim := measure_limsup_atTop_eq_zero hsum
  refine ⟨hits (block F a), coords a, ?_, fun r => ?_⟩
  · exact hcov.trans ((limsup_subset_block ha).trans (limsup_subset_iUnion_hits _ (by omega)))
  · refine ⟨?_, measure_mono_null (hits_subset_limsup _ r) hlim, infinite_coords ha r,
      infinite_compl_coords ha r hq, supported_hits (supported_block hF a) r⟩
    unfold hits
    exact MeasurableSet.measurableSet_limsup fun _ => measurableSet_block hF _ _

end Prognostics.Borel.Sparse

namespace Prognostics.Borel

open Sparse

/-- The precise product-probability estimate for deleting an initial segment. -/
theorem bern_erasePrefix (p : Bias) (n : ℕ) {E : Event} (hE : MeasurableSet E) :
    min (ENNReal.ofReal p.val) (ENNReal.ofReal (1 - p.val)) ^ n *
      bern p (erasePrefix n E) ≤ bern p E := by
  refine measure_erasePrefix (bern_wordEvent_lower p) ?_ hE
  intro A B hA hB hsA hsB
  exact bern_inter p hA hB hsA hsB (disjoint_left.mpr fun i hi hj =>
    not_lt_of_ge (show n ≤ i from hj) (show i < n from hi))

theorem bern_boundedDeletion {p : Bias} (hp : 0 < p.val) (hp' : p.val < 1) :
    BoundedDeletion (bern p) := by
  intro n
  have hc : 0 < min (ENNReal.ofReal p.val) (ENNReal.ofReal (1 - p.val)) :=
    lt_min (ENNReal.ofReal_pos.mpr hp) (ENNReal.ofReal_pos.mpr (sub_pos.mpr hp'))
  exact ⟨_, pos_iff_ne_zero.mpr (pow_ne_zero n hc.ne'), fun _ hE => bern_erasePrefix p n hE⟩

/-- At any interior bias three sparse Borel null sets suffice. The construction
also gives any prescribed finite number of pieces greater than three. -/
theorem sparse_cover_fin {p : Bias} (hp : 0 < p.val) (hp' : p.val < 1)
    {N : Event} (hN : bern p N = 0) {q : ℕ} (hq : 2 < q) :
    ∃ (M : Fin q → Event) (s : Fin q → Set ℕ), (N ⊆ ⋃ i, M i) ∧
      ∀ i, MeasurableSet (M i) ∧ bern p (M i) = 0 ∧ (s i).Infinite ∧
        (s i)ᶜ.Infinite ∧ Supported (s i) (M i) :=
  cover_of_boundedDeletion (bern_boundedDeletion hp hp') hN hq

/-- The four-piece sparse-cover lemma, with no measurability requirement on N. -/
theorem sparse_cover {p : Bias} (hp : 0 < p.val) (hp' : p.val < 1)
    {N : Event} (hN : bern p N = 0) :
    ∃ (M : Fin 4 → Event) (s : Fin 4 → Set ℕ), (N ⊆ ⋃ i, M i) ∧
      ∀ i, MeasurableSet (M i) ∧ bern p (M i) = 0 ∧ (s i).Infinite ∧
        (s i)ᶜ.Infinite ∧ Supported (s i) (M i) :=
  sparse_cover_fin hp hp' hN (by decide)

end Prognostics.Borel
