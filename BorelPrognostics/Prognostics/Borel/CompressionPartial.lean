import Prognostics.Borel.CompressionQuota
import Prognostics.Borel.RepresentationOrbitMeasure

/-! ## Extending a partial allocation without collisions -/
open MeasureTheory Set Function Classical
noncomputable section
namespace Prognostics.Borel.OrbitQuota

variable {A : Event} (q : OrbitQuota A)

theorem measurable_group {B : Event} (hB : MeasurableSet B) (i : ℕ) :
    MeasurableSet (q.group B i) :=
  hB.inter (measurableSet_eq_fun q.measurable_label measurable_const)

theorem measurable_eligible (hA : MeasurableSet A) (n i : ℕ) :
    MeasurableSet (q.eligible n i) := by
  have hcast : Measurable (fun j : ℕ => (j : ℝ)) := measurable_of_countable _
  exact measurableSet_le
    (measurable_const.mul (hcast.comp (measurable_orbitLevel_count (q.measurable_group hA i) n)))
    ((q.measurable_share i).mul (hcast.comp (measurable_orbitLevel_count hA n)))

theorem measurable_served (hA : MeasurableSet A) (n : ℕ) :
    MeasurableSet (q.served n) := by
  have h : q.served n = ⋃ i : ℕ, q.group A i ∩ ⋃ m < n, q.eligible m i := by
    ext x
    simp only [served, mem_setOf_eq, mem_iUnion, mem_inter_iff, group]
    constructor
    · exact fun ⟨hx,m,hm,he⟩ => ⟨q.label x, ⟨hx, rfl⟩, m, hm, he⟩
    · rintro ⟨i, ⟨hx, rfl⟩, m, hm, he⟩
      exact ⟨hx, m, hm, he⟩
  rw [h]
  exact MeasurableSet.iUnion fun i => (q.measurable_group hA i).inter
    (MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => q.measurable_eligible hA m i)

def demands (S : Event) : Set (Board × Bool) := S ×ˢ univ
theorem measurable_demands {S : Event} (hS : MeasurableSet S) :
    MeasurableSet (demands S) := hS.prod MeasurableSet.univ

structure Partial (n : ℕ) where
  f : Board × Bool → Board
  measurable : Measurable f
  inj : InjOn f (demands (q.served n))
  target : ∀ x ∈ q.served n, ∀ b, f (x,b) ∈ A ∧ f (x,b) ∈ orbitLevel n x

namespace Partial
variable {q} {n : ℕ} (a : q.Partial n)

def occupied : Event := a.f '' demands (q.served n)

theorem measurable_occupied (hA : MeasurableSet A) : MeasurableSet a.occupied := by
  let P (σ : OrbitPerm) (b : Bool) (y : Board) := (rho σ.val y, b)
  have h : a.occupied = ⋃ σ : OrbitPerm, ⋃ b : Bool,
      P σ b ⁻¹' demands (q.served n) ∩ {y | a.f (P σ b y) = y} := by
    ext y
    simp only [occupied, mem_image, mem_iUnion, mem_inter_iff, mem_preimage, mem_setOf_eq]
    constructor
    · rintro ⟨⟨x,b⟩, hx, rfl⟩
      obtain ⟨σ, hσ⟩ := mem_orbitLevel_orbit (mem_orbitLevel_symm (a.target x hx.1 b).2)
      have hp : P σ b (a.f (x,b)) = (x,b) := Prod.ext hσ.symm rfl
      exact ⟨σ, b, hp.symm ▸ hx, congrArg a.f hp⟩
    · rintro ⟨σ,b,hx,he⟩
      exact ⟨P σ b y, hx, he⟩
  rw [h]
  refine MeasurableSet.iUnion fun σ => MeasurableSet.iUnion fun b => ?_
  have hp : Measurable (P σ b) := (measurable_rho σ.val).prodMk measurable_const
  exact ((measurable_demands (q.measurable_served hA n)).preimage hp).inter
    (measurableSet_eq_fun (a.measurable.comp hp) measurable_id)

theorem occupied_count (x : Board) :
    count (orbitLevel n x) (A ∩ a.occupied) ≤ 2 * count (orbitLevel n x) (q.served n) := by
  let U := orbitLevel n x
  let V := U.filter (· ∈ q.served n)
  have hs : U.filter (· ∈ A ∩ a.occupied) ⊆
      (V ×ˢ (Finset.univ : Finset Bool)).image a.f := by
    intro y hy
    obtain ⟨hy, _, ⟨z,b⟩, hz, rfl⟩ := Finset.mem_filter.mp hy
    have hu : z ∈ U :=
      mem_orbitLevel_trans hy (mem_orbitLevel_symm (a.target z hz.1 b).2)
    exact Finset.mem_image.mpr ⟨(z,b), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hu,hz.1⟩, Finset.mem_univ _⟩, rfl⟩
  have h := (Finset.card_le_card hs).trans Finset.card_image_le
  simpa only [count, Finset.card_product, Finset.card_univ, Fintype.card_bool,
    Nat.mul_comm, U, V, mem_inter_iff] using h

private theorem count_split (U : Finset Board) (S T : Event) :
    count U (S ∩ T) + count U (S \ T) = count U S := by
  simpa only [count, Finset.filter_filter, mem_inter_iff, mem_diff] using
    Finset.card_filter_add_card_filter_not (s := U.filter (· ∈ S)) (· ∈ T)

/-- Earlier images cannot enter the class from outside, since they were
made at strictly smaller levels. The quota bound thus leaves enough room
for all requests that became eligible at level n. -/
theorem spare (x : Board) :
    2 * count (orbitLevel n x) (q.served (n+1) \ q.served n) ≤
      count (orbitLevel n x) (A \ a.occupied) := by
  have hc := q.capacity n x
  have ho := a.occupied_count x
  have ht := count_split (orbitLevel n x) A a.occupied
  have hs := count_split (orbitLevel n x) (q.served (n+1)) (q.served n)
  rw [inter_eq_self_of_subset_right (q.served_mono (Nat.le_succ n))] at hs
  omega

end Partial
end Prognostics.Borel.OrbitQuota
