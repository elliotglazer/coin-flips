import Prognostics.Borel.CompressionRanks
import Prognostics.Borel.CompressionOrbit
import Prognostics.Borel.Calculus

/-! ## Finite equidecompositions in the compression proof -/
open MeasureTheory Set Function
noncomputable section
namespace Prognostics.Borel.Compression

variable {r : Ranking}

/-- A piecewise coordinate permutation with finitely many Borel branches
can be compared with any event containing the image. -/
theorem compare_pieces (hr : SectionOrder r) {ι : Type*} [Fintype ι]
    {S T : Event} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (f : Board → Board) (hf : InjOn f S) (ht : MapsTo f S T)
    (π : ι → Equiv.Perm ℕ) (idx : Board → ι)
    (hm : ∀ k, MeasurableSet {x | idx x = k})
    (he : ∀ x ∈ S, f x = rho (π (idx x)) x) : r S T := by
  let A : ι → Event := fun k => S ∩ {x | idx x = k}
  let B : ι → Event := fun k => rho (π k).symm ⁻¹' A k
  have ha : ∀ k, MeasurableSet (A k) := fun k => hS.inter (hm k)
  have hb : ∀ k, MeasurableSet (B k) := fun k => (ha k).preimage (measurable_rho _)
  have hinv : ∀ k x, x ∈ B k → f (rho (π k).symm x) = x := by
    intro k x hx
    have hi : idx (rho (π k).symm x) = k := hx.2
    rw [he _ hx.1, hi]
    funext n
    exact congrArg x ((π k).symm_apply_apply n)
  have da : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint A := by
    intro j _ k _ hjk
    refine Set.disjoint_left.mpr fun x hj hk => ?_
    exact hjk ((show idx x = j from hj.2).symm.trans hk.2)
  have db : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint B := by
    intro j _ k _ hjk
    refine Set.disjoint_left.mpr fun x hj hk => ?_
    have hx := hf hj.1 hk.1 ((hinv j x hj).trans (hinv k x hk).symm)
    exact hjk ((show idx (rho (π j).symm x) = j from hj.2).symm.trans
      ((congrArg idx hx).trans hk.2))
  have h := (hr.equidecompose Finset.univ A (fun k => (π k).symm)
    (fun k _ => ha k) da db).1
  have hA : (⋃ k ∈ Finset.univ, A k) = S := by
    ext x
    simp [A]
  rw [hA] at h
  have hB : (⋃ k ∈ Finset.univ, B k) ⊆ T := by
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    obtain ⟨_, h'⟩ := mem_iUnion.mp hk
    exact hinv k x h' ▸ ht h'.1
  have hU := Finset.univ.measurableSet_biUnion (fun k _ => hb k)
  exact hr.trans hS hU hT h (hr.mono hU hT hB)

/-- Apply the given injection to the first A+1 rows. -/
def push (f : OrbitInjection) (A : ℕ) (x : Board) (n : ℕ) : Bool :=
  let u := pair.symm n
  if u.1 ≤ A then f.toFun (row u.1 x) u.2 else x n

theorem row_push {f : OrbitInjection} {A m : ℕ} {x : Board} :
    row m (push f A x) = if m ≤ A then f.toFun (row m x) else row m x := by
  funext n
  by_cases hm : m ≤ A <;> simp [row, push, rho, hm]

theorem injective_push (f : OrbitInjection) (A : ℕ) : Injective (push f A) := by
  intro x y h
  apply rows_ext
  intro m
  have he := congrArg (row m) h
  by_cases hm : m ≤ A
  · apply f.injective
    simpa only [row_push, if_pos hm] using he
  · simpa only [row_push, if_neg hm] using he

theorem late_push {f : OrbitInjection} {A m : ℕ} {x : Board} (hm : m ≤ A) :
    row m (push f A x) ∉ f.defect := by
  rw [row_push, if_pos hm]
  exact fun h => h (mem_range_self _)

abbrev Tuple (A B : ℕ) := Fin (A+1) → Fin (B+1)

def permRow {A B : ℕ} (γ : ℕ → Equiv.Perm ℕ) (t : Tuple A B) (m : ℕ) :
    Equiv.Perm ℕ :=
  if hm : m < A+1 then γ (t ⟨m,hm⟩).val else Equiv.refl ℕ

def permTuple {A B : ℕ} (γ : ℕ → Equiv.Perm ℕ) (t : Tuple A B) : Equiv.Perm ℕ :=
  let π : Equiv.Perm (ℕ × ℕ) := {
    toFun := fun z => (z.1, permRow γ t z.1 z.2)
    invFun := fun z => (z.1, (permRow γ t z.1).symm z.2)
    left_inv := fun z => by simp
    right_inv := fun z => by simp }
  pair.symm.trans (π.trans pair)

theorem row_permTuple {A B : ℕ} (γ : ℕ → Equiv.Perm ℕ) (t : Tuple A B)
    (m : ℕ) (x : Board) :
    row m (rho (permTuple γ t) x) = rho (permRow γ t m) (row m x) := by
  funext n
  simp [row, rho, permTuple]

def tuple (A B : ℕ) (d : Board → ℕ) (x : Board) : Tuple A B :=
  fun m => ⟨d (row m.val x) % (B+1), Nat.mod_lt _ (Nat.succ_pos B)⟩

theorem measurable_tuple (A B : ℕ) {d : Board → ℕ} (hd : Measurable d) :
    Measurable (tuple A B d) := by
  apply measurable_pi_lambda
  intro m
  exact (measurable_of_countable (fun n : ℕ =>
    (⟨n % (B+1), Nat.mod_lt _ (Nat.succ_pos B)⟩ : Fin (B+1)))).comp
      (hd.comp (measurable_row m.val))

theorem compare_push (hr : SectionOrder r) {S T : Event}
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (f : OrbitInjection) (A B : ℕ) {d : Board → ℕ} (hd : Measurable d)
    (γ : ℕ → Equiv.Perm ℕ) (hf : ∀ x, f.toFun x = rho (γ (d x)) x)
    (hbd : ∀ x ∈ S, bound d A x ≤ B) (ht : MapsTo (push f A) S T) : r S T := by
  refine compare_pieces hr hS hT (push f A) (injective_push f A).injOn ht
    (permTuple (A := A) (B := B) γ) (tuple A B d)
    (fun k => measurableSet_eq_fun (measurable_tuple A B hd) measurable_const) ?_
  intro x hx
  apply rows_ext
  intro m
  rw [row_push, row_permTuple]
  by_cases hm : m ≤ A
  · have hb : d (row m x) < B+1 :=
      Nat.lt_succ_of_le ((le_bound d A x m hm).trans (hbd x hx))
    rw [if_pos hm, hf]
    simp only [permRow, dif_pos (Nat.lt_succ_of_le hm), tuple, Nat.mod_eq_of_lt hb]
  · rw [if_neg hm]
    have hm' : ¬m < A+1 := mt Nat.le_of_lt_succ hm
    simp [permRow, hm', rho]

end Prognostics.Borel.Compression
