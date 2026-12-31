import Prognostics.Borel.Basic

/-! ## Measurable ranks on independent tracks

We use nine tracks, in three blocks of three.  This avoids a separate
enumeration of the atoms with one and two exceptional indices.
-/
open MeasureTheory Set Function
noncomputable section
namespace Prognostics.Borel.Compression

abbrev Index := Fin 3 × Fin 3

def enc : (Index × ℕ × ℕ) ≃ ℕ := nonempty_equiv_of_countable.some
def pair : (ℕ × ℕ) ≃ ℕ := nonempty_equiv_of_countable.some

def slot (i : Index) (n : ℕ) : ℕ := enc (i, pair.symm n)
def readTrack (i : Index) : Board → Board := rho (slot i)
def row (m : ℕ) : Board → Board := rho fun n => pair (m,n)

theorem injective_slot (i : Index) : Injective (slot i) := by
  intro a b h
  exact pair.symm.injective (congrArg Prod.snd (enc.injective h))

theorem slots_distinct {i j : Index} (hij : i ≠ j) (n : ℕ) :
    slot j n ∉ range (slot i) := by
  rintro ⟨m, he⟩
  exact hij (congrArg Prod.fst (enc.injective he))

theorem row_track (m : ℕ) (i : Index) (x : Board) :
    row m (readTrack i x) = rho (fun n => enc (i,m,n)) x := by
  funext n
  simp [row, readTrack, rho, slot]

theorem rows_ext {x y : Board} (h : ∀ m, row m x = row m y) : x = y := by
  funext k
  obtain ⟨⟨m,n⟩, rfl⟩ := pair.surjective k
  exact congrFun (h m) n

def hit (C : Event) : Event := ⋃ m : ℕ, row m ⁻¹' C

theorem mem_hit {C : Event} {x : Board} : x ∈ hit C ↔ ∃ m, row m x ∈ C :=
  mem_iUnion

theorem measurable_row (m : ℕ) : Measurable (row m) := measurable_rho _
theorem measurable_readTrack (i : Index) : Measurable (readTrack i) := measurable_rho _
theorem measurable_hit {C : Event} (hC : MeasurableSet C) : MeasurableSet (hit C) :=
  MeasurableSet.iUnion fun m => hC.preimage (measurable_row m)

private theorem find_hit (C : Event) (x : Board) :
    ∃ m, row m x ∈ C ∨ x ∉ hit C := by
  by_cases hx : x ∈ hit C
  · obtain ⟨m, hm⟩ := mem_hit.mp hx
    exact ⟨m, Or.inl hm⟩
  · exact ⟨0, Or.inr hx⟩

open Classical in
def first (C : Event) (x : Board) : ℕ := Nat.find (find_hit C x)

theorem first_mem {C : Event} {x : Board} (hx : x ∈ hit C) :
    row (first C x) x ∈ C := by
  classical
  exact (Nat.find_spec (find_hit C x)).resolve_right (not_not.mpr hx)

theorem measurable_first {C : Event} (hC : MeasurableSet C) : Measurable (first C) := by
  classical
  exact measurable_find (find_hit C) fun m =>
    (hC.preimage (measurable_row m)).union (measurable_hit hC).compl

/-- The largest branch index on a single track up to and including row A. -/
def bound (d : Board → ℕ) (A : ℕ) (x : Board) : ℕ :=
  Finset.univ.sup fun m : Fin (A+1) => d (row m.val x)

theorem le_bound (d : Board → ℕ) (A : ℕ) (x : Board) (m : ℕ) (hm : m ≤ A) :
    d (row m x) ≤ bound d A x :=
  Finset.le_sup (f := fun m : Fin (A+1) => d (row m.val x))
    (Finset.mem_univ (⟨m, Nat.lt_succ_of_le hm⟩ : Fin (A+1)))

theorem measurable_bound {d : Board → ℕ} (hd : Measurable d) (A : ℕ) :
    Measurable (bound d A) := by
  have hm : Measurable (fun x (m : Fin (A+1)) => d (row m.val x)) :=
    measurable_pi_lambda _ fun m => hd.comp (measurable_row _)
  exact (measurable_of_countable (fun f : Fin (A+1) → ℕ => Finset.univ.sup f)).comp hm

def top (v : Index → ℕ) : ℕ := Finset.univ.sup v

theorem le_top (v : Index → ℕ) (i : Index) : v i ≤ top v :=
  Finset.le_sup (f := v) (Finset.mem_univ _)

def high (v : Index → ℕ) (i : Index) : Prop := ∀ j, j ≠ i → v j < v i

theorem high_unique {v : Index → ℕ} {i j : Index}
    (hi : high v i) (hj : high v j) : i = j := by
  by_contra h
  exact lt_asymm (hi j (Ne.symm h)) (hj i h)

theorem top_le_of_not_high {v w : Index → ℕ} {i : Index} (h : ¬ high v i)
    (he : ∀ j, j ≠ i → v j = w j) : top v ≤ top w := by
  apply Finset.sup_le
  intro j _
  by_cases hj : j = i
  · subst j
    by_contra hi
    apply h
    intro k hk
    rw [he k hk]
    exact lt_of_le_of_lt (le_top w k) (lt_of_not_ge hi)
  · rw [he j hj]
    exact le_top w j

theorem top_perm (v : Index → ℕ) (π : Equiv.Perm Index) :
    top (v ∘ π) = top v := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => le_top v (π i)
  · apply Finset.sup_le
    intro i _
    obtain ⟨j, rfl⟩ := π.surjective i
    exact le_top (v ∘ π) j

theorem high_perm (v : Index → ℕ) (π : Equiv.Perm Index) (i : Index) :
    high (v ∘ π) i ↔ high v (π i) := by
  constructor
  · intro h j hj
    obtain ⟨k, rfl⟩ := π.surjective j
    exact h k (fun e => hj (congrArg π e))
  · intro h j hj
    exact h (π j) (fun e => hj (π.injective e))

def ranks (C : Event) (x : Board) (i : Index) := first C (readTrack i x)
def branches (C : Event) (d : Board → ℕ) (x : Board) (i : Index) :=
  bound d (top (ranks C x)) (readTrack i x)
def good (C : Event) : Event := ⋂ i : Index, readTrack i ⁻¹' hit C
def rare (C : Event) (d : Board → ℕ) (i : Index) : Event :=
  good C ∩ {x | high (ranks C x) i ∨ high (branches C d x) i}

theorem mem_good {C : Event} {x : Board} :
    x ∈ good C ↔ ∀ i : Index, readTrack i x ∈ hit C :=
  mem_iInter

theorem measurable_good {C : Event} (hC : MeasurableSet C) : MeasurableSet (good C) :=
  MeasurableSet.iInter fun i => (measurable_hit hC).preimage (measurable_readTrack i)

theorem measurable_ranks {C : Event} (hC : MeasurableSet C) : Measurable (ranks C) :=
  measurable_pi_lambda _ fun i => (measurable_first hC).comp (measurable_readTrack i)

theorem measurable_branches {C : Event} (hC : MeasurableSet C)
    {d : Board → ℕ} (hd : Measurable d) : Measurable (branches C d) := by
  have ht : Measurable fun x => top (ranks C x) :=
    (measurable_of_countable top).comp (measurable_ranks hC)
  apply measurable_pi_lambda
  intro i
  let P : ℕ → Board → Prop := fun n x => n = top (ranks C x)
  have hp : ∀ x, ∃ n, P n x := fun x => ⟨_, rfl⟩
  classical
  have h := Measurable.find (f := fun n x => bound d n (readTrack i x)) (p := P)
    (fun n => (measurable_bound hd n).comp (measurable_readTrack i))
    (fun n => measurableSet_eq_fun measurable_const ht) hp
  have he : ∀ x, Nat.find (hp x) = top (ranks C x) := fun x => Nat.find_spec (hp x)
  simpa only [he] using h

theorem measurable_rare {C : Event} (hC : MeasurableSet C)
    {d : Board → ℕ} (hd : Measurable d) (i : Index) : MeasurableSet (rare C d i) := by
  have hh : MeasurableSet {v : Index → ℕ | high v i} :=
    (Set.to_countable _).measurableSet
  exact (measurable_good hC).inter ((hh.preimage (measurable_ranks hC)).union
    (hh.preimage (measurable_branches hC hd)))

theorem no_three {C : Event} {d : Board → ℕ} {i j k : Index}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {x : Board}
    (hi : x ∈ rare C d i) (hj : x ∈ rare C d j) (hk : x ∈ rare C d k) : False := by
  rcases hi.2 with hi | hi <;> rcases hj.2 with hj | hj
  · exact hij (high_unique hi hj)
  · exact hk.2.elim (fun h => hik (high_unique hi h)) (fun h => hjk (high_unique hj h))
  · exact hk.2.elim (fun h => hjk (high_unique hj h)) (fun h => hik (high_unique hi h))
  · exact hij (high_unique hi hj)

/-- Ambient coordinate permutations realizing the symmetry of the nine tracks. -/
def permTracks (π : Equiv.Perm Index) : Equiv.Perm ℕ :=
  enc.symm.trans ((Equiv.prodCongr π (Equiv.refl (ℕ × ℕ))).trans enc)

theorem readTrack_perm (π : Equiv.Perm Index) (x : Board) (i : Index) :
    readTrack i (rho (permTracks π) x) = readTrack (π i) x := by
  funext n
  simp [readTrack, rho, slot, permTracks]

theorem perm_rare (C : Event) (d : Board → ℕ) (π : Equiv.Perm Index) (i : Index) :
    rho (permTracks π) ⁻¹' rare C d i = rare C d (π i) := by
  ext x
  have hG : rho (permTracks π) x ∈ good C ↔ x ∈ good C := by
    rw [mem_good, mem_good]
    simp only [readTrack_perm]
    constructor
    · intro h i
      obtain ⟨j, rfl⟩ := π.surjective i
      exact h j
    · exact fun h i => h (π i)
  have hr : ranks C (rho (permTracks π) x) = ranks C x ∘ π := by
    funext j
    simp [ranks, readTrack_perm]
  have hb : branches C d (rho (permTracks π) x) = branches C d x ∘ π := by
    funext j
    simp only [branches, hr, top_perm, readTrack_perm, Function.comp_apply]
  simp only [mem_preimage, rare, mem_inter_iff, mem_setOf_eq, hG, hr, hb, high_perm]

end Prognostics.Borel.Compression
