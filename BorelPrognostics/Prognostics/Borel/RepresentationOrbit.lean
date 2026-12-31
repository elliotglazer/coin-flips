import Prognostics.Borel.CompressionOrbit

/-!
# The finite prefix filtration of the permutation action

The `n`th class consists of all boards obtained by permuting coordinates
below `n`. These finite equivalence relations increase to the entire orbit
relation. The finite family of changes of coordinates at each level is
chosen independently of the board.
-/

open Set Function Classical
noncomputable section
namespace Prognostics.Borel

private def prefixCode (n : ℕ)
    (σ : {σ : OrbitPerm // ∀ i ≥ n, σ.val i = i}) : Fin n → Fin n :=
  fun i => ⟨σ.val.val i, by
    by_contra! hi
    have h := σ.val.val.injective (σ.property _ hi)
    exact (not_le_of_gt i.isLt) (h ▸ hi)⟩

private theorem prefixCode_injective (n : ℕ) : Injective (prefixCode n) := by
  intro σ τ h
  apply Subtype.ext
  apply Subtype.ext
  ext i
  rcases lt_or_ge i n with hi | hi
  · exact congrArg Fin.val (congrFun h ⟨i, hi⟩)
  · exact (σ.property i hi).trans (τ.property i hi).symm

private theorem finite_prefixPerms (n : ℕ) :
    {σ : OrbitPerm | ∀ i ≥ n, σ.val i = i}.Finite :=
  Finite.of_injective (prefixCode n) (prefixCode_injective n)

/-- The finite orbit under coordinate permutations fixing every index at
least `n`. Duplicates arising from the stabilizer are removed. -/
def orbitLevel (n : ℕ) (x : Board) : Finset Board :=
  (finite_prefixPerms n).toFinset.image (fun σ => rho σ.val x)

theorem orbitLevel_image (n : ℕ) :
    ∃ s : Finset OrbitPerm, ∀ x : Board, orbitLevel n x = s.image (fun σ => rho σ.val x) :=
  ⟨(finite_prefixPerms n).toFinset, fun _ => rfl⟩

theorem mem_orbitLevel {n : ℕ} {x y : Board} :
    y ∈ orbitLevel n x ↔ ∃ σ : OrbitPerm, (∀ i ≥ n, σ.val i = i) ∧ y = rho σ.val x := by
  simp only [orbitLevel, Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  exact exists_congr fun _ => and_congr Iff.rfl eq_comm

theorem mem_orbitLevel_self (n : ℕ) (x : Board) : x ∈ orbitLevel n x :=
  mem_orbitLevel.mpr ⟨OrbitPerm.ident, fun _ _ => rfl, rfl⟩

theorem orbitLevel_nonempty (n : ℕ) (x : Board) : (orbitLevel n x).Nonempty :=
  ⟨x, mem_orbitLevel_self n x⟩

theorem orbitLevel_card_pos (n : ℕ) (x : Board) : 0 < (orbitLevel n x).card :=
  Finset.card_pos.mpr (orbitLevel_nonempty n x)

theorem mem_orbitLevel_symm {n : ℕ} {x y : Board} (h : y ∈ orbitLevel n x) :
    x ∈ orbitLevel n y := by
  obtain ⟨σ, hσ, rfl⟩ := mem_orbitLevel.mp h
  refine mem_orbitLevel.mpr ⟨σ.inv, fun i hi => σ.val.symm_apply_eq.mpr (hσ i hi).symm, ?_⟩
  exact funext fun i => congrArg x (σ.val.apply_symm_apply i).symm

theorem mem_orbitLevel_trans {n : ℕ} {x y z : Board} (h : y ∈ orbitLevel n x)
    (h' : z ∈ orbitLevel n y) : z ∈ orbitLevel n x := by
  obtain ⟨σ, hσ, rfl⟩ := mem_orbitLevel.mp h
  obtain ⟨τ, hτ, rfl⟩ := mem_orbitLevel.mp h'
  refine mem_orbitLevel.mpr ⟨τ.trans σ, ?_, rfl⟩
  intro i hi
  change σ.val (τ.val i) = i
  rw [hτ i hi, hσ i hi]

theorem orbitLevel_eq {n : ℕ} {x y : Board} (h : y ∈ orbitLevel n x) :
    orbitLevel n x = orbitLevel n y :=
  Finset.Subset.antisymm (fun _ hx => mem_orbitLevel_trans (mem_orbitLevel_symm h) hx)
    (fun _ hy => mem_orbitLevel_trans h hy)

theorem orbitLevel_mono (x : Board) : Monotone (fun n => orbitLevel n x) := by
  intro m n h y hy
  obtain ⟨σ, hσ, rfl⟩ := mem_orbitLevel.mp hy
  exact mem_orbitLevel.mpr ⟨σ, fun i hi => hσ i (le_trans h hi), rfl⟩

theorem mem_orbitLevel_orbit {n : ℕ} {x y : Board} (h : y ∈ orbitLevel n x) :
    ∃ σ : OrbitPerm, y = rho σ.val x := by
  obtain ⟨σ, _, he⟩ := mem_orbitLevel.mp h
  exact ⟨σ, he⟩

theorem orbitLevel_tail {n : ℕ} {x y : Board} (hy : y ∈ orbitLevel n x)
    {i : ℕ} (hi : n ≤ i) : y i = x i := by
  obtain ⟨σ, hσ, rfl⟩ := mem_orbitLevel.mp hy
  exact congrArg x (hσ i hi)

theorem orbitLevel_prefix_inj {n : ℕ} {x y z : Board} (hy : y ∈ orbitLevel n x)
    (hz : z ∈ orbitLevel n x) (h : ∀ i < n, y i = z i) : y = z := by
  funext i
  rcases lt_or_ge i n with hi | hi
  · exact h i hi
  · exact (orbitLevel_tail hy hi).trans (orbitLevel_tail hz hi).symm

theorem orbitLevel_eq_iff {n : ℕ} {x y : Board} :
    orbitLevel n x = orbitLevel n y ↔ y ∈ orbitLevel n x :=
  ⟨fun h => h.symm ▸ mem_orbitLevel_self n y, orbitLevel_eq⟩

theorem eventually_mem_orbitLevel (σ : OrbitPerm) :
    ∃ n : ℕ, ∀ m ≥ n, ∀ x : Board, rho σ.val x ∈ orbitLevel m x := by
  obtain ⟨n, hn⟩ := σ.property.bddAbove
  refine ⟨n+1, fun m hm x => mem_orbitLevel.mpr ⟨σ, ?_, rfl⟩⟩
  intro i hi
  by_contra h
  exact (not_lt_of_ge (hn (show i ∈ {j | σ.val j ≠ j} from h)))
    (lt_of_lt_of_le (Nat.lt_succ_self n) (le_trans hm hi))

theorem orbitLevel_eventually_eq (x : Board) (σ : OrbitPerm) :
    ∀ᶠ n in Filter.atTop, orbitLevel n x = orbitLevel n (rho σ.val x) := by
  obtain ⟨n, hn⟩ := eventually_mem_orbitLevel σ
  exact Filter.eventually_atTop.mpr ⟨n, fun m hm => orbitLevel_eq (hn m hm x)⟩

theorem mem_saturation_iff_orbitLevel {A : Event} {x : Board} :
    x ∈ saturation A ↔ ∃ n, ∃ y ∈ orbitLevel n x, y ∈ A := by
  rw [mem_saturation]
  constructor
  · rintro ⟨σ, h⟩
    obtain ⟨n, hn⟩ := eventually_mem_orbitLevel σ
    exact ⟨n, _, hn n le_rfl x, h⟩
  · rintro ⟨n, y, hy, h⟩
    obtain ⟨σ, rfl⟩ := mem_orbitLevel_orbit hy
    exact ⟨σ, h⟩

end Prognostics.Borel
