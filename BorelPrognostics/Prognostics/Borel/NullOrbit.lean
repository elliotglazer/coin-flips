import Prognostics.Borel.RepresentationOrbit

/-! # Finite levels of the action by finite coordinate permutations -/

open Set Function
open scoped Classical
noncomputable section
namespace Prognostics.Borel.NullOrbit

def level (n : ℕ) : Set OrbitPerm := {σ | ∀ i ≥ n, σ.val i = i}

theorem level_mono : Monotone level :=
  fun _ _ h _ hσ i hi => hσ i (h.trans hi)

theorem ident_mem (n : ℕ) : OrbitPerm.ident ∈ level n := fun _ _ => rfl

theorem inv_mem {n : ℕ} {σ : OrbitPerm} (hσ : σ ∈ level n) : σ.inv ∈ level n :=
  fun i hi => σ.val.symm_apply_eq.mpr (hσ i hi).symm

theorem trans_mem {n : ℕ} {σ τ : OrbitPerm} (hσ : σ ∈ level n) (hτ : τ ∈ level n) :
    σ.trans τ ∈ level n := by
  intro i hi
  change τ.val (σ.val i) = i
  rw [hσ i hi, hτ i hi]

theorem apply_lt {n i : ℕ} {σ : OrbitPerm} (hσ : σ ∈ level n) (hi : i < n) :
    σ.val i < n := by
  by_contra! h
  have he : σ.val i = i := σ.val.injective (hσ _ h)
  exact hi.not_ge (he ▸ h)

abbrev orbit := orbitLevel

theorem _root_.Prognostics.Borel.nullOrbit_eq_orbitLevel (n : ℕ) (x : Board) :
    orbit n x = orbitLevel n x := rfl

theorem mem_orbit {n : ℕ} {x y : Board} :
    y ∈ orbit n x ↔ ∃ σ ∈ level n, rho σ.val x = y := by
  rw [mem_orbitLevel]
  exact exists_congr fun _ => and_congr Iff.rfl eq_comm

theorem self_mem (n : ℕ) (x : Board) : x ∈ orbit n x :=
  mem_orbit.mpr ⟨OrbitPerm.ident, ident_mem n, rfl⟩

theorem orbit_mono (x : Board) : Monotone (fun n => orbit n x) := by
  intro n m h y hy
  obtain ⟨σ, hσ, rfl⟩ := mem_orbit.mp hy
  exact mem_orbit.mpr ⟨σ, level_mono h hσ, rfl⟩

theorem orbit_symm {n : ℕ} {x y : Board} (h : y ∈ orbit n x) : x ∈ orbit n y := by
  obtain ⟨σ, hσ, rfl⟩ := mem_orbit.mp h
  exact mem_orbit.mpr ⟨σ.inv, inv_mem hσ, funext fun i =>
    congrArg x (σ.val.apply_symm_apply i)⟩

theorem orbit_trans {n : ℕ} {x y z : Board} (h : y ∈ orbit n x)
    (h' : z ∈ orbit n y) : z ∈ orbit n x := by
  obtain ⟨σ, hσ, rfl⟩ := mem_orbit.mp h
  obtain ⟨τ, hτ, rfl⟩ := mem_orbit.mp h'
  exact mem_orbit.mpr ⟨τ.trans σ, trans_mem hτ hσ, rfl⟩

theorem orbit_eq {n : ℕ} {x y : Board} (h : y ∈ orbit n x) :
    orbit n y = orbit n x :=
  Finset.Subset.antisymm (fun _ hz => orbit_trans h hz) (fun _ hz => orbit_trans (orbit_symm h) hz)

def swap (i j : ℕ) : OrbitPerm :=
  ⟨Equiv.swap i j, ((finite_singleton j).insert i).subset (by
    intro k hk
    by_contra h
    exact hk (Equiv.swap_apply_of_ne_of_ne (fun e => h (.inl e)) (fun e => h (.inr e))))⟩

theorem swap_mem {n i j : ℕ} (hi : i < n) (hj : j < n)
    {x y : Board} (hy : y ∈ orbit n x) : rho (Equiv.swap i j) y ∈ orbit n x := by
  refine orbit_trans hy (mem_orbit.mpr ⟨swap i j, ?_, rfl⟩)
  intro k hk
  exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)

/-- Relative size of an event in the finite permutation orbit. -/
def density (n : ℕ) (x : Board) (E : Event) : ℝ :=
  ((orbit n x).filter (· ∈ E)).card / ((orbit n x).card : ℝ)

theorem card_pos (n : ℕ) (x : Board) : 0 < (orbit n x).card :=
  Finset.card_pos.mpr ⟨x, self_mem n x⟩

theorem density_le_iff (n : ℕ) (x : Board) (E F : Event) :
    density n x E ≤ density n x F ↔
      ((orbit n x).filter (· ∈ E)).card ≤ ((orbit n x).filter (· ∈ F)).card := by
  unfold density
  rw [div_le_div_iff_of_pos_right (Nat.cast_pos.mpr (card_pos n x)), Nat.cast_le]

end Prognostics.Borel.NullOrbit
