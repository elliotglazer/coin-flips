import Prognostics.Borel.RepresentationOrbit

/-! # Borel tests for finite-orbit matching tables

On a level-n orbit the first n coordinates distinguish all its points. A
single countable family of tables, consulted at that prefix and a finite tag,
therefore realizes every prescribed assignment inside any one orbit. Whether
a table gives a valid injection on a class is a Borel, class-invariant test.
-/

open Set Function Classical
noncomputable section
namespace Prognostics.Borel.OrbitTables

variable {ι : Type} [Fintype ι]

/-- A table specifies a finite permutation for each input prefix and tag. -/
abbrev Table (n : ℕ) (ι : Type) := ((Fin n → Bool) × ι) → OrbitPerm

def run {n : ℕ} (t : Table n ι) (z : Board × ι) : Board :=
  rho (t (fun i => z.1 i, z.2)).val z.1

theorem measurable_run [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {n : ℕ} (t : Table n ι) : Measurable (run t) := by
  let key : Board × ι → (Fin n → Bool) × ι := fun z => (fun i => z.1 i, z.2)
  have hp : Measurable (fun x : Board => fun i : Fin n => x i.val) :=
    measurable_pi_lambda _ (fun i => measurable_pi_apply i.val)
  have hk : Measurable key := (hp.comp measurable_fst).prodMk measurable_snd
  have ht : Measurable (fun w : ((Fin n → Bool) × ι) × Board => rho (t w.1).val w.2) :=
    measurable_from_prod_countable_right fun a => measurable_rho (t a).val
  exact ht.comp (hk.prodMk measurable_fst)

def GoodPoint (n : ℕ) (S T : Event) (f : Board × ι → Board) (x : Board) : Prop :=
  ∀ b, f (x,b) ∈ T ∧ f (x,b) ∈ orbitLevel n x ∧
    ∀ y ∈ orbitLevel n x, y ∈ S → ∀ c, f (x,b) = f (y,c) → (x,b) = (y,c)

def Valid (n : ℕ) (S T : Event) (f : Board × ι → Board) (x : Board) : Prop :=
  ∀ y ∈ orbitLevel n x, y ∈ S → GoodPoint n S T f y

omit [Fintype ι] in
theorem valid_iff {n : ℕ} (S T : Event) (f : Board × ι → Board)
    {x y : Board} (h : y ∈ orbitLevel n x) : Valid n S T f x ↔ Valid n S T f y := by
  unfold Valid
  rw [orbitLevel_eq h]

private theorem measurable_forall {P : Board → ι → Prop}
    (h : ∀ i, MeasurableSet {x | P x i}) : MeasurableSet {x | ∀ i, P x i} := by
  rw [Set.setOf_forall]
  exact MeasurableSet.iInter h

private theorem measurable_on_level (n : ℕ) {P : Board → Board → Prop}
    (h : ∀ σ : OrbitPerm, MeasurableSet {x | P x (rho σ.val x)}) :
    MeasurableSet {x | ∀ y ∈ orbitLevel n x, P x y} := by
  obtain ⟨s, hs⟩ := orbitLevel_image n
  have he : {x | ∀ y ∈ orbitLevel n x, P x y} =
      ⋂ σ ∈ s, {x | P x (rho σ.val x)} := by
    ext x
    simp only [Set.mem_setOf_eq, hs, Set.mem_iInter, Finset.mem_image]
    constructor
    · exact fun h σ hσ => h _ ⟨σ, hσ, rfl⟩
    · rintro h y ⟨σ,hσ,rfl⟩
      exact h σ hσ
  rw [he]
  exact MeasurableSet.biInter s.countable_toSet (fun σ _ => h σ)

private theorem measurable_mem_level (n : ℕ) {g : Board → Board} (hg : Measurable g) :
    MeasurableSet {x | g x ∈ orbitLevel n x} := by
  obtain ⟨s, hs⟩ := orbitLevel_image n
  have he : {x | g x ∈ orbitLevel n x} = ⋃ σ ∈ s, {x | rho σ.val x = g x} := by
    ext x
    simp [hs]
  rw [he]
  exact MeasurableSet.biUnion s.countable_toSet fun σ _ =>
    measurableSet_eq_fun (measurable_rho σ.val) hg

theorem measurable_goodPoint [MeasurableSpace ι] [MeasurableSingletonClass ι] (n : ℕ) {S T : Event}
    (hS : MeasurableSet S) (hT : MeasurableSet T) {f : Board × ι → Board}
    (hf : Measurable f) : MeasurableSet {x | GoodPoint n S T f x} := by
  unfold GoodPoint
  apply measurable_forall
  intro b
  have hb : Measurable (fun x : Board => (x,b)) := measurable_id.prodMk measurable_const
  refine (hT.preimage (hf.comp hb)).inter ((measurable_mem_level n (hf.comp hb)).inter ?_)
  apply measurable_on_level
  intro σ
  refine MeasurableSet.imp (hS.preimage (measurable_rho σ.val)) ?_
  apply measurable_forall
  intro c
  have hc : Measurable (fun x : Board => (rho σ.val x,c)) :=
    (measurable_rho σ.val).prodMk measurable_const
  exact MeasurableSet.imp (measurableSet_eq_fun (hf.comp hb) (hf.comp hc))
    (measurableSet_eq_fun hb hc)

theorem measurable_valid [MeasurableSpace ι] [MeasurableSingletonClass ι] (n : ℕ) {S T : Event}
    (hS : MeasurableSet S) (hT : MeasurableSet T) {f : Board × ι → Board}
    (hf : Measurable f) : MeasurableSet {x | Valid n S T f x} := by
  unfold Valid
  apply measurable_on_level
  intro σ
  exact (MeasurableSet.imp hS (measurable_goodPoint n hS hT hf)).preimage (measurable_rho σ.val)

end Prognostics.Borel.OrbitTables
