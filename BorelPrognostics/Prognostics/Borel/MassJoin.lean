import Prognostics.Borel.CompressionOrbit

/-! # Combining compressions on a countable cover

Each orbit uses the least index whose carrier it meets. This index is
Borel and invariant. Consequently the corresponding extended orbit maps
combine into one Borel injection, and their defects still meet every orbit.
-/

open Set Function Classical
namespace Prognostics.Borel

theorem compress_of_saturation_cover {X : Event} (hX : MeasurableSet X)
    (hinv : ∀ σ : OrbitPerm, rho σ.val ⁻¹' X = X)
    {A : ℕ → Event} (hA : ∀ i, MeasurableSet (A i))
    (hcov : X ⊆ ⋃ i, saturation (A i))
    (hcomp : ∀ i, ∃ f : Board → Board,
      Measurable f ∧ MapsTo f (A i) (A i) ∧ InjOn f (A i) ∧
      (∀ x ∈ A i, ∃ σ : OrbitPerm, f x = rho σ.val x) ∧
      A i ⊆ saturation (A i \ (f '' A i))) :
    ∃ f : Board → Board, Measurable f ∧ MapsTo f X X ∧ InjOn f X ∧
      (∀ x ∈ X, ∃ σ : OrbitPerm, f x = rho σ.val x) ∧ X ⊆ saturation (X \ (f '' X)) := by
  have hmaps (i : ℕ) : ∃ g : OrbitInjection, A i ⊆ saturation g.defect := by
    obtain ⟨f, hf, hm, hi, ha, hdef⟩ := hcomp i
    obtain ⟨g, hg⟩ := OrbitInjection.extend (hA i) hf hm hi ha
    exact ⟨g, hg.symm ▸ hdef⟩
  choose g hg using hmaps
  have hex (x : Board) : ∃ i : ℕ, x ∉ X ∨ x ∈ saturation (A i) := by
    by_cases hx : x ∈ X
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov hx)
      exact ⟨i, Or.inr hi⟩
    · exact ⟨0, Or.inl hx⟩
  let d := fun x => Nat.find (hex x)
  have hd : Measurable d :=
    measurable_find hex fun i => hX.compl.union (measurableSet_saturation (hA i))
  have hdρ (σ : OrbitPerm) (x : Board) : d (rho σ.val x) = d x := by
    unfold d
    apply Nat.find_congr'
    intro i
    change (x ∉ rho σ.val ⁻¹' X ∨ x ∈ rho σ.val ⁻¹' saturation (A i)) ↔ _
    rw [hinv, invariant_saturation]
  let f := fun x => (g (d x)).toFun x
  have hf : Measurable f := by
    have hprod : Measurable (fun z : ℕ × Board => (g z.1).toFun z.2) :=
      measurable_from_prod_countable_right fun n => (g n).measurable
    exact hprod.comp (hd.prodMk measurable_id)
  have hact (x : Board) : ∃ σ : OrbitPerm, f x = rho σ.val x := (g (d x)).acts x
  have hdf (x : Board) : d (f x) = d x := by
    obtain ⟨σ, hσ⟩ := hact x
    rw [hσ, hdρ]
  have hmap : MapsTo f X X := by
    intro x hx
    obtain ⟨σ, hσ⟩ := hact x
    rw [hσ]
    change x ∈ rho σ.val ⁻¹' X
    rwa [hinv]
  have hinj : Injective f := by
    intro x y hxy
    have he : d x = d y := (hdf x).symm.trans ((congrArg d hxy).trans (hdf y))
    unfold f at hxy
    rw [he] at hxy
    exact (g (d y)).injective hxy
  refine ⟨f, hf, hmap, hinj.injOn, fun x _ => hact x, ?_⟩
  intro x hx
  have hit : x ∈ saturation (A (d x)) :=
    (Nat.find_spec (hex x)).resolve_left (not_not.mpr hx)
  obtain ⟨σ, hσ⟩ := mem_saturation.mp hit
  obtain ⟨τ, hτ⟩ := mem_saturation.mp (hg (d x) hσ)
  refine mem_saturation.mpr ⟨τ.trans σ, ?_, ?_⟩
  · change x ∈ rho (τ.trans σ).val ⁻¹' X
    rwa [hinv]
  · rintro ⟨y, _, hy⟩
    have he : d y = d x := (hdf y).symm.trans ((congrArg d hy).trans (hdρ _ _))
    unfold f at hy
    rw [he] at hy
    exact hτ ⟨y, hy⟩

end Prognostics.Borel
