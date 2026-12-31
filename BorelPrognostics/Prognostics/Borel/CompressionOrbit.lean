import Prognostics.Borel.Basic

/-! ## The countable orbit relation and the two external inputs

The action is by precomposition.  Its orientation is immaterial, since
finite-support permutations are closed under inverses.  We prove Borelness
of the range of an orbit map directly, without invoking Lusin–Souslin.
-/
open MeasureTheory Set Function
noncomputable section
namespace Prognostics.Borel

/-- A permutation of coordinates moving only finitely many positions. -/
abbrev OrbitPerm := {σ : Equiv.Perm ℕ // {n | σ n ≠ n}.Finite}

namespace OrbitPerm

def ident : OrbitPerm := ⟨Equiv.refl ℕ, by simp⟩
instance : Nonempty OrbitPerm := ⟨ident⟩

def inv (σ : OrbitPerm) : OrbitPerm :=
  ⟨σ.val.symm, σ.property.subset (by
    intro n hne
    change σ.val.symm n ≠ n at hne
    change σ.val n ≠ n
    intro h
    exact hne (σ.val.symm_apply_eq.mpr h.symm))⟩

def trans (σ τ : OrbitPerm) : OrbitPerm :=
  ⟨σ.val.trans τ.val, (σ.property.union τ.property).subset (by
    intro n hne
    change τ.val (σ.val n) ≠ n at hne
    change σ.val n ≠ n ∨ τ.val n ≠ n
    by_cases h : σ.val n = n
    · exact Or.inr (by rwa [h] at hne)
    · exact Or.inl h)⟩

private def graph (σ : OrbitPerm) : Finset (ℕ × ℕ) :=
  σ.property.toFinset.image fun n => (n, σ.val n)

private theorem mem_graph (σ : OrbitPerm) (n m : ℕ) :
    (n, m) ∈ graph σ ↔ σ.val n ≠ n ∧ σ.val n = m := by
  simp [graph]

private theorem graph_injective : Injective graph := by
  intro σ τ he
  apply Subtype.ext
  ext n
  by_cases hs : σ.val n = n
  · by_cases ht : τ.val n = n
    · exact hs.trans ht.symm
    · have h := (mem_graph τ n _).2 ⟨ht, rfl⟩
      rw [← he, mem_graph] at h
      exact h.2
  · have h := (mem_graph σ n _).2 ⟨hs, rfl⟩
    rw [he, mem_graph] at h
    exact h.2.symm

instance : Countable OrbitPerm := graph_injective.countable

end OrbitPerm

def saturation (A : Event) : Event := ⋃ σ : OrbitPerm, rho σ.val ⁻¹' A

theorem mem_saturation {A : Event} {x : Board} :
    x ∈ saturation A ↔ ∃ σ : OrbitPerm, rho σ.val x ∈ A :=
  mem_iUnion

theorem measurableSet_saturation {A : Event} (hA : MeasurableSet A) :
    MeasurableSet (saturation A) :=
  MeasurableSet.iUnion fun σ => hA.preimage (measurable_rho σ.val)

theorem subset_saturation (A : Event) : A ⊆ saturation A :=
  fun _ hx => mem_saturation.mpr ⟨OrbitPerm.ident, hx⟩

theorem invariant_saturation (A : Event) (σ : OrbitPerm) :
    rho σ.val ⁻¹' saturation A = saturation A := by
  ext x
  rw [mem_preimage, mem_saturation, mem_saturation]
  constructor
  · rintro ⟨τ, ht⟩
    exact ⟨τ.trans σ, ht⟩
  · rintro ⟨τ, ht⟩
    refine ⟨τ.trans σ.inv, ?_⟩
    have he : rho (τ.trans σ.inv).val (rho σ.val x) = rho τ.val x := by
      funext n
      exact congrArg x (σ.val.apply_symm_apply (τ.val n))
    rwa [he]

def Exchangeable (μ : Measure Board) : Prop :=
  ∀ σ : OrbitPerm, ∀ A : Event, MeasurableSet A → μ (rho σ.val ⁻¹' A) = μ A

/-- The existence assertion of binary de Finetti.  Uniqueness of the mixing
measure is unnecessary for the nullity argument. -/
def DeFinetti : Prop :=
  ∀ μ : Measure Board, IsProbabilityMeasure μ → Exchangeable μ →
    ∃ ν : Measure Bias, IsProbabilityMeasure ν ∧
      ∀ A : Event, MeasurableSet A → μ A = ∫⁻ p, bern p A ∂ν

/-- Nadkarni's compression implication for the finite permutation action.
The probability is viewed on the ambient space with full mass on X.
The map is Borel on the ambient space, with all its other requirements
imposed only on X. -/
def Nadkarni : Prop :=
  ∀ X : Event, MeasurableSet X → (∀ σ : OrbitPerm, rho σ.val ⁻¹' X = X) →
    (¬ ∃ μ : Measure Board, IsProbabilityMeasure μ ∧ Exchangeable μ ∧ μ X = 1) →
    ∃ f : Board → Board, Measurable f ∧ MapsTo f X X ∧ InjOn f X ∧
      (∀ x ∈ X, ∃ σ : OrbitPerm, f x = rho σ.val x) ∧
      X ⊆ saturation (X \ (f '' X))

/-- Data obtained after extending by the identity outside the invariant
event. Branch indices need only be natural numbers. -/
structure OrbitInjection where
  toFun : Board → Board
  measurable : Measurable toFun
  injective : Injective toFun
  acts : ∀ x, ∃ σ : OrbitPerm, toFun x = rho σ.val x

namespace OrbitInjection

def defect (f : OrbitInjection) : Event := (range f.toFun)ᶜ

theorem measurableSet_defect (f : OrbitInjection) : MeasurableSet f.defect := by
  have hr : range f.toFun = ⋃ σ : OrbitPerm, {y | f.toFun (rho σ.val y) = y} := by
    ext y
    rw [mem_iUnion]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨σ, he⟩ := f.acts x
      refine ⟨σ.inv, ?_⟩
      change f.toFun (rho σ.val.symm (f.toFun x)) = f.toFun x
      apply congrArg f.toFun
      rw [he]
      funext n
      exact congrArg x (σ.val.apply_symm_apply n)
    · rintro ⟨σ, hσ⟩
      exact ⟨rho σ.val y, hσ⟩
  unfold defect
  rw [hr]
  exact (MeasurableSet.iUnion fun σ : OrbitPerm =>
    measurableSet_eq_fun (f.measurable.comp (measurable_rho σ.val)) measurable_id).compl

theorem branches (f : OrbitInjection) :
    ∃ (γ : ℕ → Equiv.Perm ℕ) (d : Board → ℕ),
      Measurable d ∧ ∀ x, f.toFun x = rho (γ (d x)) x := by
  classical
  obtain ⟨σ, hs⟩ := exists_surjective_nat OrbitPerm
  have h : ∀ x, ∃ n, f.toFun x = rho (σ n).val x := by
    intro x
    obtain ⟨τ, ht⟩ := f.acts x
    obtain ⟨n, rfl⟩ := hs τ
    exact ⟨n, ht⟩
  refine ⟨fun n => (σ n).val, fun x => Nat.find (h x), ?_, fun x => Nat.find_spec (h x)⟩
  exact measurable_find h fun n => measurableSet_eq_fun f.measurable (measurable_rho _)

theorem extend {X : Event} (hX : MeasurableSet X)
    {f : Board → Board} (hf : Measurable f) (hmap : MapsTo f X X)
    (hi : InjOn f X) (ha : ∀ x ∈ X, ∃ σ : OrbitPerm, f x = rho σ.val x) :
    ∃ h : OrbitInjection, h.defect = X \ (f '' X) := by
  classical
  let g := X.piecewise f id
  have hg : Injective g := by
    intro x y he
    by_cases hx : x ∈ X <;> by_cases hy : y ∈ X <;>
      simp only [g, Set.piecewise, hx, hy, if_true, if_false, id] at he
    · exact hi hx hy he
    · exact (hy (he ▸ hmap hx)).elim
    · exact (hx (he.symm ▸ hmap hy)).elim
    · exact he
  have hag : ∀ x, ∃ σ : OrbitPerm, g x = rho σ.val x := by
    intro x
    by_cases hx : x ∈ X
    · simpa [g, hx] using ha x hx
    · exact ⟨OrbitPerm.ident, by simp [g, hx]; rfl⟩
  refine ⟨⟨g, hf.piecewise hX measurable_id, hg, hag⟩, ?_⟩
  change (range g)ᶜ = X \ (f '' X)
  ext x
  constructor
  · intro hx
    refine ⟨by_contra fun hn => hx ⟨x, by simp [g, hn]⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    exact hx ⟨y, by simp [g, hy]⟩
  · rintro ⟨hx, hn⟩ ⟨y, he⟩
    by_cases hy : y ∈ X
    · exact hn ⟨y, hy, by simpa [g, hy] using he⟩
    · have hey : y = x := by simpa [g, hy] using he
      exact hy (hey.symm ▸ hx)

end OrbitInjection

/-- Exchangeability cannot put positive mass on a universally null event. -/
theorem DeFinetti.zero (hd : DeFinetti) {A : Event} (hA : MeasurableSet A)
    (hz : ∀ p : Bias, bern p A = 0) {μ : Measure Board}
    (hμ : IsProbabilityMeasure μ) (he : Exchangeable μ) : μ A = 0 := by
  obtain ⟨ν, _, hν⟩ := hd μ hμ he
  rw [hν A hA]
  simp [hz]

end Prognostics.Borel
