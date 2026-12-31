import Prognostics.Borel.NullSupport
import Prognostics.Borel.LawMaps

/-!
# Sparse covers at all biases

At a Dirac law the two coordinate projections suffice to cover every null
event. This supplies the boundary cases separately from the interior
construction and does not require that the original null set be measurable.
-/

open Set MeasureTheory
noncomputable section
namespace Prognostics.Borel

/-- A null event at a given bias with a measurable sparse support. -/
def SparsePiece (p : Bias) (E : Event) : Prop :=
  MeasurableSet E ∧ bern p E = 0 ∧ ∃ s : Set ℕ, sᶜ.Infinite ∧ Supported s E

/-- A cover by at most four measurable sparse null events. -/
def HasSparseCover (p : Bias) (N : Event) : Prop :=
  ∃ M : Fin 4 → Event, N ⊆ ⋃ i, M i ∧ ∀ i, SparsePiece p (M i)

open NullSupport

/-- For a Dirac law, a null board must differ from the distinguished board
on at least one of its two coordinate halves. -/
theorem HasSparseCover.of_dirac {p : Bias} {c : Board} (hp : bern p = Measure.dirac c)
    {N : Event} (hN : bern p N = 0) : HasSparseCover p N := by
  have hc : c ∉ N := by
    intro h
    rw [hp, Measure.dirac_apply_of_mem h] at hN
    exact one_ne_zero hN
  let T (t : ℕ → ℕ) := rho t ⁻¹' ({rho t c} : Event)ᶜ
  have piece (t : ℕ → ℕ) (ht : (range t)ᶜ.Infinite) : SparsePiece p (T t) := by
    have hm : MeasurableSet (T t) := measurable_rho t (measurableSet_singleton _).compl
    refine ⟨hm, ?_, range t, ht, supported_rho t _⟩
    have hnot : c ∉ T t := fun h => h rfl
    rw [hp, Measure.dirac_apply' c hm, Set.indicator_of_notMem hnot]
  refine ⟨fun i => if i = 0 then T ev else T od, ?_, ?_⟩
  · intro x hx
    by_cases he : even x = even c
    · refine mem_iUnion.mpr ⟨1, ?_⟩
      rw [if_neg (by decide : (1 : Fin 4) ≠ 0)]
      change odd x ≠ odd c
      intro ho
      have hxc : x = c := by
        calc
          x = interleave (even x) (odd x) := (interleave_even_odd x).symm
          _ = interleave (even c) (odd c) := by rw [he, ho]
          _ = c := interleave_even_odd c
      exact hc (hxc ▸ hx)
    · refine mem_iUnion.mpr ⟨0, ?_⟩
      rw [if_pos rfl]
      exact he
  · intro i
    change SparsePiece p (if i = 0 then T ev else T od)
    split
    · exact piece ev ev_coinfinite
    · exact piece od od_coinfinite

/-- Extend the interior sparse cover statement to the entire bias interval. -/
theorem HasSparseCover.of_interior
    (hend : ∀ p : Bias, p.val = 0 ∨ p.val = 1 → ∃ c : Board, bern p = Measure.dirac c)
    (hint : ∀ {p : Bias}, 0 < p.val → p.val < 1 →
      ∀ {N : Event}, bern p N = 0 → HasSparseCover p N)
    {p : Bias} {N : Event} (hN : bern p N = 0) : HasSparseCover p N := by
  by_cases hp : p.val = 0 ∨ p.val = 1
  · obtain ⟨_, hd⟩ := hend p hp
    exact .of_dirac hd hN
  · exact hint (lt_of_le_of_ne p.property.1 (fun h => hp (.inl h.symm)))
      (lt_of_le_of_ne p.property.2 (fun h => hp (.inr h))) hN

end Prognostics.Borel
