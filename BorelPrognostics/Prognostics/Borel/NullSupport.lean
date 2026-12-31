import Prognostics.Borel.Basic
import Mathlib.Data.Nat.Nth

/-!
# Nullity on a proper family of coordinates

This file reduces supported events to pullbacks, including events supported on
finitely many coordinates.  Two disjoint infinite subfamilies of the even
coordinates are enough: at least one can be added to any support with infinite
complement while leaving infinitely many coordinates unused.
-/

open Set MeasureTheory
noncomputable section
namespace Prognostics.Borel

/-- The auxiliary nullity statement for the order induced on each copy of the board. -/
def CopyNullity (r : Ranking) : Prop :=
  ∀ (j : ℕ → ℕ), Function.Injective j → (range j)ᶜ.Infinite →
    ∀ E : Event, MeasurableSet E → (∀ p : Bias, bern p E = 0) → r (rho j ⁻¹' E) ∅

/-- Any measurable universally null event omitting infinitely many coordinates is null. -/
def SparseNullity (r : Ranking) : Prop :=
  ∀ {s : Set ℕ} {E : Event}, sᶜ.Infinite → Supported s E → MeasurableSet E →
    (∀ p : Bias, bern p E = 0) → Null r E

/-- Recover a Borel event on the original board by filling unused coordinates
with values from a fixed coordinate of the new board. -/
theorem Supported.factor {j : ℕ → ℕ} {E : Event}
    (hs : Supported (range j) E) (hj : Function.Injective j) (hE : MeasurableSet E) :
    ∃ F : Event, MeasurableSet F ∧ E = rho j ⁻¹' F := by
  refine ⟨rho (Function.invFun j) ⁻¹' E, measurable_rho _ hE, ?_⟩
  ext x
  change x ∈ E ↔ rho (Function.invFun j) (rho j x) ∈ E
  apply hs
  rintro _ ⟨n, rfl⟩
  simp only [rho, Function.comp_apply, Function.leftInverse_invFun hj n]

namespace NullSupport

def ev (n : ℕ) : ℕ := 2 * n
def od (n : ℕ) : ℕ := 2 * n + 1

theorem ev_inj : Function.Injective ev := by
  intro m n h
  unfold ev at h
  omega

theorem od_inj : Function.Injective od := by
  intro m n h
  unfold od at h
  omega

theorem ev_coinfinite : (range ev)ᶜ.Infinite := by
  apply (infinite_range_of_injective od_inj).mono
  rintro _ ⟨n, rfl⟩ ⟨m, h⟩
  unfold ev od at h
  omega

theorem od_coinfinite : (range od)ᶜ.Infinite := by
  apply (infinite_range_of_injective ev_inj).mono
  rintro _ ⟨n, rfl⟩ ⟨m, h⟩
  unfold ev od at h
  omega

/-- There is room in the even coordinates for a fresh estimator. -/
theorem room {s : Set ℕ} (hs : sᶜ.Infinite) :
    ∃ t : ℕ → ℕ, Function.Injective t ∧ range t ⊆ range ev ∧
      (s ∪ range t)ᶜ.Infinite := by
  by_cases h : (s ∪ range (ev ∘ ev))ᶜ.Infinite
  · exact ⟨ev ∘ ev, ev_inj.comp ev_inj, range_comp_subset_range _ _, h⟩
  refine ⟨ev ∘ od, ev_inj.comp od_inj, range_comp_subset_range _ _, ?_⟩
  intro h'
  apply hs
  apply ((not_infinite.mp h).union h').subset
  intro i hi
  by_cases he : i ∈ range (ev ∘ ev)
  · refine Or.inr (fun hmem => ?_)
    rcases hmem with hmem | ⟨n, hn⟩
    · exact hi hmem
    rcases he with ⟨m, hm⟩
    simp only [Function.comp_apply, ev, od] at hm hn
    omega
  · exact Or.inl (fun hmem => hmem.elim hi he)

/-- The even-coordinate estimators on the two halves together still omit
infinitely many coordinates of the board. -/
theorem estimator_coinfinite :
    (range (ev ∘ ev) ∪ range (od ∘ ev))ᶜ.Infinite := by
  apply (infinite_range_of_injective (ev_inj.comp od_inj)).mono
  rintro _ ⟨n, rfl⟩ (⟨m, h⟩ | ⟨m, h⟩) <;>
    simp only [Function.comp_apply, ev, od] at h <;> omega

end NullSupport

/-- A measurable supported event has exactly the Bernoulli probabilities of
the event on the smaller copy.  No selection hypothesis on the original order
is required. -/
theorem CopyNullity.sparse {r : Ranking} (haux : CopyNullity r)
    (hlaw : ∀ (p : Bias) {t : ℕ → ℕ}, Function.Injective t →
      ∀ {E : Event}, MeasurableSet E → bern p (rho t ⁻¹' E) = bern p E) :
    SparseNullity r := by
  intro s E hs hsup hE hzero
  obtain ⟨t, ht, _, hc⟩ := NullSupport.room hs
  have hi : (s ∪ range t).Infinite :=
    (infinite_range_of_injective ht).mono subset_union_right
  let j := Nat.nth (fun n => n ∈ s ∪ range t)
  have hj : Function.Injective j := Nat.nth_injective hi
  have hrange : range j = s ∪ range t := Nat.range_nth_of_infinite hi
  have hsup' : Supported (range j) E := by
    rw [hrange]
    exact fun _ _ h => hsup (h.mono subset_union_left)
  obtain ⟨F, hF, rfl⟩ := hsup'.factor hj hE
  apply haux j hj (hrange.symm ▸ hc) F hF
  intro p
  rw [← hlaw p hj hF]
  exact hzero p

end Prognostics.Borel
