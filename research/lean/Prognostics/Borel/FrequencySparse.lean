import Prognostics.Borel.FrequencyMask
import Prognostics.Borel.Calculus
import Prognostics.Borel.NullSupport

/-!
# Agreement from sparse nullity alone

This proves the empirical agreement lemma before full universal nullity.
The same argument applies to an arbitrary countable family of injections,
including permutations.  Only **two** sparse null events are combined.
-/

open Set MeasureTheory
noncomputable section
namespace Prognostics.Borel

open FrequencyMask

/-- The full frequency and every selected frequency exist and agree off
a null event.  No countable closure is required of the section order. -/
theorem SparseNullity.null_disagreementAll {r : Ranking}
    (hs : SparseNullity r) (hr : SectionOrder r) {ι : Type*} [Countable ι]
    {t : ι → ℕ → ℕ} (ht : ∀ i, Function.Injective (t i)) :
    Null r (frequencyAgreeAll t)ᶜ := by
  have ml := measurableSet_bad (left t)
  have mr := measurableSet_bad (right t)
  have hl : Null r (bad (left t)) :=
    hs (support_coinfinite (by decide : 3 < 4)) (supported_bad_left t) ml
      fun p => bern_bad p (left_injective ht)
  have hrr : Null r (bad (right t)) :=
    hs (support_coinfinite (by decide : 2 < 4)) (supported_bad_right t) mr
      fun p => bern_bad p (right_injective ht)
  exact hr.null_mono (measurableSet_frequencyAgreeAll t).compl (ml.union mr)
    (failure_subset t) (hr.null_union ml mr hl hrr)

theorem SparseNullity.null_disagreement {r : Ranking}
    (hs : SparseNullity r) (hr : SectionOrder r)
    {s t : ℕ → ℕ} (h₁ : Function.Injective s) (h₂ : Function.Injective t) :
    Null r (frequencyAgree (rho s) (rho t))ᶜ := by
  let u (b : Bool) := if b then s else t
  have hu (b : Bool) : Function.Injective (u b) := by
    cases b
    · exact h₂
    · exact h₁
  refine hr.null_mono (measurableSet_frequencyAgree
    (measurable_rho s) (measurable_rho t)).compl (measurableSet_frequencyAgreeAll u).compl
    (compl_subset_compl.mpr ?_) (hs.null_disagreementAll hr hu)
  rintro x ⟨p, _, hx⟩
  exact ⟨p, hx true, hx false⟩

theorem SparseNullity.null_nonconvergence {r : Ranking} (hs : SparseNullity r)
    (hr : SectionOrder r) : Null r frequencyDomainᶜ := by
  let t (_ : Unit) := (id : ℕ → ℕ)
  refine hr.null_mono measurableSet_frequencyDomain.compl
    (measurableSet_frequencyAgreeAll t).compl (compl_subset_compl.mpr ?_)
    (hs.null_disagreementAll hr (t := t) (fun _ => Function.injective_id))
  rintro x ⟨p, hp, _⟩
  exact mem_frequencyDomain_iff.mpr ⟨p, hp⟩

end Prognostics.Borel
