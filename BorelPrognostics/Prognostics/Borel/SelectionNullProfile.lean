import Prognostics.Borel.Frequency
import Prognostics.Borel.LawProduct
import Prognostics.Borel.SelectionSupport
import Mathlib.Data.Set.Subsingleton

/-!
# Bias selection using only the null ideal

Weak independence and nontriviality only involve nullity. The arguments in this module
therefore work without any representation of the remaining comparisons.
-/

open MeasureTheory Set

namespace Prognostics.Borel

/-- Agreement with the common null events of a family of Bernoulli products. -/
structure NullProfile (r : Ranking) (P : Set Bias) : Prop where
  null_iff : ∀ {E : Event}, MeasurableSet E → (Null r E ↔ ∀ p ∈ P, bern p E = 0)

namespace NullProfile

variable {r : Ranking} {P Q : Set Bias}

theorem frequencySet_null_iff (h : NullProfile r P) (p : Bias) :
    Null r (frequencySet p) ↔ p ∉ P := by
  rw [h.null_iff (measurableSet_frequencySet p)]
  constructor
  · intro h₀ hp
    exact one_ne_zero ((bern_frequencySet_self p).symm.trans (h₀ p hp))
  · intro hp q hq
    exact bern_frequencySet_ne (fun hqp => hp (hqp ▸ hq))

theorem recovered_set (h : NullProfile r P) :
    {p : Bias | ¬ Null r (frequencySet p)} = P := by
  ext p
  simp [h.frequencySet_null_iff]

theorem unique (hP : NullProfile r P) (hQ : NullProfile r Q) : P = Q :=
  hP.recovered_set.symm.trans hQ.recovered_set

theorem nontrivial_iff (h : NullProfile r P) :
    (¬ Null r univ) ↔ P.Nonempty := by
  rw [h.null_iff MeasurableSet.univ]
  constructor
  · intro hn
    by_contra hem
    exact hn fun p hp => (hem ⟨p, hp⟩).elim
  · rintro ⟨p, hp⟩ h₀
    exact one_ne_zero ((measure_univ (μ := bern p)).symm.trans (h₀ p hp))

/-- A concrete null intersection on the two halves at distinct biases. -/
theorem split_frequency_null (h : NullProfile r P) {p q : Bias} (hpq : p ≠ q) :
    Null r ((even ⁻¹' frequencySet p) ∩ (odd ⁻¹' frequencySet q)) := by
  have hp := measurableSet_frequencySet p
  have hq := measurableSet_frequencySet q
  apply (h.null_iff ((hp.preimage measurable_even).inter (hq.preimage measurable_odd))).mpr
  intro a _
  rw [bern_even_odd a hp hq]
  by_cases hap : a = p
  · subst a
    rw [bern_frequencySet_ne hpq, mul_zero]
  · rw [bern_frequencySet_ne hap, zero_mul]

/-- The two halves separate any competing biases, including the endpoints. -/
theorem weakIndependence_iff (h : NullProfile r P) :
    WeakIndependence r ↔ P.Subsingleton := by
  constructor
  · intro hw p hp q hq
    by_contra hpq
    have mp := measurableSet_frequencySet p
    have mq := measurableSet_frequencySet q
    rcases hw mp mq (h.split_frequency_null hpq) with he | ho
    · have hz := (h.null_iff (mp.preimage measurable_even)).mp he p hp
      rw [bern_even p mp, bern_frequencySet_self] at hz
      exact one_ne_zero hz
    · have hz := (h.null_iff (mq.preimage measurable_odd)).mp ho q hq
      rw [bern_odd q mq, bern_frequencySet_self] at hz
      exact one_ne_zero hz
  · intro hs E F hE hF h₀
    have he := hE.preimage measurable_even
    have ho := hF.preimage measurable_odd
    rw [h.null_iff he, h.null_iff ho]
    rcases hs.eq_empty_or_singleton with hem | ⟨p, rfl⟩
    · simp [hem]
    · have hz := (h.null_iff (he.inter ho)).mp h₀ p (mem_singleton p)
      rw [bern_even_odd p hE hF, mul_eq_zero] at hz
      simpa only [mem_singleton_iff, forall_eq, bern_even p hE, bern_odd p hF] using hz

theorem singleton_iff (h : NullProfile r P) :
    (WeakIndependence r ∧ ¬ Null r univ) ↔ ∃ p : Bias, P = {p} := by
  rw [h.weakIndependence_iff, h.nontrivial_iff]
  constructor
  · rintro ⟨hs, p, hp⟩
    exact ⟨p, hs.eq_singleton_of_mem hp⟩
  · rintro ⟨p, rfl⟩
    exact ⟨subsingleton_singleton, singleton_nonempty p⟩

theorem existsUnique_bias (h : NullProfile r P) (hr : Prognostic r) :
    ∃! p : Bias, NullProfile r {p} := by
  obtain ⟨p, rfl⟩ := h.singleton_iff.mp ⟨hr.wi, hr.nontrivial⟩
  exact ⟨p, h, fun _ hq => Set.singleton_eq_singleton_iff.mp (hq.unique h)⟩

theorem singleton_null_iff {p : Bias} (h : NullProfile r {p}) {E : Event}
    (hE : MeasurableSet E) : Null r E ↔ bern p E = 0 := by
  rw [h.null_iff hE]
  simp

theorem singleton_frequency_conull {p : Bias} (h : NullProfile r {p}) :
    Null r (frequencySet p)ᶜ := by
  rw [h.singleton_null_iff (measurableSet_frequencySet p).compl]
  exact ae_iff.mp (frequencySet_ae p)

end NullProfile

end Prognostics.Borel
