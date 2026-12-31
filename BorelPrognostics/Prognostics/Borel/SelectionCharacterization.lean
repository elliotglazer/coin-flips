import Prognostics.Borel.Selection
import Prognostics.Borel.Representation

/-!
# The Bernoulli characterization following universal comparison

The pointwise theorems take the comparison principle only for the ranking in question.
The two bijection statements keep this structural input explicit for their target classes.
The maps restrict to Borel events, so arbitrary extensions to non-Borel sets are immaterial.
-/

open Set

namespace Prognostics.Borel

variable {r : Ranking}

theorem SectionOrder.existsUnique_represents (hr : SectionOrder r) (hc : UniversalComparison r) :
    ∃! P : Set Bias, Represents r P :=
  ⟨_, hr.represents_frequency hc, fun _ hQ => hQ.unique (hr.represents_frequency hc)⟩

theorem Prognostic.existsUnique_bias (hr : Prognostic r) (hc : UniversalComparison r) :
    ∃! p : Bias, Represents r {p} :=
  Represents.existsUnique_bias (hr.toSectionOrder.represents_frequency hc) hr

/-- The conclusion of the main theorem, written directly in terms of probabilities. -/
theorem Prognostic.bernoulli_characterization (hr : Prognostic r) (hc : UniversalComparison r) :
    ∃! p : Bias, ∀ {E F : Event}, MeasurableSet E → MeasurableSet F →
      (r E F ↔ bern p E ≤ bern p F) := by
  obtain ⟨p, hp, hu⟩ := hr.existsUnique_bias hc
  refine ⟨p, fun hE hF => hp.singleton_comparison hE hF, ?_⟩
  intro q hq
  apply hu
  intro E F hE hF
  rw [hq hE hF]
  simp

/-- The unique nonnull frequency event is conull and identifies the probability law
and the entire null ideal. -/
theorem Prognostic.empirical_bias (hr : Prognostic r) (hc : UniversalComparison r) :
    ∃ p : Bias, Represents r {p} ∧
      (∀ q : Bias, ¬ Null r (frequencySet q) ↔ q = p) ∧
      Null r (frequencySet p)ᶜ ∧
      ∀ {E : Event}, MeasurableSet E → (Null r E ↔ bern p E = 0) := by
  obtain ⟨p, hp, _⟩ := hr.existsUnique_bias hc
  exact ⟨p, hp, hp.singleton_frequency_iff, hp.singleton_frequency_conull,
    fun hE => hp.singleton_null_iff hE⟩

theorem SectionOrder.weakIndependence_iff_total (hr : SectionOrder r)
    (hc : UniversalComparison r) : WeakIndependence r ↔ TotalOnBorel r :=
  Represents.weakIndependence_iff_total (hr.represents_frequency hc)

/-- Removing nontriviality adds exactly the indiscriminate preorder. -/
theorem SectionOrder.weakIndependence_iff_cases (hr : SectionOrder r)
    (hc : UniversalComparison r) :
    WeakIndependence r ↔
      (∀ {E F : Event}, MeasurableSet E → MeasurableSet F → r E F) ∨
      (∃! p : Bias, Represents r {p}) := by
  have h : Represents r {p : Bias | ¬ Null r (frequencySet p)} := hr.represents_frequency hc
  constructor
  · intro hw
    rcases (h.weakIndependence_iff.mp hw).eq_empty_or_singleton with hem | hs
    · exact Or.inl (h.indiscriminate_iff.mpr hem)
    · exact Or.inr (h.existsUnique_bias (h.prognostic_iff_singleton.mpr hs))
  · rintro (hi | ⟨p, hp, _⟩)
    · apply h.weakIndependence_iff.mpr
      rw [h.indiscriminate_iff.mp hi]
      exact Set.subsingleton_empty
    · exact hp.prognostic.wi

/-- Weak independence, total comparability and single-bias representation coincide. -/
theorem SectionOrder.nontrivial_equivalences (hr : SectionOrder r)
    (hc : UniversalComparison r) (hn : ¬ Null r univ) :
    (WeakIndependence r ↔ TotalOnBorel r) ∧
    (TotalOnBorel r ↔ ∃! p : Bias, Represents r {p}) := by
  have ht := hr.weakIndependence_iff_total hc
  refine ⟨ht, ?_, ?_⟩
  · intro ht'
    exact (show Prognostic r from ⟨hr, hn, ht.mpr ht'⟩).existsUnique_bias hc
  · rintro ⟨p, hp, _⟩
    exact ht.mp hp.prognostic.wi

/-- All Borel comparisons are recovered from the null ideal. -/
theorem SectionOrder.eq_onBorel_iff_null {s : Ranking} (hr : SectionOrder r)
    (hs : SectionOrder s) (hc : UniversalComparison r) (hd : UniversalComparison s) :
    onBorel r = onBorel s ↔
      ∀ {E : Event}, MeasurableSet E → (Null r E ↔ Null s E) := by
  constructor
  · intro he E hE
    exact iff_of_eq (congrFun (congrFun he ⟨E, hE⟩) ⟨∅, MeasurableSet.empty⟩)
  · intro hn
    apply (Represents.eq_onBorel_iff (hr.represents_frequency hc) (hs.represents_frequency hd)).mpr
    ext p
    exact not_congr (hn (measurableSet_frequencySet p))

/-- The assignment from bias sets to Borel section preorders is bijective under the
structural comparison theorem for section preorders. -/
theorem profileOrder_bijOn (hc : ∀ s : Ranking, SectionOrder s → UniversalComparison s) :
    Set.BijOn (fun P => onBorel (profileOrder P)) univ (onBorel '' {s | SectionOrder s}) := by
  refine ⟨fun P _ => ⟨_, Represents.sectionOrder (profileOrder_represents P), rfl⟩,
    profileOrder_onBorel_injective.injOn, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  change SectionOrder s at hs
  obtain ⟨P, hp⟩ := hs.exists_represents (hc s hs)
  exact ⟨P, mem_univ _, (Represents.eq_onBorel_iff (profileOrder_represents P) hp).mpr rfl⟩

/-- The bias parametrization of prognostics is bijective on Borel events. For
surjectivity it suffices to assume universal comparison for prognostics alone. -/
theorem bernOrder_bijOn (hc : ∀ s : Ranking, Prognostic s → UniversalComparison s) :
    Set.BijOn (fun p => onBorel (bernOrder p)) univ (onBorel '' {s | Prognostic s}) := by
  refine ⟨fun p _ => ⟨_, Represents.prognostic (bernOrder_represents p), rfl⟩,
    bernOrder_onBorel_injective.injOn, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  change Prognostic s at hs
  obtain ⟨p, hp, _⟩ := hs.existsUnique_bias (hc s hs)
  exact ⟨p, mem_univ _, (Represents.eq_onBorel_iff (bernOrder_represents p) hp).mpr rfl⟩

/-- Universal Bernoulli comparison is the intersection of the section preorders. -/
theorem minimum_sectionOrder (hc : ∀ s : Ranking, SectionOrder s → UniversalComparison s)
    {E F : Event} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    (∀ s : Ranking, SectionOrder s → s E F) ↔ ∀ p : Bias, bern p E ≤ bern p F :=
  ⟨fun h p => h (bernOrder p) (bern_prognostic p).toSectionOrder,
    fun h s hs => hc s hs hE hF h⟩

theorem minimum_null_ideal (hc : ∀ s : Ranking, SectionOrder s → UniversalComparison s)
    {E : Event} (hE : MeasurableSet E) :
    (∀ s : Ranking, SectionOrder s → Null s E) ↔ ∀ p : Bias, bern p E = 0 := by
  unfold Null
  rw [minimum_sectionOrder hc hE MeasurableSet.empty]
  simp

end Prognostics.Borel
