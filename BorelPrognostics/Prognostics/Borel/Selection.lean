import Prognostics.Borel.Law
import Prognostics.Borel.SelectionNullProfile

/-!
# Weak independence selects a Bernoulli bias

The representation hypothesis is agreement on Borel comparisons. No regularity of the set
of biases is assumed. The witnesses distinguishing two biases are the events of actual
empirical convergence, including at the two endpoints.
-/

open MeasureTheory Set

namespace Prognostics.Borel

/-- Comparability of every pair of Borel events. -/
def TotalOnBorel (r : Ranking) : Prop :=
  ∀ {E F : Event}, MeasurableSet E → MeasurableSet F → r E F ∨ r F E

/-- The underlying type for literal equality of relations on the Borel σ-algebra. -/
abbrev BorelEvent := {E : Event // MeasurableSet E}

/-- Disregard the arbitrary values of a ranking outside the Borel σ-algebra. -/
def onBorel (r : Ranking) (E F : BorelEvent) : Prop := r E.val F.val

namespace Represents

variable {r s : Ranking} {P Q : Set Bias}

theorem null_iff (h : Represents r P) {E : Event} (hE : MeasurableSet E) :
    Null r E ↔ ∀ p ∈ P, bern p E = 0 := by
  unfold Null
  rw [h hE MeasurableSet.empty]
  simp

theorem nullProfile (h : Represents r P) : NullProfile r P :=
  ⟨fun hE => h.null_iff hE⟩

/-- The frequency test detects membership in the representing set one bias at a time. -/
theorem frequencySet_null_iff (h : Represents r P) (p : Bias) :
    Null r (frequencySet p) ↔ p ∉ P :=
  h.nullProfile.frequencySet_null_iff p

theorem recovered_set (h : Represents r P) :
    {p : Bias | ¬ Null r (frequencySet p)} = P :=
  h.nullProfile.recovered_set

theorem unique (hP : Represents r P) (hQ : Represents r Q) : P = Q :=
  hP.recovered_set.symm.trans hQ.recovered_set

theorem eq_onBorel_iff (hP : Represents r P) (hQ : Represents s Q) :
    onBorel r = onBorel s ↔ P = Q := by
  constructor
  · intro he
    apply hP.unique
    intro E F hE hF
    have hrs : r E F = s E F := congrFun (congrFun he ⟨E, hE⟩) ⟨F, hF⟩
    exact (iff_of_eq hrs).trans (hQ hE hF)
  · rintro rfl
    funext E F
    exact propext ((hP E.property F.property).trans (hQ E.property F.property).symm)

/-- The order on the representing sets is reversed, even if we only test nullity. -/
theorem null_inclusion_iff (hP : Represents r P) (hQ : Represents s Q) :
    (∀ {E : Event}, MeasurableSet E → Null r E → Null s E) ↔ Q ⊆ P := by
  constructor
  · intro hi q hq
    by_contra h
    exact (hQ.frequencySet_null_iff q).mp
      (hi (measurableSet_frequencySet q) ((hP.frequencySet_null_iff q).mpr h)) hq
  · intro h E hE h₀
    exact (hQ.null_iff hE).mpr (fun q hq => (hP.null_iff hE).mp h₀ q (h hq))

theorem inclusion_iff (hP : Represents r P) (hQ : Represents s Q) :
    (∀ {E F : Event}, MeasurableSet E → MeasurableSet F → r E F → s E F) ↔ Q ⊆ P := by
  constructor
  · intro hi
    exact (hP.null_inclusion_iff hQ).mp fun hE => hi hE MeasurableSet.empty
  · intro h E F hE hF hef
    exact (hQ hE hF).mpr (fun q hq => (hP hE hF).mp hef q (h hq))

theorem nontrivial_iff (h : Represents r P) :
    (¬ Null r univ) ↔ P.Nonempty :=
  h.nullProfile.nontrivial_iff

theorem indiscriminate_iff (h : Represents r P) :
    (∀ {E F : Event}, MeasurableSet E → MeasurableSet F → r E F) ↔ P = ∅ := by
  constructor
  · intro hi
    exact Set.not_nonempty_iff_eq_empty.mp fun hp =>
      (h.nontrivial_iff.mpr hp) (hi MeasurableSet.univ MeasurableSet.empty)
  · intro hp E F hE hF
    rw [h hE hF, hp]
    simp

/-- Weak independence fails as soon as two different biases occur. The empty set of biases
gives the indiscriminate relation, for which weak independence holds. -/
theorem weakIndependence_iff (h : Represents r P) :
    WeakIndependence r ↔ P.Subsingleton :=
  h.nullProfile.weakIndependence_iff

/-- Two distinct represented biases yield incomparable frequency tests. -/
theorem not_le_frequencySet (h : Represents r P) {p q : Bias} (hp : p ∈ P) (hpq : p ≠ q) :
    ¬ r (frequencySet p) (frequencySet q) := by
  intro hle
  have hbad := (h (measurableSet_frequencySet p) (measurableSet_frequencySet q)).mp hle p hp
  rw [bern_frequencySet_self, bern_frequencySet_ne hpq] at hbad
  exact not_le_of_gt zero_lt_one hbad

theorem total_iff (h : Represents r P) :
    TotalOnBorel r ↔ P.Subsingleton := by
  constructor
  · intro ht p hp q hq
    by_contra hpq
    exact (ht (measurableSet_frequencySet p) (measurableSet_frequencySet q)).elim
      (h.not_le_frequencySet hp hpq) (h.not_le_frequencySet hq (Ne.symm hpq))
  · intro hs E F hE hF
    rcases hs.eq_empty_or_singleton with hem | ⟨p, rfl⟩
    · exact Or.inl (h.indiscriminate_iff.mpr hem hE hF)
    · rw [h hE hF, h hF hE]
      simpa using le_total (bern p E) (bern p F)

theorem weakIndependence_iff_total (h : Represents r P) :
    WeakIndependence r ↔ TotalOnBorel r :=
  h.weakIndependence_iff.trans h.total_iff.symm

theorem prognostic_iff_singleton (h : Represents r P) :
    Prognostic r ↔ ∃ p : Bias, P = {p} := by
  constructor
  · intro hr
    obtain ⟨p, hp⟩ := h.nontrivial_iff.mp hr.nontrivial
    exact ⟨p, (h.weakIndependence_iff.mp hr.wi).eq_singleton_of_mem hp⟩
  · rintro ⟨p, rfl⟩
    exact h.prognostic

theorem existsUnique_bias (h : Represents r P) (hr : Prognostic r) :
    ∃! p : Bias, Represents r {p} := by
  obtain ⟨p, rfl⟩ := h.prognostic_iff_singleton.mp hr
  exact ⟨p, h, fun _ hq => Set.singleton_eq_singleton_iff.mp (hq.unique h)⟩

theorem singleton_iff (h : Represents r P) :
    (WeakIndependence r ∧ ¬ Null r univ) ↔ ∃ p : Bias, P = {p} :=
  h.nullProfile.singleton_iff

theorem singleton_comparison {p : Bias} (h : Represents r {p}) {E F : Event}
    (hE : MeasurableSet E) (hF : MeasurableSet F) :
    r E F ↔ bern p E ≤ bern p F := by
  rw [h hE hF]
  simp

theorem singleton_null_iff {p : Bias} (h : Represents r {p}) {E : Event}
    (hE : MeasurableSet E) : Null r E ↔ bern p E = 0 :=
  h.nullProfile.singleton_null_iff hE

theorem singleton_frequency_conull {p : Bias} (h : Represents r {p}) :
    Null r (frequencySet p)ᶜ :=
  h.nullProfile.singleton_frequency_conull

theorem singleton_frequency_iff {p : Bias} (h : Represents r {p}) (q : Bias) :
    ¬ Null r (frequencySet q) ↔ q = p := by
  simp [h.frequencySet_null_iff]

end Represents

theorem profileOrder_onBorel_injective :
    Function.Injective (fun P => onBorel (profileOrder P)) :=
  fun P Q => (Represents.eq_onBorel_iff (profileOrder_represents P) (profileOrder_represents Q)).mp

theorem bernOrder_onBorel_injective :
    Function.Injective (fun p => onBorel (bernOrder p)) :=
  fun p q h => Set.singleton_eq_singleton_iff.mp
    ((Represents.eq_onBorel_iff (bernOrder_represents p) (bernOrder_represents q)).mp h)

/-- Exact selection theorem for arbitrary intersections of Bernoulli comparisons. -/
theorem profileOrder_selection (P : Set Bias) :
    (WeakIndependence (profileOrder P) ↔ P.Subsingleton) ∧
    ((WeakIndependence (profileOrder P) ∧ ¬ Null (profileOrder P) univ) ↔
      ∃ p : Bias, P = {p}) :=
  ⟨Represents.weakIndependence_iff (profileOrder_represents P),
   Represents.singleton_iff (profileOrder_represents P)⟩

end Prognostics.Borel
