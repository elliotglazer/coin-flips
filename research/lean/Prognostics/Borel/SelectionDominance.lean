import Prognostics.Borel.Selection
import Prognostics.Borel.SelectionLimit
import Prognostics.Borel.SelectionTrials

/-!
# Probability bounds before full representation

A reversal at one bias gives a threshold between the two probabilities.
Repetition preserves the ranking by conglomerability, but the two empirical
means eventually fall on opposite sides of that threshold. The comparison
of cutoffs rules this out.

This proves the necessary half of the probability characterization from
universal nullity alone. It does not use expansion or a matching theorem.
-/

open Set MeasureTheory Filter

namespace Prognostics.Borel

variable {r : Ranking} {P : Set Bias}

/-- Every ranking comparison holds numerically at each bias represented by the null ideal. -/
theorem NullProfile.bern_le (h : NullProfile r P) (hr : SectionOrder r)
    {E F : Event} (hE : MeasurableSet E) (hF : MeasurableSet F) (hef : r E F)
    {p : Bias} (hp : p ∈ P) : bern p E ≤ bern p F := by
  by_contra! hgt
  have hreal : (bern p).real F < (bern p).real E :=
    (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr hgt
  obtain ⟨t, hft, hte⟩ := exists_between hreal
  apply h.no_eventual_reversal hr (fun n => Trial.measurable_above (fun _ => hE) n t)
    (fun n => Trial.measurable_above (fun _ => hF) n t)
    (fun n => Trial.comparison hr hE hF hef n t) hp
  filter_upwards [Trial.mean_tendsto p hE, Trial.mean_tendsto p hF] with x he hf
  filter_upwards [he.eventually (Ioi_mem_nhds hte), hf.eventually (Iio_mem_nhds hft)]
    with n hen hfn
  exact ⟨hen, not_lt_of_ge (le_of_lt hfn)⟩

/-- In fact the biases respecting the order coincide with the ones representing its
null ideal. This only asserts a one-sided implication for comparisons. -/
theorem NullProfile.mem_iff_respects (h : NullProfile r P) (hr : SectionOrder r)
    (p : Bias) :
    p ∈ P ↔ ∀ {E F : Event}, MeasurableSet E → MeasurableSet F →
      r E F → bern p E ≤ bern p F := by
  constructor
  · intro hp E F hE hF hle
    exact h.bern_le hr hE hF hle hp
  · intro hle
    by_contra hp
    have hn := (h.frequencySet_null_iff p).mpr hp
    have ht := hle (measurableSet_frequencySet p) MeasurableSet.empty hn
    rw [bern_frequencySet_self, measure_empty] at ht
    exact not_le_of_gt zero_lt_one ht

theorem SectionOrder.respects_iff_nonnull (hr : SectionOrder r) (hu : UniversalNullity r)
    (p : Bias) :
    (∀ {E F : Event}, MeasurableSet E → MeasurableSet F → r E F → bern p E ≤ bern p F) ↔
      ¬ Null r (frequencySet p) :=
  ((hr.nullProfile_of_universalNullity hu).mem_iff_respects hr p).symm

/-- A unique Bernoulli law respects every comparison. The converse implication,
which says the order makes every comparison valid under that law, is separate. -/
theorem Prognostic.existsUnique_respecting_bias (hr : Prognostic r)
    (hu : UniversalNullity r) :
    ∃! p : Bias, ∀ {E F : Event}, MeasurableSet E → MeasurableSet F →
      r E F → bern p E ≤ bern p F := by
  obtain ⟨p, hp, _⟩ := hr.existsUnique_nullProfile hu
  exact ⟨p, (hp.mem_iff_respects hr.toSectionOrder p).mp (mem_singleton p),
    fun q hq => (hp.mem_iff_respects hr.toSectionOrder q).mpr hq⟩

/-- Total comparability already implies weak independence under universal nullity. -/
theorem SectionOrder.weakIndependence_of_total (hr : SectionOrder r)
    (hu : UniversalNullity r) (ht : TotalOnBorel r) : WeakIndependence r := by
  have h := hr.nullProfile_of_universalNullity hu
  apply h.weakIndependence_iff.mpr
  intro p hp q hq
  by_contra hpq
  have mp := measurableSet_frequencySet p
  have mq := measurableSet_frequencySet q
  rcases ht mp mq with hl | hl
  · have hb := h.bern_le hr mp mq hl hp
    rw [bern_frequencySet_self, bern_frequencySet_ne hpq] at hb
    exact not_le_of_gt zero_lt_one hb
  · have hb := h.bern_le hr mq mp hl hq
    rw [bern_frequencySet_self, bern_frequencySet_ne (Ne.symm hpq)] at hb
    exact not_le_of_gt zero_lt_one hb

/-- At endpoint biases, inclusion modulo the common null ideal is sufficient even for
the converse, so no matching assumption is needed for this case. -/
theorem NullProfile.represents_of_endpoints (h : NullProfile r P) (hr : SectionOrder r)
    (hP : ∀ p ∈ P, p.val = 0 ∨ p.val = 1) : Represents r P := by
  intro E F hE hF
  constructor
  · intro hef p hp
    exact h.bern_le hr hE hF hef hp
  · intro hle
    have hD := hE.diff hF
    have hn : Null r (E \ F) := by
      apply (h.null_iff hD).mpr
      intro p hp
      rcases bern_endpoint (hP p hp) E with he | he
      · exact measure_mono_null diff_subset he
      · have hf : bern p F = 1 := le_antisymm prob_le_one (he.ge.trans (hle p hp))
        exact measure_mono_null (show E \ F ⊆ Fᶜ from fun _ hx => hx.2)
          ((prob_compl_eq_zero_iff hF).mpr hf)
    refine hr.trans hE (hF.union hD) hF (hr.mono hE (hF.union hD) ?_) (hr.null_absorb hF hD hn).1
    intro x hx
    by_cases hy : x ∈ F
    · exact Or.inl hy
    · exact Or.inr ⟨hx, hy⟩

/-- Under total comparability an unequal pair of probabilities fixes the direction
of comparison, without requiring the converse for pairs of equal probability. -/
theorem NullProfile.compare_of_ne {p : Bias} (h : NullProfile r {p}) (hr : SectionOrder r)
    (ht : TotalOnBorel r) {E F : Event} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hne : bern p E ≠ bern p F) :
    r E F ↔ bern p E ≤ bern p F := by
  refine ⟨fun hle => h.bern_le hr hE hF hle (mem_singleton p), ?_⟩
  intro hle
  exact (ht hE hF).resolve_right fun hfe =>
    hne (le_antisymm hle (h.bern_le hr hF hE hfe (mem_singleton p)))

end Prognostics.Borel
