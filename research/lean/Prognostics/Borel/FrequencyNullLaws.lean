import Prognostics.Borel.FrequencyExchangeable
import Prognostics.Borel.SelectionNullProfile
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Analysis.Real.Cardinality

/-!
# Which Bernoulli null ideals come from one probability law?

A family of biases admits such a law exactly when the family is nonempty
and countable. Necessity holds even without exchangeability. Sufficiency
uses a mixing probability that gives positive mass to every listed bias.
This is a statement about null events, independently of the other comparisons.
-/

open Set MeasureTheory
noncomputable section
namespace Prognostics.Borel

/-- An s-finite measure charges at most countably many empirical fibers. -/
theorem countable_positive_frequencySet (μ : Measure Board) [SFinite μ] :
    {p : Bias | 0 < μ (frequencySet p)}.Countable :=
  Measure.countable_meas_pos_of_disjoint_iUnion measurableSet_frequencySet
    (fun _ _ hpq => frequencySet_disjoint hpq)

namespace NullProfile

variable {r : Ranking} {P : Set Bias}

/-- Every s-finite law inducing the null ideal must charge all biases in the profile. -/
theorem countable_of_law (h : NullProfile r P) (μ : Measure Board) [SFinite μ]
    (hμ : ∀ {E : Event}, MeasurableSet E → (Null r E ↔ μ E = 0)) : P.Countable := by
  apply (countable_positive_frequencySet μ).mono
  intro p hp
  change 0 < μ (frequencySet p)
  apply pos_iff_ne_zero.mpr
  intro hz
  exact (h.frequencySet_null_iff p).mp ((hμ (measurableSet_frequencySet p)).mpr hz) hp

theorem exists_exchangeable_of_countable (h : NullProfile r P)
    (hc : P.Countable) (hne : P.Nonempty) :
    ∃ μ : Measure Board, IsProbabilityMeasure μ ∧ Exchangeable μ ∧
      ∀ {E : Event}, MeasurableSet E → (Null r E ↔ μ E = 0) := by
  letI : Countable P := hc.to_subtype
  letI : Nonempty P := hne.to_subtype
  letI : NeZero (Measure.count : Measure P) := ⟨Measure.count_ne_zero''⟩
  let ν := (Measure.count : Measure P).toFinite
  let ξ := ν.map (fun p : P => p.val)
  haveI : IsProbabilityMeasure ξ :=
    Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable
  have hi : IsProbabilityMeasure (ξ.bind bern) := ⟨(bind_bern_univ ξ).trans measure_univ⟩
  refine ⟨ξ.bind bern, hi, exchangeable_bind_bern _, ?_⟩
  intro E hE
  rw [h.null_iff hE, bind_bern_zero_iff ξ hE]
  have hm : MeasurableSet {p : Bias | bern p E = 0} :=
    measurableSet_eq_fun (measurable_bern_apply hE) measurable_const
  rw [show ξ = ν.map (fun p : P => p.val) from rfl,
    ae_map_iff measurable_subtype_coe.aemeasurable hm]
  simp only [ν, ae_toFinite, Measure.ae_count_iff]
  exact ⟨fun he p => he p p.property, fun he p hp => he ⟨p, hp⟩⟩

theorem exists_law_iff (h : NullProfile r P) :
    (∃ μ : Measure Board, IsProbabilityMeasure μ ∧
      ∀ {E : Event}, MeasurableSet E → (Null r E ↔ μ E = 0)) ↔
    P.Countable ∧ P.Nonempty := by
  constructor
  · rintro ⟨μ, hμ, hn⟩
    refine ⟨h.countable_of_law μ hn, h.nontrivial_iff.mp ?_⟩
    intro hz
    exact one_ne_zero ((measure_univ (μ := μ)).symm.trans ((hn .univ).mp hz))
  · rintro ⟨hc, hne⟩
    obtain ⟨μ, hμ, _, hn⟩ := h.exists_exchangeable_of_countable hc hne
    exact ⟨μ, hμ, hn⟩

theorem exists_exchangeable_iff (h : NullProfile r P) :
    (∃ μ : Measure Board, IsProbabilityMeasure μ ∧ Exchangeable μ ∧
      ∀ {E : Event}, MeasurableSet E → (Null r E ↔ μ E = 0)) ↔
    P.Countable ∧ P.Nonempty := by
  constructor
  · rintro ⟨μ, hμ, _, hn⟩
    exact h.exists_law_iff.mp ⟨μ, hμ, hn⟩
  · exact fun hP => h.exists_exchangeable_of_countable hP.1 hP.2

end NullProfile

/-- Every s-finite reference law misses an entire Bernoulli component. -/
theorem exists_null_frequencySet (μ : Measure Board) [SFinite μ] :
    ∃ p : Bias, μ (frequencySet p) = 0 ∧ bern p (frequencySet p) = 1 := by
  by_contra hn
  have hc : (Icc (0 : ℝ) 1).Countable := by
    apply ((countable_positive_frequencySet μ).image (fun p : Bias => p.val)).mono
    intro x hx
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    change 0 < μ (frequencySet ⟨x, hx⟩)
    exact pos_iff_ne_zero.mpr fun hz => hn ⟨_, hz, bern_frequencySet_self _⟩
  exact (show ¬ (1 : ℝ) ≤ 0 from not_le_of_gt zero_lt_one) (by simpa using hc)

theorem no_sfinite_universal_null_law (μ : Measure Board) [SFinite μ] :
    ¬ (∀ E : Event, MeasurableSet E → (μ E = 0 ↔ ∀ p : Bias, bern p E = 0)) := by
  intro h
  obtain ⟨p, hp, hfull⟩ := exists_null_frequencySet μ
  exact one_ne_zero (hfull.symm.trans ((h _ (measurableSet_frequencySet p)).mp hp p))

end Prognostics.Borel
