import Prognostics.Borel.NullConsequences

/-!
# Weak independence and the Fubini property of the null ideal

For an arbitrary section order, a frozen odd board determines which
Bernoulli measure to use on its even section. For a weakly independent
order, the ranking's own null ideal can be used on both levels of the
test. Conversely, applying that test to rectangles gives weak independence.
-/

open Set MeasureTheory Filter
noncomputable section
namespace Prognostics.Borel

/-- A fixed law gives the event zero mass exactly when the exceptional
odd boards have zero mass. The estimator only needs to be correct almost
everywhere for the law in question. -/
theorem bern_zero_iff_badSections {e : Board → Bias} {p : Bias}
    (he : ∀ᵐ y ∂bern p, e y = p) {E : Event} (hE : MeasurableSet E) :
    bern p E = 0 ↔ bern p (badSections e E) = 0 := by
  have hm : Measurable (fun y => bern p (sect E y)) :=
    measurable_measure_prodMk_right (measurable_interleave hE)
  rw [bern_eq_lintegral_sect p hE, lintegral_eq_zero_iff hm]
  refine ⟨fun h => badSections_null he h, ?_⟩
  intro hz
  have h : ∀ᵐ y ∂bern p, bern (e y) (sect E y) = 0 := ae_iff.mpr hz
  filter_upwards [he, h] with y hy h₀
  rw [hy] at h₀
  exact h₀

/-- Frozen odd boards whose even section is nonnull in the ranking. -/
def nonnullSections (r : Ranking) (E : Event) : Event :=
  {y | ¬ Null r (sect E y)}

/-- The exceptional set is Borel, and the event is null exactly when
almost all sections are null in the same sense. -/
def NullFubini (r : Ranking) : Prop :=
  ∀ {E : Event}, MeasurableSet E → MeasurableSet (nonnullSections r E) ∧
    (Null r E ↔ Null r (nonnullSections r E))

variable {r : Ranking}

theorem NullProfile.singleton_fubini {p : Bias} (hp : NullProfile r {p}) :
    NullFubini r := by
  intro E hE
  have he : nonnullSections r E = badSections (fun _ => p) E := by
    ext y
    exact not_congr (hp.singleton_null_iff (measurableSet_sect hE y))
  rw [he]
  have hm := measurableSet_badSections measurable_bern
    (show Measurable (fun _ : Board => p) from measurable_const) hE
  refine ⟨hm, ?_⟩
  rw [hp.singleton_null_iff hE, hp.singleton_null_iff hm]
  exact bern_zero_iff_badSections (e := fun _ => p) (ae_of_all _ fun _ => rfl) hE

namespace SectionOrder
variable (hr : SectionOrder r)
include hr

/-- The bias-dependent form of the null-section test works even if the
ranking admits several distinct biases. -/
theorem null_iff_badSections {E : Event} (hE : MeasurableSet E) :
    Null r E ↔ Null r (badSections estimate E) := by
  rw [hr.nullProfile.null_iff hE, hr.nullProfile.null_iff
    (measurableSet_badSections measurable_bern measurable_estimate hE)]
  exact forall_congr' fun p => forall_congr' fun _ => bern_zero_iff_badSections (estimate_ae p) hE

theorem nullFubini_of_weakIndependence (hw : WeakIndependence r) : NullFubini r := by
  have hp := hr.nullProfile
  rcases (hp.weakIndependence_iff.mp hw).eq_empty_or_singleton with he | ⟨p, he⟩
  · rw [he] at hp
    have hn {E : Event} (hm : MeasurableSet E) : Null r E :=
      (hp.null_iff hm).mpr (fun _ h => h.elim)
    intro E hE
    have hnull : nonnullSections r E = ∅ := eq_empty_of_forall_notMem fun y hy =>
      hy (hn (measurableSet_sect hE y))
    rw [hnull]
    exact ⟨MeasurableSet.empty, iff_of_true (hn hE) (hn MeasurableSet.empty)⟩
  · rw [he] at hp
    intro E hE
    exact hp.singleton_fubini hE

/-- Rectangles already force weak independence from the qualitative
Fubini property. -/
theorem weakIndependence_of_nullFubini (hf : NullFubini r) : WeakIndependence r := by
  intro E F hE hF hnull
  by_cases hn : Null r E
  · exact Or.inl ((hr.null_pullback_iff NullSupport.ev_inj hE).mpr hn)
  let R := even ⁻¹' E ∩ odd ⁻¹' F
  obtain ⟨hm, he⟩ := hf ((measurable_even hE).inter (measurable_odd hF))
  have hsub : F ⊆ nonnullSections r R := by
    intro y hy hz
    have hsect : sect R y = E := by
      ext x
      simp [R, sect, hy]
    exact hn (hsect ▸ (show Null r (sect R y) from hz))
  exact Or.inr ((hr.null_pullback_iff NullSupport.od_inj hF).mpr
    (hr.null_mono hF hm hsub (he.mp hnull)))

theorem weakIndependence_iff_nullFubini : WeakIndependence r ↔ NullFubini r :=
  ⟨hr.nullFubini_of_weakIndependence, hr.weakIndependence_of_nullFubini⟩

end SectionOrder

theorem Prognostic.nullFubini (hr : Prognostic r) : NullFubini r :=
  hr.toSectionOrder.nullFubini_of_weakIndependence hr.wi

end Prognostics.Borel
