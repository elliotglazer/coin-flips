import Prognostics.Borel.Representation
import Prognostics.Borel.Selection
import Prognostics.Borel.LawKernel

/-!
# Recovering the entire comparison from null events

A single empirical test detects each comparison. Its defining set of biases
is Borel, even though the representing set need not be. On Borel events
the order of inclusion of section preorders is the reverse order on sets
of biases once universal comparison is available.
-/

open Set MeasureTheory
namespace Prognostics.Borel

variable {r : Ranking} {P : Set Bias}

namespace Represents

theorem null_biasEvent_iff_disjoint (h : Represents r P) {D : Set Bias}
    (hD : MeasurableSet D) : Null r (biasEvent D) ↔ Disjoint D P := by
  rw [h.null_iff (measurableSet_biasEvent hD), Set.disjoint_left]
  constructor
  · intro hn p hp hP
    exact one_ne_zero ((bern_biasEvent_of_mem hp).symm.trans (hn p hP))
  · intro hd p hp
    exact bern_biasEvent_of_notMem (fun hmem => hd hmem hp)

/-- The empirical test of a strict reverse inequality detects precisely
the comparisons excluded by the representing biases. -/
theorem compare_iff_null_biasEvent (h : Represents r P) {E F : Event}
    (hE : MeasurableSet E) (hF : MeasurableSet F) :
    r E F ↔ Null r (biasEvent {p : Bias | bern p F < bern p E}) := by
  have hD := measurableSet_lt (measurable_bern_apply hF) (measurable_bern_apply hE)
  rw [h hE hF, h.null_biasEvent_iff_disjoint hD, Set.disjoint_left]
  exact ⟨fun he _ hlt hp => not_lt_of_ge (he _ hp) hlt,
    fun hn p hp => le_of_not_gt (fun hlt => hn hlt hp)⟩

/-- The analogous equality test uses just one null comparison as well. -/
theorem tied_iff_null_biasEvent (h : Represents r P) {E F : Event}
    (hE : MeasurableSet E) (hF : MeasurableSet F) :
    Tied r E F ↔ Null r (biasEvent {p : Bias | bern p E ≠ bern p F}) := by
  have hD : MeasurableSet {p : Bias | bern p E ≠ bern p F} :=
    (measurableSet_eq_fun (measurable_bern_apply hE) (measurable_bern_apply hF)).compl
  rw [Tied, h hE hF, h hF hE, h.null_biasEvent_iff_disjoint hD, Set.disjoint_left]
  constructor
  · rintro ⟨hef, hfe⟩ p hne hp
    exact hne (le_antisymm (hef p hp) (hfe p hp))
  · intro hn
    have he (p) (hp : p ∈ P) : bern p E = bern p F :=
      of_not_not (fun hne => hn hne hp)
    exact ⟨fun p hp => (he p hp).le, fun p hp => (he p hp).ge⟩

end Represents

/-- Reconstruction from the null ideal in the form of the manuscript. -/
theorem SectionOrder.compare_iff_null_biasEvent (hr : SectionOrder r)
    (hc : UniversalComparison r) {E F : Event}
    (hE : MeasurableSet E) (hF : MeasurableSet F) :
    r E F ↔ Null r (biasEvent {p : Bias | bern p F < bern p E}) :=
  Represents.compare_iff_null_biasEvent (hr.represents_frequency hc) hE hF

/-- Literal relations on the Borel event algebra, ordered by inclusion. -/
abbrev BorelSectionOrder :=
  {R : BorelEvent → BorelEvent → Prop // ∃ s : Ranking, SectionOrder s ∧ onBorel s = R}

/-- The Borel section order associated to any set of biases. -/
def profileSection (P : Set Bias) : BorelSectionOrder :=
  ⟨onBorel (profileOrder P), profileOrder P, Represents.sectionOrder (profileOrder_represents P),
    rfl⟩

/-- Recover the set of biases using just comparisons with the empty event. -/
def recoverBiases (R : BorelSectionOrder) : Set Bias :=
  {p : Bias | ¬ R.val ⟨frequencySet p, measurableSet_frequencySet p⟩ ⟨∅, MeasurableSet.empty⟩}

theorem recoverBiases_profileSection (P : Set Bias) : recoverBiases (profileSection P) = P :=
  Represents.recovered_set (profileOrder_represents P)

theorem profileSection_le_iff {P Q : Set Bias} :
    profileSection P ≤ profileSection Q ↔ Q ⊆ P := by
  constructor
  · intro h
    apply (Represents.inclusion_iff (profileOrder_represents P) (profileOrder_represents Q)).mp
    intro E F hE hF
    exact h ⟨E, hE⟩ ⟨F, hF⟩
  · intro h E F hEF q hq
    exact hEF q (h hq)

/-- Universal comparison identifies Borel section orders with the order
dual of the entire powerset of biases. The inverse is the singleton test. -/
def sectionOrderAntiIso (hc : ∀ s : Ranking, SectionOrder s → UniversalComparison s) :
    (Set Bias)ᵒᵈ ≃o BorelSectionOrder where
  toFun P := profileSection (OrderDual.ofDual P)
  invFun R := OrderDual.toDual (recoverBiases R)
  left_inv P := congrArg OrderDual.toDual (recoverBiases_profileSection (OrderDual.ofDual P))
  right_inv := by
    rintro ⟨_, s, hs, rfl⟩
    apply Subtype.ext
    exact (Represents.eq_onBorel_iff (profileOrder_represents _)
      (hs.represents_frequency (hc s hs))).mpr rfl
  map_rel_iff' := profileSection_le_iff

end Prognostics.Borel
