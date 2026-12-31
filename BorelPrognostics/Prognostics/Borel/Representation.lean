import Prognostics.Borel.RepresentationSplit
import Prognostics.Borel.Frequency
import Prognostics.Borel.LawProduct
import Prognostics.Borel.Calculus

/-!
# Representation following universal comparison

We localize comparisons at a single empirical bias. A strict probability
reversal there makes the entire frequency event null by two finite splits
and cancellation. Conversely, one Borel diagonal lets conglomerability
combine the comparisons on the individual frequency events. This argument
uses neither a prescribed-mass theorem nor countable closure of nullity.
-/

open MeasureTheory Set

namespace Prognostics.Borel
namespace SectionOrder

variable {r : Ranking}

/-- It suffices to check nullity on pieces smaller than a fixed positive
gap of probabilities. Splitting into finitely many such pieces works also
at the endpoint biases, where a positive gap is necessarily one. -/
private theorem null_of_small_pieces (hr : SectionOrder r) {p : Bias} {A B T : Event}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hgap : bern p B < bern p A)
    (hT : MeasurableSet T)
    (hs : ∀ {X : Event}, MeasurableSet X → X ⊆ T →
      bern p X ≤ bern p A - bern p B → Null r X) : Null r T := by
  have ht : Null r (univ ∩ T) := by
    refine finite_split_of_gap measurable_even measurable_odd (μ := bern p)
      (fun hE hF => bern_even_odd p hE hF) hA hB hgap (fun X => Null r (X ∩ T)) ?_ ?_
    · intro X Y hX hY hx hy
      rw [union_inter_distrib_right]
      exact hr.null_union (hX.inter hT) (hY.inter hT) hx hy
    · intro X hX h
      exact hs (hX.inter hT) inter_subset_right ((measure_mono inter_subset_left).trans h)
  rwa [univ_inter] at ht

/-- If a comparison goes against the probability at `p` and its right
side is impossible at other biases, the frequency event for `p` is null. -/
theorem null_frequency_of_local_gap (hr : SectionOrder r) (hc : UniversalComparison r)
    {p : Bias} {A B : Event} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : r A B) (hgap : bern p B < bern p A)
    (hoff : ∀ q : Bias, q ≠ p → bern q B = 0) : Null r (frequencySet p) := by
  have hD := measurableSet_frequencySet p
  -- Outside p every subevent of its frequency test has probability zero.
  have hz : ∀ {X : Event}, X ⊆ frequencySet p → ∀ {q : Bias}, q ≠ p → bern q X = 0 := by
    intro X hX q hq
    exact measure_mono_null hX (bern_frequencySet_ne hq)
  -- Each small piece outside B can be added to B without exceeding A.
  have hT := hD.diff hB
  have hn : Null r (frequencySet p \ B) := by
    apply hr.null_of_small_pieces hA hB hgap hT
    intro X hX hsub hsmall
    have hdis : Disjoint B X := disjoint_left.mpr fun _ hb hx => (hsub hx).2 hb
    have hle : r (B ∪ X) A := by
      apply hc (hB.union hX) hA
      intro q
      apply (measure_union_le B X).trans
      by_cases hq : q = p
      · subst q
        exact (add_le_add le_rfl hsmall).trans_eq (add_tsub_cancel_of_le hgap.le)
      · rw [hoff q hq, hz (hsub.trans diff_subset) hq, zero_add]
        exact bot_le
    exact hr.null_cancel hB hX hdis (hr.trans (hB.union hX) hA hB hle hAB)
  -- The null remainder has at least the mass of the gap, so it
  -- dominates every small piece of the whole frequency event.
  have hsize : bern p A - bern p B ≤ bern p (frequencySet p \ B) := by
    apply tsub_le_iff_right.mpr
    calc
      bern p A ≤ 1 := prob_le_one
      _ = bern p (frequencySet p) := (bern_frequencySet_self p).symm
      _ ≤ bern p ((frequencySet p \ B) ∪ B) := measure_mono (by
        intro x hx
        by_cases h : x ∈ B
        · exact Or.inr h
        · exact Or.inl ⟨hx, h⟩)
      _ ≤ _ := measure_union_le _ _
  apply hr.null_of_small_pieces hA hB hgap hD
  intro X hX hsub hsmall
  refine hr.trans hX hT MeasurableSet.empty (hc hX hT ?_) hn
  intro q
  by_cases hq : q = p
  · subst q
    exact hsmall.trans hsize
  · rw [hz hsub hq]
    exact bot_le

private theorem sect_rectangle_of_mem {E D : Event} {y : Board} (hy : y ∈ D) :
    sect (even ⁻¹' E ∩ odd ⁻¹' D) y = E := by
  ext x
  simp [sect, hy]

private theorem sect_rectangle_of_notMem {E D : Event} {y : Board} (hy : y ∉ D) :
    sect (even ⁻¹' E ∩ odd ⁻¹' D) y = ∅ := by
  ext x
  simp [sect, hy]

/-- A comparison must hold numerically at every nonnull empirical bias.
An odd-coordinate frequency test first localizes both sides at that bias. -/
theorem bern_le_of_nonnull_frequency (hr : SectionOrder r) (hc : UniversalComparison r)
    {E F : Event} (hE : MeasurableSet E) (hF : MeasurableSet F) (hef : r E F)
    {p : Bias} (hp : ¬ Null r (frequencySet p)) : bern p E ≤ bern p F := by
  by_contra! hlt
  apply hp
  have hD := measurableSet_frequencySet p
  apply hr.null_frequency_of_local_gap hc
    ((measurable_even hE).inter (measurable_odd hD))
    ((measurable_even hF).inter (measurable_odd hD))
  · apply hr.cong ((measurable_even hE).inter (measurable_odd hD))
      ((measurable_even hF).inter (measurable_odd hD))
    intro y
    by_cases hy : y ∈ frequencySet p
    · rwa [sect_rectangle_of_mem hy, sect_rectangle_of_mem hy]
    · rw [sect_rectangle_of_notMem hy, sect_rectangle_of_notMem hy]
      exact hr.pos MeasurableSet.empty
  · rwa [bern_even_odd p hF hD, bern_even_odd p hE hD,
      bern_frequencySet_self, mul_one, mul_one]
  · intro q hq
    rw [bern_even_odd q hF hD, bern_frequencySet_ne hq, mul_zero]

/-- On a fixed odd board, the section is exactly the corresponding
empirical fiber of the even event. Requiring actual convergence on the even
side removes the exceptional boards assigned zero by the total estimator. -/
private def frequencyDiagonal (E : Event) : Event :=
  even ⁻¹' (E ∩ frequencyDomain) ∩ {z | estimate (even z) = estimate (odd z)}

private theorem measurable_frequencyDiagonal {E : Event} (hE : MeasurableSet E) :
    MeasurableSet (frequencyDiagonal E) :=
  (measurable_even (hE.inter measurableSet_frequencyDomain)).inter
    (measurableSet_eq_fun (measurable_estimate.comp measurable_even)
      (measurable_estimate.comp measurable_odd))

private theorem sect_frequencyDiagonal (E : Event) (y : Board) :
    sect (frequencyDiagonal E) y = E ∩ frequencySet (estimate y) := by
  rw [← biasEvent_singleton, biasEvent_eq]
  ext x
  simp [frequencyDiagonal, sect, and_assoc]
  exact fun h _ _ => h

private theorem bern_frequencyDiagonal (p : Bias) {E : Event} (hE : MeasurableSet E) :
    bern p (frequencyDiagonal E) = bern p E := by
  apply le_antisymm
  · have hsub : frequencyDiagonal E ⊆ even ⁻¹' E := fun _ hx => hx.1.1
    exact (measure_mono hsub).trans_eq (bern_even p hE)
  · have hD := measurableSet_frequencySet p
    have hsub : even ⁻¹' (E ∩ frequencySet p) ∩ odd ⁻¹' frequencySet p ⊆ frequencyDiagonal E := by
      intro z hz
      exact ⟨⟨hz.1.1, mem_frequencyDomain_iff.mpr ⟨p, hz.1.2⟩⟩,
        (estimate_of_mem_frequencySet hz.1.2).trans (estimate_of_mem_frequencySet hz.2).symm⟩
    have h := measure_mono (μ := bern p) hsub
    rwa [bern_even_odd p (hE.inter hD) hD, bern_frequencySet_self, mul_one,
      measure_inter_conull (ae_iff.mp (frequencySet_ae p))] at h

/-- Conglomerability combines the individual empirical fibers into a
single comparison without closing the null ideal under uncountable unions. -/
theorem compare_of_frequency_sections (hr : SectionOrder r) (hc : UniversalComparison r)
    {E F : Event} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : ∀ p : Bias, r (E ∩ frequencySet p) (F ∩ frequencySet p)) : r E F := by
  have he := measurable_frequencyDiagonal hE
  have hf := measurable_frequencyDiagonal hF
  apply hr.trans hE he hF (hc hE he fun p => (bern_frequencyDiagonal p hE).ge)
  refine hr.trans he hf hF (hr.cong he hf ?_) (hc hf hF fun p => (bern_frequencyDiagonal p hF).le)
  intro y
  rw [sect_frequencyDiagonal, sect_frequencyDiagonal]
  exact h (estimate y)

/-- Representation by precisely the nonnull empirical frequency events,
conditional only on the universal comparison theorem. -/
theorem represents_frequency (hr : SectionOrder r) (hc : UniversalComparison r) :
    Represents r {p : Bias | ¬ Null r (frequencySet p)} := by
  intro E F hE hF
  constructor
  · exact fun hef _ hp => hr.bern_le_of_nonnull_frequency hc hE hF hef hp
  · intro h
    apply hr.compare_of_frequency_sections hc hE hF
    intro p
    have hD := measurableSet_frequencySet p
    have he := hE.inter hD
    have hf := hF.inter hD
    by_cases hp : Null r (frequencySet p)
    · have hn : r (E ∩ frequencySet p) ∅ :=
        hr.trans he hD MeasurableSet.empty (hr.mono he hD inter_subset_right) hp
      exact hr.trans he MeasurableSet.empty hf hn (hr.pos hf)
    · apply hc he hf
      intro q
      by_cases hq : q = p
      · subst q
        rw [measure_inter_conull (ae_iff.mp (frequencySet_ae p)),
          measure_inter_conull (ae_iff.mp (frequencySet_ae p))]
        exact h p hp
      · rw [measure_mono_null inter_subset_right (bern_frequencySet_ne hq)]
        exact bot_le

theorem exists_represents (hr : SectionOrder r) (hc : UniversalComparison r) :
    ∃ P : Set Bias, Represents r P :=
  ⟨_, hr.represents_frequency hc⟩

end SectionOrder
end Prognostics.Borel
