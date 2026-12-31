import Prognostics.Borel.MatchingLimit
import Prognostics.Borel.MatchingSplit

/-!
# From uniform expansion to one matching for every bias

Double the expanding family by the pair exchange and adjoin inverses. The same
symmetric set of labels then works for any two parts whose translates cover almost
all boards. We only impose hypotheses at interior biases.
-/

open MeasureTheory Set
open scoped Classical ENNReal
noncomputable section
namespace Prognostics.Borel.Matching

theorem neighborhood_meas (W : Finset Move) {Y : Event} (hY : MeasurableSet Y) :
    MeasurableSet (neighborhood W Y) :=
  MeasurableSet.biUnion W.countable_toSet fun π _ => hY.preimage (measurable_rho π)

def double (Q : Finset Move) : Finset Move :=
  Q ∪ Q.image (fun π => π.trans exchange)

def labels (Q : Finset Move) : Finset Move :=
  double Q ∪ (double Q).image (fun π => π.symm)

theorem labels_symm (Q : Finset Move) (π : Move) (hπ : π ∈ labels Q) : π.symm ∈ labels Q := by
  rcases Finset.mem_union.mp hπ with h | h
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
  · obtain ⟨τ, ht, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_union_left _ ht

theorem neighborhood_sub (Q : Finset Move) (Y : Event) :
    neighborhood Q Y ⊆ neighborhood (labels Q) Y := by
  intro x hx
  obtain ⟨π, hπ, hp⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨π, Finset.mem_union_left _ (Finset.mem_union_left _ hπ), hp⟩

theorem turn_neighborhood_sub (Q : Finset Move) (Y : Event) :
    turn (neighborhood Q Y) ⊆ neighborhood (labels Q) Y := by
  intro x hx
  obtain ⟨π, hπ, hp⟩ := mem_iUnion₂.mp (show rho exchange x ∈ neighborhood Q Y from hx)
  exact mem_iUnion₂.mpr ⟨π.trans exchange, Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hπ)), hp⟩

theorem half_cover (hi : TurnInvariant) (p : Bias) (Q : Finset Move)
    {C Y : Event} (hC : MeasurableSet C) (hY : MeasurableSet Y)
    (hc : (bern p).real (C ∪ turn C) = 1) :
    (bern p).real (neighborhood Q Y) ≤
      2 * (bern p).real (neighborhood (labels Q) Y ∩ C) := by
  let N := neighborhood (labels Q) Y ∩ C
  have hN : MeasurableSet N := (neighborhood_meas _ hY).inter hC
  have sub : neighborhood Q Y ⊆ (N ∪ turn N) ∪ (C ∪ turn C)ᶜ := by
    intro x hx
    by_cases hxC : x ∈ C ∪ turn C
    · left
      rcases hxC with h | h
      · exact Or.inl ⟨neighborhood_sub Q Y hx, h⟩
      · have ht : rho exchange x ∈ turn (neighborhood Q Y) := by
          change rho exchange (rho exchange x) ∈ neighborhood Q Y
          rwa [exchange_twice]
        exact Or.inr ⟨turn_neighborhood_sub Q Y ht, h⟩
    · exact Or.inr hxC
  have hz : (bern p).real (C ∪ turn C)ᶜ = 0 := by
    rw [measureReal_compl (hC.union (turn_meas hC)), probReal_univ, hc, sub_self]
  calc
    _ ≤ (bern p).real ((N ∪ turn N) ∪ (C ∪ turn C)ᶜ) := measureReal_mono sub
    _ ≤ (bern p).real (N ∪ turn N) + (bern p).real (C ∪ turn C)ᶜ := measureReal_union_le _ _
    _ ≤ _ := by
      rw [hz, add_zero, two_mul]
      exact (measureReal_union_le N (turn N)).trans (le_of_eq (by rw [hi p N hN]))

theorem expands_labels (hi : TurnInvariant) (p : Bias) (Q : Finset Move)
    (he : ∀ Y : Event, MeasurableSet Y →
      min (8 * (bern p).real Y) (15 / 16) ≤ (bern p).real (neighborhood Q Y))
    {A C : Event} (hC : MeasurableSet C)
    (hm : 1 / 2 ≤ (bern p).real C) (hc : (bern p).real (C ∪ turn C) = 1) :
    Expands (bern p) (labels Q) A C := by
  intro Y hY _
  rcases min_le_iff.mp (he Y hY) with h | h
  · right
    linarith [half_cover hi p Q hC hY hc, measureReal_nonneg (μ := bern p) (s := Y)]
  · left
    have h1 := measureReal_union_add_inter (μ := bern p) (s := neighborhood Q Y) hC
    have h2 : (bern p).real (neighborhood Q Y ∪ C) ≤ 1 := measureReal_le_one
    have h3 : (bern p).real (neighborhood Q Y ∩ C) ≤
        (bern p).real (neighborhood (labels Q) Y ∩ C) :=
      measureReal_mono (inter_subset_inter (neighborhood_sub Q Y) (Subset.refl _))
    linarith

/-- A two-cover is a large Borel part that fills the space together with its
translate at all interior biases. The endpoint condition is handled separately. -/
structure TwoCover (A : Event) : Prop where
  meas : MeasurableSet A
  mass : ∀ p : Bias, 0 < p.val → p.val < 1 → 1 / 2 ≤ (bern p).real A
  full : ∀ p : Bias, 0 < p.val → p.val < 1 → (bern p).real (A ∪ turn A) = 1

def PermInvariant : Prop :=
  ∀ p : Bias, ∀ π : Move, ∀ Y : Event, MeasurableSet Y → bern p (rho π ⁻¹' Y) = bern p Y

theorem PermInvariant.turn_invariant (h : PermInvariant) : TurnInvariant :=
  fun p Y hY => congrArg ENNReal.toReal (h p exchange Y hY)

/-- A single choice of labels and pieces works simultaneously for all interior laws. -/
theorem exists_matching (hi : PermInvariant) (he : UniformExpansion) (ha : AugmentingMatchings)
    {A B : Event} (hA : TwoCover A) (hB : TwoCover B)
    (hab : ∀ p : Bias, 0 < p.val → p.val < 1 → bern p A = bern p B) :
    ∃ (W : Finset Move) (M : Partial W A B),
      ∀ p : Bias, 0 < p.val → p.val < 1 →
        bern p (A \ M.source) = 0 ∧ bern p (B \ M.target) = 0 := by
  obtain ⟨Q, hQ⟩ := he
  obtain ⟨M, hM⟩ := ha _ (labels_symm Q) A B hA.meas hB.meas
  refine ⟨labels Q, Partial.limit M, ?_⟩
  intro p hp hq
  have hx := expands_labels (A := A) hi.turn_invariant p Q (hQ p hp hq)
    hB.meas (hB.mass p hp hq) (hB.full p hp hq)
  have hy := expands_labels (A := B) hi.turn_invariant p Q (hQ p hp hq)
    hA.meas (hA.mass p hp hq) (hA.full p hp hq)
  obtain ⟨C, r, hr, hb⟩ := hM p hp hq (by linarith [hA.mass p hp hq]) (hab p hp hq) hx hy
  have hl := Partial.measure_unmatched_limit M (Partial.summable_bad M hr hb)
  refine ⟨hl, ?_⟩
  have hm := (Partial.limit M).measure_source_eq_target (bern p) fun π _ => hi p π
  rw [measure_diff (Partial.limit M).source_subset (Partial.limit M).source_meas.nullMeasurableSet
    (measure_ne_top _ _), hm, hab p hp hq] at hl
  rw [measure_diff (Partial.limit M).target_subset (Partial.limit M).target_meas.nullMeasurableSet
    (measure_ne_top _ _)]
  exact hl

end Prognostics.Borel.Matching
