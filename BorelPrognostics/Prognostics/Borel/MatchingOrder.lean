import Prognostics.Borel.MatchingCover
import Prognostics.Borel.MatchingLaws
import Prognostics.Borel.Calculus

/-!
# Equal Bernoulli profiles via finite Borel matchings

We first turn an almost-everywhere finite matching into a comparison using
permutation invariance, finite pasting and null absorption. A symmetric bisection
then reduces arbitrary equal profiles to two applications of that comparison.
Only the fixed part of the exchange needs special care at the endpoint laws.
-/

open MeasureTheory Set
noncomputable section

namespace Prognostics.Borel.Matching

theorem perm_invariant : PermInvariant := fun p π _ hY => bern_preimage p π.injective hY

theorem Partial.tied {W : Finset Move} {A B : Event} (M : Partial W A B)
    {r : Ranking} (hr : SectionOrder r) : Tied r M.source M.target :=
  hr.equidecompose W M.piece id M.meas M.disj_left M.disj_right

theorem TwoCover.of_large_subset {S C : Event} (hC : MeasurableSet C)
    (hs : S ⊆ C) (hfull : S ∪ turn S = moving)
    (hm : ∀ p : Bias, 0 < p.val → p.val < 1 → (bern p).real S = 1 / 2) : TwoCover C where
  meas := hC
  mass p hp hq := (hm p hp hq).symm.le.trans (measureReal_mono hs)
  full p hp hq := by
    have h : moving ⊆ C ∪ turn C := by
      rw [← hfull]
      exact union_subset_union hs (turn_mono hs)
    exact le_antisymm measureReal_le_one
      ((moving_full p hp hq).symm.le.trans (measureReal_mono h))

end Prognostics.Borel.Matching

namespace Prognostics.Borel.SectionOrder

open Matching

variable {r : Ranking} (hr : SectionOrder r) (hn : UniversalNullity r)
  (he : UniformExpansion) (ha : AugmentingMatchings)

include hr hn

theorem tied_of_conull_subset {A B : Event} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hs : B ⊆ A) (hz : ∀ p : Bias, bern p (A \ B) = 0) : Tied r A B := by
  have h := hr.null_absorb hB (hA.diff hB) (hn (hA.diff hB) hz)
  rwa [union_diff_cancel hs] at h

theorem tied_of_matching {A B : Event} {W : Finset Move}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (M : Partial W A B)
    (hL : ∀ p : Bias, bern p (A \ M.source) = 0)
    (hR : ∀ p : Bias, bern p (B \ M.target) = 0) : Tied r A B := by
  have hl := hr.tied_of_conull_subset hn hA M.source_meas M.source_subset hL
  have hright := hr.tied_of_conull_subset hn hB M.target_meas M.target_subset hR
  exact hr.equiv_trans hA M.source_meas hB hl
    (hr.equiv_trans M.source_meas M.target_meas hB (M.tied hr) ⟨hright.2, hright.1⟩)

include he ha

theorem two_cover {A B : Event} (hA : TwoCover A) (hB : TwoCover B)
    (hsA : A ⊆ moving) (hsB : B ⊆ moving)
    (heq : ∀ p : Bias, 0 < p.val → p.val < 1 → bern p A = bern p B) :
    Tied r A B := by
  obtain ⟨W, M, hM⟩ := exists_matching perm_invariant he ha hA hB heq
  exact hr.tied_of_matching hn hA.meas hB.meas M
    (null_on_moving (diff_subset.trans hsA) fun p hp hq => (hM p hp hq).1)
    (null_on_moving (diff_subset.trans hsB) fun p hp hq => (hM p hp hq).2)

/-- Augment the two pieces by the same opposite half, match, and cancel it. -/
theorem balanced_side {R S E F : Event} (hR : MeasurableSet R) (hS : MeasurableSet S)
    (hd : Disjoint R S) (hu : R ∪ S = moving) (ht : turn S = R)
    (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hU : Balanced R S univ) (hbE : Balanced R S E) (hbF : Balanced R S F)
    (heq : ∀ p : Bias, bern p E = bern p F) :
    Tied r (E ∩ R) (F ∩ R) := by
  have hsm (p : Bias) (hp : 0 < p.val) (hq : p.val < 1) : (bern p).real S = 1 / 2 := by
    simpa using hU.symm.half hR .univ hd.symm ((union_comm S R).trans hu) p hp hq
  have hs : S ∪ turn S = moving := by rw [ht, union_comm, hu]
  have hER := hE.inter hR
  have hFR := hF.inter hR
  have dE : Disjoint S (E ∩ R) := hd.symm.mono_right inter_subset_right
  have dF : Disjoint S (F ∩ R) := hd.symm.mono_right inter_subset_right
  have hsub (Y : Event) : S ∪ (Y ∩ R) ⊆ moving := by
    rw [← hu, union_comm R S]
    exact union_subset_union (Subset.refl _) inter_subset_right
  have h := hr.two_cover hn he ha
    (TwoCover.of_large_subset (hS.union hER) subset_union_left hs hsm)
    (TwoCover.of_large_subset (hS.union hFR) subset_union_left hs hsm) (hsub E) (hsub F)
    (by
      intro p hp hq
      apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
      rw [measureReal_union dE hER, measureReal_union dF hFR,
        hbE.half hS hE hd hu p hp hq, hbF.half hS hF hd hu p hp hq,
        show (bern p).real E = (bern p).real F from congrArg ENNReal.toReal (heq p)])
  exact ⟨(hr.cancel hS hER hFR dE dF).mpr h.1, (hr.cancel hS hFR hER dF dE).mpr h.2⟩

theorem moving_tied (hs : CanSplit) {E F : Event} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (heq : ∀ p : Bias, bern p E = bern p F) : Tied r (E ∩ moving) (F ∩ moving) := by
  obtain ⟨R, hR, hd, hu, hb⟩ :=
    symmetric_bisection hs perm_invariant.turn_invariant [E, F] (by
      intro Y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact hE
      · exact hF)
  have ht := turn_meas hR
  have bu := hb univ (Or.inl rfl)
  have be := hb E (by simp)
  have bf := hb F (by simp)
  have h1 := hr.balanced_side hn he ha hR ht hd hu (turn_twice _) hE hF bu be bf heq
  have h2 := hr.balanced_side hn he ha ht hR hd.symm ((union_comm _ _).trans hu)
    rfl hE hF bu.symm be.symm bf.symm heq
  rw [← hu, inter_union_distrib_left, inter_union_distrib_left]
  exact hr.union_tied_union (hE.inter hR) (hF.inter hR) (hE.inter ht) (hF.inter ht)
    (hd.mono inter_subset_right inter_subset_right)
    (hd.mono inter_subset_right inter_subset_right) h1 h2

omit he ha in
theorem fixed_tied {E F : Event} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (heq : ∀ p : Bias, bern p E = bern p F) : Tied r (E \ moving) (F \ moving) := by
  have hs : (E \ moving) \ (F \ moving) = (E \ F) \ moving := by
    ext x
    simp only [mem_diff]
    grind
  have ht : (F \ moving) \ (E \ moving) = (F \ E) \ moving := by
    ext x
    simp only [mem_diff]
    grind
  have hA := hE.diff moving_meas
  have hB := hF.diff moving_meas
  have ha' := hr.null_remove hA (hA.diff hB)
    (hn (hA.diff hB) (by rw [hs]; exact null_fixed_diff hF heq))
  have hb' := hr.null_remove hB (hB.diff hA)
    (hn (hB.diff hA) (by rw [ht]; exact null_fixed_diff hE fun p => (heq p).symm))
  have hcommon : (E \ moving) \ ((E \ moving) \ (F \ moving)) =
      (F \ moving) \ ((F \ moving) \ (E \ moving)) := by
    ext x
    simp only [mem_diff]
    grind
  rw [hcommon] at ha'
  exact hr.equiv_trans hA (hB.diff (hB.diff hA)) hB ⟨ha'.2, ha'.1⟩ hb'

/-- Equal Bernoulli profiles force equivalence. The two external matching inputs and
the finite splitting lemma are explicit in the statement. -/
theorem equal_profiles_of_split (hs : CanSplit) {E F : Event}
    (hE : MeasurableSet E) (hF : MeasurableSet F) (heq : ∀ p : Bias, bern p E = bern p F) :
    Tied r E F := by
  have h := hr.union_tied_union (hE.inter moving_meas) (hF.inter moving_meas)
    (hE.diff moving_meas) (hF.diff moving_meas)
    (Set.disjoint_left.mpr fun _ x y => y.2 x.2) (Set.disjoint_left.mpr fun _ x y => y.2 x.2)
    (hr.moving_tied hn he ha hs hE hF heq) (hr.fixed_tied hn hE hF heq)
  rwa [inter_union_diff, inter_union_diff] at h

end Prognostics.Borel.SectionOrder
