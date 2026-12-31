import Prognostics.Borel.Mass

/-! # Simultaneous bisection for finitely many tests

Splitting the domain according to one test reduces the list of remaining
tests. The two inductive partitions paste because their domains are disjoint.
This implements bisection on the finite Boolean cells without enumerating
all possible truth assignments.
-/

open MeasureTheory Set

namespace Prognostics.Borel

private theorem split_inter_union {V X A B : Event} (ha : A ⊆ V ∩ X) (hb : B ⊆ V \ X) :
    X ∩ (A ∪ B) = A := by
  ext x
  constructor
  · rintro ⟨hx, h | h⟩
    · exact h
    · exact ((hb h).2 hx).elim
  · intro h
    exact ⟨(ha h).2, Or.inl h⟩

/-- Partition a Borel event so that it and all its intersections with a
finite list of Borel tests are bisected at every interior bias. -/
theorem prescribed_split (V : Event) (hV : MeasurableSet V) (tests : List Event)
    (hm : ∀ Y ∈ tests, MeasurableSet Y) :
    ∃ K L : Event, MeasurableSet K ∧ MeasurableSet L ∧ K ⊆ V ∧ L ⊆ V ∧
      Disjoint K L ∧ K ∪ L = V ∧ ∀ Y : Event, Y = Set.univ ∨ Y ∈ tests →
        ∀ p : Bias, 0 < p.val → p.val < 1 →
          (bern p).real (Y ∩ K) = (bern p).real (Y ∩ L) := by
  induction tests generalizing V with
  | nil =>
    obtain ⟨K, hK, hKV, hmass⟩ := prescribed_half hV
    refine ⟨K, V \ K, hK, hV.diff hK, hKV, diff_subset, disjoint_sdiff_right,
      union_diff_cancel hKV, ?_⟩
    intro Y hY p hp hp'
    have h : Y = univ := hY.resolve_right (by simp)
    subst Y
    rw [univ_inter, univ_inter, Measure.real, Measure.real,
      measure_diff hKV hK.nullMeasurableSet (measure_ne_top _ _), hmass p hp hp',
      ENNReal.sub_half (measure_ne_top _ _)]
  | cons X tests ih =>
    have hX : MeasurableSet X := hm X List.mem_cons_self
    have ht : ∀ Y ∈ tests, MeasurableSet Y := fun Y hY => hm Y (List.mem_cons_of_mem _ hY)
    obtain ⟨A, B, hA, hB, ha, hb, hab, hu, hbal⟩ := ih (V ∩ X) (hV.inter hX) ht
    obtain ⟨C, D, hC, hD, hc, hd, hcd, hv, hcal⟩ := ih (V \ X) (hV.diff hX) ht
    have hsep : Disjoint (V ∩ X) (V \ X) := disjoint_sdiff_right.mono_left inter_subset_right
    refine ⟨A ∪ C, B ∪ D, hA.union hC, hB.union hD,
      union_subset (ha.trans inter_subset_left) (hc.trans diff_subset),
      union_subset (hb.trans inter_subset_left) (hd.trans diff_subset), ?_, ?_, ?_⟩
    · exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hab, hsep.mono ha hd⟩,
        disjoint_union_right.mpr ⟨(hsep.mono hb hc).symm, hcd⟩⟩
    · rw [union_union_union_comm, hu, hv, inter_union_diff]
    · intro Y hY p hp hp'
      by_cases h : Y = X
      · subst Y
        rw [split_inter_union ha hc, split_inter_union hb hd]
        simpa only [univ_inter] using hbal univ (Or.inl rfl) p hp hp'
      have hY' : Y = univ ∨ Y ∈ tests :=
        hY.imp_right fun hmem => (List.mem_cons.mp hmem).resolve_left h
      have mY : MeasurableSet Y := hY.elim (fun h' => h'.symm ▸ MeasurableSet.univ) (hm Y)
      have hAC : Disjoint (Y ∩ A) (Y ∩ C) :=
        (hsep.mono ha hc).mono inter_subset_right inter_subset_right
      have hBD : Disjoint (Y ∩ B) (Y ∩ D) :=
        (hsep.mono hb hd).mono inter_subset_right inter_subset_right
      rw [inter_union_distrib_left, inter_union_distrib_left,
        measureReal_union hAC (mY.inter hC), measureReal_union hBD (mY.inter hD),
        hbal Y hY' p hp hp', hcal Y hY' p hp hp']

end Prognostics.Borel
