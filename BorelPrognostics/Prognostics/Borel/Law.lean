import Prognostics.Borel.LawKernel
import Prognostics.Borel.LawProduct

/-! # The Bernoulli model and the benchmark section preorders

Each single-bias product induces a prognostic. Intersecting the orders over
an arbitrary family of biases preserves the section preorder axioms. Both
statements apply to rankings specified only on Borel events.
-/

open MeasureTheory
open scoped ENNReal
namespace Prognostics.Borel

theorem profileOrder_represents (P : Set Bias) : Represents (profileOrder P) P :=
  fun _ _ => Iff.rfl

theorem bernOrder_represents (p : Bias) : Represents (bernOrder p) {p} := by
  intro E F _ _
  simp [bernOrder]

theorem Represents.sectionOrder {r : Ranking} {P : Set Bias} (hr : Represents r P) :
    SectionOrder r where
  refl hE := (hr hE hE).mpr fun _ _ => le_rfl
  trans hE hF hG hEF hFG := (hr hE hG).mpr fun p hp =>
    ((hr hE hF).mp hEF p hp).trans ((hr hF hG).mp hFG p hp)
  pos hE := (hr .empty hE).mpr fun _ _ => by simp
  cancel := by
    intro D E F hD hE hF hdE hdF
    rw [hr hE hF, hr (hD.union hE) (hD.union hF)]
    refine forall_congr' fun p => forall_congr' fun _ => ?_
    rw [measure_union hdE hE, measure_union hdF hF,
      ENNReal.add_le_add_iff_left (measure_ne_top _ _)]
  perm := by
    intro σ E hE
    have hσ := hE.preimage (measurable_rho σ)
    rw [Tied, hr hE hσ, hr hσ hE]
    exact ⟨fun p _ => (bern_preimage p σ.injective hE).ge,
      fun p _ => (bern_preimage p σ.injective hE).le⟩
  cong := by
    intro E F hE hF h
    refine (hr hE hF).mpr fun p hp => ?_
    rw [bern_eq_lintegral_sect p hE, bern_eq_lintegral_sect p hF]
    exact lintegral_mono fun y =>
      (hr (measurableSet_sect hE y) (measurableSet_sect hF y)).mp (h y) p hp

theorem Represents.prognostic {r : Ranking} {p : Bias} (hr : Represents r {p}) :
    Prognostic r where
  toSectionOrder := hr.sectionOrder
  nontrivial := by
    intro h
    have hle := (hr .univ .empty).mp h p rfl
    simp at hle
  wi := by
    intro E F hE hF h
    have he := hE.preimage measurable_even
    have ho := hF.preimage measurable_odd
    have hle := (hr (he.inter ho) .empty).mp h p rfl
    rw [bern_even_odd p hE hF, measure_empty, nonpos_iff_eq_zero, mul_eq_zero] at hle
    rcases hle with hE0 | hF0
    · left
      refine (hr he .empty).mpr ?_
      intro q hq
      rw [Set.mem_singleton_iff] at hq
      subst q
      rw [bern_even p hE, hE0, measure_empty]
    · right
      refine (hr ho .empty).mpr ?_
      intro q hq
      rw [Set.mem_singleton_iff] at hq
      subst q
      rw [bern_odd p hF, hF0, measure_empty]

theorem profileOrder_sectionOrder (P : Set Bias) : SectionOrder (profileOrder P) :=
  Represents.sectionOrder (profileOrder_represents P)

/-- Every actual Bernoulli product, including both endpoint laws, satisfies all six axioms. -/
theorem bern_prognostic (p : Bias) : Prognostic (bernOrder p) :=
  Represents.prognostic (bernOrder_represents p)

end Prognostics.Borel
