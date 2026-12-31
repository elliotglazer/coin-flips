import Prognostics.Borel.LawMaps

/-! # Coordinate injections and independent blocks

The proof of block independence first copies the coordinates in a set from one
board and the rest from an independent board. The resulting board has the
original law by uniqueness on finite boxes. This works for arbitrary, possibly
infinite, supports.
-/

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Prognostics.Borel

theorem measurePreserving_rho (p : Bias) {t : ℕ → ℕ} (ht : Function.Injective t) :
    MeasurePreserving (rho t) (bern p) (bern p) := by
  refine ⟨measurable_rho _, Measure.eq_infinitePi (fun _ : ℕ => coin p) ?_⟩
  intro s A hA
  let B : ℕ → Set Bool := fun j => A (Function.invFun t j)
  have hB (i : ℕ) : B (t i) = A i := congrArg A (Function.leftInverse_invFun ht i)
  have hbox : rho t ⁻¹' Set.pi (s : Set ℕ) A = Set.pi (s.image t : Set ℕ) B := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe]
    constructor
    · intro h j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      rw [hB]
      exact h i hi
    · intro h i hi
      have hx := h (t i) (Finset.mem_image_of_mem t hi)
      rw [hB] at hx
      exact hx
  rw [Measure.map_apply (measurable_rho _) (.pi s.countable_toSet (fun i _ => hA i)), hbox,
    bern, Measure.infinitePi_pi _ (t := B) (fun _ _ => hA _), Finset.prod_image ht.injOn]
  exact Finset.prod_congr rfl fun i _ => congrArg (fun A => coin p A) (hB i)

theorem bern_preimage (p : Bias) {t : ℕ → ℕ} (ht : Function.Injective t)
    {E : Event} (hE : MeasurableSet E) : bern p (rho t ⁻¹' E) = bern p E := by
  rw [← Measure.map_apply (measurable_rho _) hE, (measurePreserving_rho p ht).map_eq]

theorem bern_even (p : Bias) {E : Event} (hE : MeasurableSet E) :
    bern p (even ⁻¹' E) = bern p E :=
  bern_preimage p (t := fun n => 2 * n) (by intro i j hij; dsimp at hij; omega) hE

theorem bern_odd (p : Bias) {E : Event} (hE : MeasurableSet E) :
    bern p (odd ⁻¹' E) = bern p E :=
  bern_preimage p (t := fun n => 2 * n + 1) (by intro i j hij; dsimp at hij; omega) hE

open Classical in
def combineOn (S : Set ℕ) (z : Board × Board) : Board :=
  fun i => if i ∈ S then z.1 i else z.2 i

@[fun_prop] theorem measurable_combineOn (S : Set ℕ) : Measurable (combineOn S) := by
  refine measurable_pi_lambda _ fun i => ?_
  by_cases hi : i ∈ S
  · simp only [combineOn, if_pos hi]
    exact (measurable_pi_apply i).comp measurable_fst
  · simp only [combineOn, if_neg hi]
    exact (measurable_pi_apply i).comp measurable_snd

theorem measurePreserving_combineOn (p : Bias) (S : Set ℕ) :
    MeasurePreserving (combineOn S) ((bern p).prod (bern p)) (bern p) := by
  classical
  refine ⟨measurable_combineOn _, Measure.eq_infinitePi (fun _ : ℕ => coin p) ?_⟩
  intro s A hA
  have hbox : combineOn S ⁻¹' Set.pi (s : Set ℕ) A =
      (Set.pi (s.filter (· ∈ S) : Set ℕ) A) ×ˢ (Set.pi (s.filter (· ∉ S) : Set ℕ) A) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_prod, Finset.mem_coe, Finset.mem_filter]
    constructor
    · intro h
      exact ⟨fun i hi => by simpa only [combineOn, if_pos hi.2] using h i hi.1,
        fun i hi => by simpa only [combineOn, if_neg hi.2] using h i hi.1⟩
    · intro h i hi
      by_cases hsi : i ∈ S
      · simpa only [combineOn, if_pos hsi] using h.1 i ⟨hi, hsi⟩
      · simpa only [combineOn, if_neg hsi] using h.2 i ⟨hi, hsi⟩
  rw [Measure.map_apply (measurable_combineOn S) (.pi s.countable_toSet (fun i _ => hA i)),
    hbox, Measure.prod_prod, bern, Measure.infinitePi_pi _ (fun i _ => hA i),
    Measure.infinitePi_pi _ (fun i _ => hA i)]
  exact Finset.prod_filter_mul_prod_filter_not s (· ∈ S) _

/-- Independence holds for all disjoint coordinate supports. -/
theorem bern_inter (p : Bias) {E F : Event} {S T : Set ℕ}
    (hE : MeasurableSet E) (hF : MeasurableSet F) (hsE : Supported S E)
    (hsF : Supported T F) (hd : Disjoint S T) :
    bern p (E ∩ F) = bern p E * bern p F := by
  have hpre : combineOn S ⁻¹' (E ∩ F) = E ×ˢ F := by
    ext z
    refine and_congr (hsE (x := combineOn S z) (y := z.1) ?_)
      (hsF (x := combineOn S z) (y := z.2) ?_)
    · intro i hi
      simp only [combineOn, if_pos hi]
    · intro i hi
      simp only [combineOn, if_neg (Set.disjoint_left.mp hd · hi)]
  calc
    _ = ((bern p).prod (bern p)).map (combineOn S) (E ∩ F) := by
      rw [(measurePreserving_combineOn p S).map_eq]
    _ = _ := by
      rw [Measure.map_apply (measurable_combineOn S) (hE.inter hF), hpre, Measure.prod_prod]

theorem bern_even_odd (p : Bias) {E F : Event} (hE : MeasurableSet E)
    (hF : MeasurableSet F) :
    bern p ((even ⁻¹' E) ∩ (odd ⁻¹' F)) = bern p E * bern p F := by
  have hd : Disjoint (Set.range fun n : ℕ => 2 * n) (Set.range fun n : ℕ => 2 * n + 1) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, h⟩
    dsimp at h
    omega
  rw [bern_inter p (hE.preimage measurable_even) (hF.preimage measurable_odd)
    (supported_rho (fun n => 2 * n) E) (supported_rho (fun n => 2 * n + 1) F) hd,
    bern_even p hE, bern_odd p hF]

theorem measurePreserving_splitBoard (p : Bias) :
    MeasurePreserving splitBoard (bern p) ((bern p).prod (bern p)) := by
  refine ⟨splitBoard.measurable, (Measure.prod_eq ?_).symm⟩
  intro E F hE hF
  rw [Measure.map_apply splitBoard.measurable (hE.prod hF)]
  exact bern_even_odd p hE hF

theorem measurePreserving_interleave (p : Bias) :
    MeasurePreserving (fun z : Board × Board => interleave z.1 z.2)
      ((bern p).prod (bern p)) (bern p) :=
  ⟨measurable_interleave, ((splitBoard.map_apply_eq_iff_map_symm_apply_eq).mp
    (measurePreserving_splitBoard p).map_eq).symm⟩

theorem bern_interleave (p : Bias) {E : Event} (hE : MeasurableSet E) :
    (bern p).prod (bern p) ((fun z : Board × Board => interleave z.1 z.2) ⁻¹' E) = bern p E := by
  rw [← Measure.map_apply measurable_interleave hE, (measurePreserving_interleave p).map_eq]

/-- The section integration formula used in the conglomerability axiom. -/
theorem bern_eq_lintegral_sect (p : Bias) {E : Event} (hE : MeasurableSet E) :
    bern p E = ∫⁻ y, bern p (sect E y) ∂bern p := by
  exact (bern_interleave p hE).symm.trans
    (Measure.prod_apply_symm (hE.preimage measurable_interleave))

end Prognostics.Borel
