import Prognostics.Borel.CalcCopy
import Prognostics.Borel.Frequency
import Prognostics.Borel.LawProduct
import Mathlib.Data.Nat.Pairing

/-!
# Repetition of event tests

A section preorder compares finite empirical threshold tests in the same direction as
the underlying events. Under each actual product law the empirical means converge to
the probabilities of the tested events.
-/

open Set MeasureTheory ProbabilityTheory Filter Function
open scoped Topology

noncomputable section
namespace Prognostics.Borel.Trial

def read (i : ℕ) : Board → Board := rho (Nat.pair i)

theorem pair_injective (i : ℕ) : Injective (Nat.pair i) := by
  intro a b h
  have eq : (i, a) = (i, b) := Nat.pairEquiv.injective h
  exact congrArg Prod.snd eq

theorem pair_disjoint {i j : ℕ} (hij : i ≠ j) :
    Disjoint (range (Nat.pair i)) (range (Nat.pair j)) := by
  apply disjoint_left.mpr
  rintro _ ⟨m, rfl⟩ ⟨n, hn⟩
  have h : (j, n) = (i, m) := Nat.pairEquiv.injective hn
  exact hij (congrArg Prod.fst h.symm)

theorem pair_coinfinite (i : ℕ) : (range (Nat.pair i))ᶜ.Infinite :=
  (infinite_range_of_injective (pair_injective (i + 1))).mono
    (fun _ ha hb => disjoint_left.mp (pair_disjoint (Nat.ne_of_lt (Nat.lt_succ_self i))) hb ha)

theorem measurable_read (i : ℕ) : Measurable (read i) := measurable_rho _

def score (A : Event) (i : ℕ) (x : Board) : ℝ := A.indicator 1 (read i x)

theorem measurable_score {A : Event} (hA : MeasurableSet A) (i : ℕ) :
    Measurable (score A i) :=
  (measurable_one.indicator hA).comp (measurable_read i)

def mean (A : ℕ → Event) (n : ℕ) (x : Board) : ℝ :=
  (∑ i ∈ Finset.range n, score (A i) i x) / n

def above (A : ℕ → Event) (n : ℕ) (t : ℝ) : Event := {x | t < mean A n x}

theorem measurable_above {A : ℕ → Event} (hA : ∀ i, MeasurableSet (A i))
    (n : ℕ) (t : ℝ) : MeasurableSet (above A n t) := by
  have hm : Measurable (mean A n) :=
    (Finset.measurable_sum (f := fun i => score (A i) i)
      (Finset.range n) fun i _ => measurable_score (hA i) i).div_const _
  exact measurableSet_lt measurable_const hm

theorem mean_tendsto (p : Bias) {E : Event} (hE : MeasurableSet E) :
    ∀ᵐ x ∂bern p, Tendsto (fun n => mean (fun _ => E) n x) atTop (𝓝 ((bern p).real E)) := by
  have hm : Measurable (E.indicator (1 : Board → ℝ)) := measurable_one.indicator hE
  have hd (i : ℕ) : IdentDistrib (score E i) (E.indicator 1) (bern p) (bern p) := by
    have h : IdentDistrib (read i) id (bern p) (bern p) :=
      ⟨(measurable_read i).aemeasurable, measurable_id.aemeasurable,
       (measurePreserving_rho p (pair_injective i)).map_eq.trans Measure.map_id.symm⟩
    exact h.comp hm
  have hi : Integrable (score E 0) (bern p) :=
    (hd 0).integrable_iff.mpr ((integrable_const (1 : ℝ)).indicator hE)
  have hind : Pairwise (fun i j => IndepFun (score E i) (score E j) (bern p)) := by
    intro i j hij
    apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro S T hS hT
    exact bern_inter p (hS.preimage (measurable_score hE i))
      (hT.preimage (measurable_score hE j))
      (supported_rho (Nat.pair i) (E.indicator (1 : Board → ℝ) ⁻¹' S))
      (supported_rho (Nat.pair j) (E.indicator (1 : Board → ℝ) ⁻¹' T)) (pair_disjoint hij)
  have he : (∫ x, score E 0 x ∂bern p) = (bern p).real E :=
    (hd 0).integral_eq.trans (integral_indicator_one hE)
  have hs := strong_law_ae_real (score E) hi hind (fun i => (hd i).trans (hd 0).symm)
  rw [he] at hs
  exact hs

theorem read_self (i : ℕ) (x y : Board) : read i (splice (Nat.pair i) y x) = x :=
  funext (splice_apply (pair_injective i) y x)

theorem read_other {i j : ℕ} (hij : i ≠ j) (x y : Board) :
    read i (splice (Nat.pair j) y x) = read i y := by
  funext n
  exact splice_out _ _ _ (disjoint_left.mp (pair_disjoint hij) (mem_range_self n))

/-- For fixed outside coordinates, changing just one test can only switch a section
from that event to the replacement, or leave a constant section unchanged. -/
private theorem gate {r : Ranking} (hr : SectionOrder r) {E F : Event} (hef : r E F)
    (n : ℕ) (t c : ℝ) :
    r {x | t < (E.indicator (1 : Board → ℝ) x + c) / n}
      {x | t < (F.indicator (1 : Board → ℝ) x + c) / n} := by
  by_cases h₀ : t < (0 + c) / n
  · have h₁ : t < (1 + c) / n :=
      h₀.trans_le (div_le_div_of_nonneg_right (add_le_add_left zero_le_one _) (Nat.cast_nonneg n))
    have hall (A : Event) : {x | t < (A.indicator (1 : Board → ℝ) x + c) / n} = univ := by
      ext x
      by_cases hx : x ∈ A <;> simp only [mem_setOf_eq, indicator, hx, if_true, if_false,
        Pi.one_apply, h₀, h₁, mem_univ]
    rw [hall, hall]
    exact hr.refl MeasurableSet.univ
  by_cases h₁ : t < (1 + c) / n
  · have hid (A : Event) : {x | t < (A.indicator (1 : Board → ℝ) x + c) / n} = A := by
      ext x
      by_cases hx : x ∈ A <;> simp only [mem_setOf_eq, indicator, hx, if_true, if_false,
        Pi.one_apply, h₀, h₁]
    rwa [hid, hid]
  · have hem (A : Event) : {x | t < (A.indicator (1 : Board → ℝ) x + c) / n} = ∅ := by
      ext x
      by_cases hx : x ∈ A <;> simp only [mem_setOf_eq, indicator, hx, if_true, if_false,
        Pi.one_apply, h₀, h₁, notMem_empty]
    rw [hem, hem]
    exact hr.refl MeasurableSet.empty

private theorem comparison_one {r : Ranking} (hr : SectionOrder r)
    {A B : ℕ → Event} (hA : ∀ i, MeasurableSet (A i)) (hB : ∀ i, MeasurableSet (B i))
    {k n : ℕ} (hk : k < n) (h : r (A k) (B k)) (he : ∀ i, i ≠ k → A i = B i) (t : ℝ) :
    r (above A n t) (above B n t) := by
  refine hr.sections_coinfinite (pair_injective k) (pair_coinfinite k)
    (measurable_above hA n t) (measurable_above hB n t) ?_
  intro y
  let c := ∑ i ∈ (Finset.range n).erase k, score (B i) i y
  have helper (D : ℕ → Event) (hd : ∀ i, i ≠ k → D i = B i) :
      splice (Nat.pair k) y ⁻¹' above D n t =
        {x | t < ((D k).indicator (1 : Board → ℝ) x + c) / n} := by
    ext x
    have heq : (∑ i ∈ Finset.range n, score (D i) i (splice (Nat.pair k) y x)) =
        (D k).indicator (1 : Board → ℝ) x + c := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hk)]
      congr 1
      · simp only [score, read_self]
      · apply Finset.sum_congr rfl
        intro i hi
        have hik := (Finset.mem_erase.mp hi).1
        simp only [score, hd i hik, read_other hik]
    simp only [above, mem_preimage, mem_setOf_eq, mean, heq]
  rw [helper A he, helper B (fun _ _ => rfl)]
  exact gate hr h n t c

theorem comparison {r : Ranking} (hr : SectionOrder r) {E F : Event}
    (hE : MeasurableSet E) (hF : MeasurableSet F) (h : r E F) (n : ℕ) (t : ℝ) :
    r (above (fun _ => E) n t) (above (fun _ => F) n t) := by
  let D (k i : ℕ) := if i < k then F else E
  have hd (k i : ℕ) : MeasurableSet (D k i) := by
    unfold D
    split <;> assumption
  have m (k : ℕ) (hk : k ≤ n) : r (above (fun _ => E) n t) (above (D k) n t) := by
    induction k with
    | zero =>
      have eq : D 0 = fun _ => E := by funext i; simp [D]
      rw [eq]
      exact hr.refl (measurable_above (fun _ => hE) n t)
    | succ k ih =>
      refine hr.trans (measurable_above (fun _ => hE) n t) (measurable_above (hd k) n t)
        (measurable_above (hd (k + 1)) n t) (ih (by omega))
        (comparison_one hr (hd k) (hd (k + 1)) (k := k) hk ?_ ?_ t)
      · simpa [D] using h
      · intro i hi
        simp only [D, show i < k + 1 ↔ i < k by omega]
  have heq : above (D n) n t = above (fun _ => F) n t := by
    ext x
    have hsum : (∑ i ∈ Finset.range n, score (D n i) i x) =
        ∑ i ∈ Finset.range n, score F i x := by
      exact Finset.sum_congr rfl fun i hi => by simp only [D, if_pos (Finset.mem_range.mp hi)]
    simp only [above, mem_setOf_eq, mean, hsum]
  rw [← heq]
  exact m n le_rfl

end Prognostics.Borel.Trial
