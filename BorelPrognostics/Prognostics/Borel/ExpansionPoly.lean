import Prognostics.Borel.Basic
import Mathlib.Tactic.Ring

/-! # Finite Walsh polynomials for Bernoulli measures

The polynomials are unnormalized, hence include biases zero and one. We do not need
completeness of an infinite orthogonal system. Every cylinder admits a finite expansion.
-/
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace Prognostics.Borel.Expansion

def bit (p : Bias) (b : Bool) : ℝ := (if b then 1 else 0) - p.val

def walsh (p : Bias) (s : Finset ℕ) (x : Board) : ℝ := ∏ n ∈ s, bit p (x n)

@[simp] lemma walsh_empty (p : Bias) (x : Board) : walsh p ∅ x = 1 := by
  simp [walsh]

/-- A constant plus a multiple of the centered bit is the indicator of one atom. -/
def slope (b : Bool) : ℝ := if b then 1 else -1
def offset (p : Bias) (b : Bool) : ℝ := if b then p.val else 1 - p.val

theorem affine_bit (p : Bias) (b c : Bool) :
    slope b * bit p c + offset p b = if c = b then (1 : ℝ) else 0 := by
  cases b <;> cases c <;> simp [slope, bit, offset]

def extend (s : Finset ℕ) (b : s → Bool) (i : ℕ) : Bool :=
  if h : i ∈ s then b ⟨i,h⟩ else false

def coord (s : Finset ℕ) (x : Board) : s → Bool := fun i => x i.val

def atomCoeff (p : Bias) (s : Finset ℕ) (b : s → Bool) (t : Finset ℕ) : ℝ :=
  (∏ i ∈ t, slope (extend s b i)) * ∏ i ∈ s \ t, offset p (extend s b i)

theorem point_expansion (p : Bias) (s : Finset ℕ) (b : s → Bool) (x : Board) :
    (∑ t ∈ s.powerset, atomCoeff p s b t * walsh p t x) =
      if coord s x = b then (1 : ℝ) else 0 := by
  classical
  let f : ℕ → ℝ := fun i => slope (extend s b i) * bit p (x i)
  let g : ℕ → ℝ := fun i => offset p (extend s b i)
  have h : (∀ i ∈ s, x i = extend s b i) ↔ coord s x = b := by
    constructor
    · intro hh
      funext i
      simpa [coord, extend, i.property] using hh i.val i.property
    · rintro rfl i hi
      simp [extend, coord, hi]
  calc
    _ = ∏ i ∈ s, (f i + g i) := by
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      simp only [atomCoeff, walsh, f, g, Finset.prod_mul_distrib]
      ring
    _ = _ := by
      simp only [f,g,affine_bit]
      by_cases hh : coord s x = b
      · rw [if_pos hh]
        exact Finset.prod_eq_one (fun i hi => if_pos (h.mpr hh i hi))
      · rw [if_neg hh]
        have hb := mt h.mp hh
        push Not at hb
        obtain ⟨i,hi,hei⟩ := hb
        exact Finset.prod_eq_zero hi (if_neg hei)

def IsPoly (p : Bias) (E : Event) : Prop :=
  ∃ (d : Finset (Finset ℕ)) (a : Finset ℕ → ℝ), ∅ ∈ d ∧
    ∀ x : Board, E.indicator (fun _ => (1:ℝ)) x = ∑ t ∈ d, a t * walsh p t x

theorem poly_of_supported {E : Event} {s : Finset ℕ}
    (p : Bias) (h : Supported (↑s : Set ℕ) E) : IsPoly p E := by
  classical
  let A (b : s → Bool) : ℝ := E.indicator (fun _ => (1:ℝ)) (extend s b)
  refine ⟨s.powerset, fun t => ∑ b : s → Bool, A b * atomCoeff p s b t,
    Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩
  intro x
  have heq : A (coord s x) = E.indicator (fun _ => (1:ℝ)) x := by
    have hs := h (x := x) (y := extend s (coord s x)) (by
      intro i hi
      have hi' : i ∈ s := hi
      simp [extend, coord, hi'])
    simp [A, Set.indicator, ← hs]
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, point_expansion]
  simp [heq]

end Prognostics.Borel.Expansion
