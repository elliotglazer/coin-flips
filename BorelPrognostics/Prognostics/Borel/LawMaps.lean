import Prognostics.Borel.Basic

/-! # Splitting a board into its even and odd coordinates

This is a Borel isomorphism before any law or order on events is chosen.
-/

namespace Prognostics.Borel

@[fun_prop] theorem measurable_even : Measurable even :=
  measurable_rho (fun n => 2 * n)

@[fun_prop] theorem measurable_odd : Measurable odd :=
  measurable_rho (fun n => 2 * n + 1)

@[fun_prop] theorem measurable_interleave :
    Measurable (fun z : Board × Board => interleave z.1 z.2) := by
  refine measurable_pi_lambda _ fun n => ?_
  by_cases hn : n % 2 = 0
  · simpa only [interleave, if_pos hn] using
      (measurable_pi_apply (X := fun _ : ℕ => Bool) (n / 2)).comp
        (measurable_fst (α := Board) (β := Board))
  · simpa only [interleave, if_neg hn] using
      (measurable_pi_apply (X := fun _ : ℕ => Bool) (n / 2)).comp
        (measurable_snd (α := Board) (β := Board))

theorem measurableSet_sect {E : Event} (hE : MeasurableSet E) (y : Board) :
    MeasurableSet (sect E y) :=
  hE.preimage (measurable_interleave.comp (measurable_id.prodMk measurable_const))

@[simp] theorem even_interleave (x y : Board) : even (interleave x y) = x := by
  funext n
  simp only [even, interleave, show 2 * n % 2 = 0 by omega, if_true,
    show 2 * n / 2 = n by omega]

@[simp] theorem odd_interleave (x y : Board) : odd (interleave x y) = y := by
  funext n
  simp only [odd, interleave, show (2 * n + 1) % 2 ≠ 0 by omega, if_false,
    show (2 * n + 1) / 2 = n by omega]

@[simp] theorem interleave_even_odd (x : Board) : interleave (even x) (odd x) = x := by
  funext n
  simp only [interleave, even, odd]
  split <;> congr 1 <;> omega

/-- The even and odd projections together give an isomorphism of measurable spaces. -/
def splitBoard : Board ≃ᵐ Board × Board where
  toFun x := (even x, odd x)
  invFun z := interleave z.1 z.2
  left_inv := interleave_even_odd
  right_inv := by intro z; simp
  measurable_toFun := measurable_even.prodMk measurable_odd
  measurable_invFun := measurable_interleave

end Prognostics.Borel
