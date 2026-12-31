import Prognostics.Borel.LawProduct
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Prognostics.Borel.MatchingLimit

/-!
# Uniform expansion, simultaneously for all biases

Each finite-support inequality extends to the whole product sigma algebra by approximation
in symmetric difference. The family of permutations is independent of both event and bias.
-/
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Prognostics.Borel
namespace Expansion

abbrev Family := Finset (Equiv.Perm ℕ)
def spread (Q : Family) (Y : Event) : Event := ⋃ π ∈ Q, rho π ⁻¹' Y

lemma mem_spread {x : Board} {Q : Family} {Y : Event} :
    x ∈ spread Q Y ↔ ∃ π ∈ Q, rho π x ∈ Y := by
  simp [spread]

theorem meas_spread (Q : Family) {Y : Event} (hY : MeasurableSet Y) :
    MeasurableSet (spread Q Y) := by
  exact MeasurableSet.biUnion Q.countable_toSet fun π _ => hY.preimage (measurable_rho π)

theorem supported_spread (Q : Family) {Y : Event} {s : Finset ℕ}
    (hY : Supported (↑s : Set ℕ) Y) :
    Supported (↑(Q.biUnion fun π => s.image π) : Set ℕ) (spread Q Y) := by
  classical
  intro x y hxy
  rw [mem_spread, mem_spread]
  apply exists_congr
  intro π
  apply and_congr_right
  intro hπ
  apply hY
  intro n hn
  exact hxy (show π n ∈ Q.biUnion (fun τ => s.image τ) from
    Finset.mem_biUnion.mpr ⟨π, hπ, Finset.mem_image.mpr ⟨n, hn, rfl⟩⟩)

theorem spread_le (p : Bias) (Q : Family) {Y : Event} (hY : MeasurableSet Y) :
    (bern p).real (spread Q Y) ≤ (Q.card : ℝ) * (bern p).real Y := by
  refine (measureReal_biUnion_finset_le Q (fun π => rho π ⁻¹' Y)).trans ?_
  have h (π : Equiv.Perm ℕ) :
      (bern p).real (rho π ⁻¹' Y) = (bern p).real Y :=
    congrArg ENNReal.toReal (bern_preimage p π.injective hY)
  simp only [h, Finset.sum_const, nsmul_eq_mul, le_refl]

lemma cylinder_approx (p : Bias) {Y : Event} (hY : MeasurableSet Y) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (C : Event) (s : Finset ℕ), MeasurableSet C ∧ Supported (↑s : Set ℕ) C ∧
      (bern p).real (symmDiff C Y) < δ := by
  let M := measurableCylinders (fun _ : ℕ => Bool)
  have hM : ∃ D : Set Event, D.Countable ∧ D ⊆ M ∧ bern p (⋃₀ D)ᶜ = 0 := by
    exact ⟨{Set.univ}, countable_singleton _, singleton_subset_iff.mpr
      (univ_mem_measurableCylinders _), by simp⟩
  obtain ⟨C,hC,hδ'⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    isSetRing_measurableCylinders hM generateFrom_measurableCylinders.symm hY
    (ENNReal.ofReal_pos.mpr hδ)
  have hmeas : MeasurableSet C := MeasurableSet.of_mem_measurableCylinders hC
  obtain ⟨s,B,_,rfl⟩ := (mem_measurableCylinders _).mp hC
  refine ⟨_,s,hmeas,?_,ENNReal.toReal_lt_of_lt_ofReal hδ'⟩
  intro x y heq
  rw [mem_cylinder, mem_cylinder]
  have hres : s.restrict x = s.restrict y := funext fun i => heq i.property
  rw [hres]

theorem pass_to_borel (p : Bias) (Q : Family)
    (hfin : ∀ (C : Event) (s : Finset ℕ), MeasurableSet C → Supported (↑s : Set ℕ) C →
      min (8 * (bern p).real C) (15/16) ≤ (bern p).real (spread Q C))
    (Y : Event) (hY : MeasurableSet Y) :
    min (8 * (bern p).real Y) (15/16) ≤ (bern p).real (spread Q Y) := by
  by_contra! hbad
  let k := (Q.card : ℝ)
  let a := min (8 * (bern p).real Y) (15/16)
  let z := (bern p).real (spread Q Y)
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hk' : 0 < k + 8 := by linarith
  have ha : z < a := hbad
  obtain ⟨C,s,hC,hs,hε⟩ := cylinder_approx p hY ((a - z) / (k + 8))
    (div_pos (sub_pos.mpr ha) hk')
  let E := symmDiff C Y
  have he : MeasurableSet E := hC.symmDiff hY
  have h1 : Y ⊆ C ∪ E := by
    unfold E
    rw [Set.symmDiff_def]
    exact fun x hx => or_iff_not_imp_left.mpr fun hn => Or.inr ⟨hx,hn⟩
  have h2 : spread Q C ⊆ spread Q Y ∪ spread Q E := by
    intro x hx
    obtain ⟨π,hπ,hy⟩ := mem_spread.mp hx
    by_cases hm : rho π x ∈ Y
    · exact Or.inl (mem_spread.mpr ⟨π,hπ,hm⟩)
    · apply Or.inr
      refine mem_spread.mpr ⟨π,hπ,?_⟩
      unfold E
      rw [Set.symmDiff_def]
      exact Or.inl ⟨hy,hm⟩
  have h3 := (measureReal_mono (μ := bern p) h1).trans (measureReal_union_le C E)
  have h4 := (measureReal_mono (μ := bern p) h2).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl (spread_le p Q he)))
  have h5 : (bern p).real E * (k + 8) < a - z := (lt_div_iff₀ hk').mp hε
  have h6 : a ≤ 8 * (bern p).real Y := min_le_left _ _
  have h7 : a ≤ 15/16 := min_le_right _ _
  have h8 : 0 ≤ (bern p).real E := measureReal_nonneg
  change (bern p).real (spread Q C) ≤ z + k * (bern p).real E at h4
  rcases min_le_iff.mp (hfin C s hC hs) with h|h <;> linarith

end Expansion
end Prognostics.Borel
