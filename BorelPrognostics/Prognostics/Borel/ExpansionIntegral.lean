import Prognostics.Borel.ExpansionOrtho
import Prognostics.Borel.ExpansionCount
import Prognostics.Borel.LawProduct
import Prognostics.Borel.ExpansionApprox

/-! # From finite Walsh polynomials to the expansion of cylinders -/

open MeasureTheory
noncomputable section
namespace Prognostics.Borel.Expansion

def Shows (p : Bias) (E : Event) (d : Finset (Finset ℕ)) (a : Finset ℕ → ℝ) : Prop :=
  ∀ x, E.indicator (fun _ => (1:ℝ)) x = ∑ s ∈ d, a s * walsh p s x

theorem mean (p : Bias) {E : Event} (hE : MeasurableSet E) {d : Finset (Finset ℕ)}
    {a : Finset ℕ → ℝ} (h0 : ∅ ∈ d) (h : Shows p E d a) :
    (bern p).real E = a ∅ := by
  have h' : (bern p).real E = ∫ x, E.indicator (fun _ => (1:ℝ)) x ∂bern p :=
    (integral_indicator_one hE).symm
  unfold Shows at h
  rw [h']
  simp_rw [h]
  rw [integral_finsetSum d (f := fun s x => a s * walsh p s x)
    (fun s _ => cont_int p (continuous_const.mul (walsh_continuous p s)))]
  rw [Finset.sum_eq_single_of_mem ∅ h0]
  · simp
  · intro s _ hs
    have ho : (∫ x, walsh p s x ∂bern p) = 0 := by simpa using ortho p s ∅ hs
    rw [integral_const_mul, ho, mul_zero]

theorem pair_sum (p : Bias) (d e : Finset (Finset ℕ)) (a b : Finset ℕ → ℝ)
    (T : Finset ℕ → Finset ℕ) (ht : ∀ s, weight p (T s) = weight p s) :
    (∫ x, (∑ s ∈ d, a s * walsh p (T s) x) * (∑ t ∈ e, b t * walsh p t x) ∂bern p) =
      ∑ s ∈ d, ∑ t ∈ e, if T s = t then a s * b t * weight p s else 0 := by
  have hi (s t : Finset ℕ) : Continuous
      (fun x => (a s * walsh p (T s) x) * (b t * walsh p t x)) :=
    (continuous_const.mul (walsh_continuous p _)).mul
      (continuous_const.mul (walsh_continuous p _))
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun s _ => cont_int p (continuous_finsetSum _ fun t _ => hi s t))]
  apply Finset.sum_congr rfl
  intro s _
  rw [integral_finsetSum _ (fun t _ => cont_int p (hi s t))]
  apply Finset.sum_congr rfl
  intro t _
  simp_rw [mul_mul_mul_comm (a s) _ (b t)]
  rw [integral_const_mul]
  split
  · rename_i he
    subst t
    rw [← ht]
    rfl
  · rename_i hne
    rw [ortho p _ _ hne, mul_zero]

theorem energy_exact (p : Bias) {E : Event} (hE : MeasurableSet E) {d : Finset (Finset ℕ)}
    {a : Finset ℕ → ℝ} (h : Shows p E d a) :
    energy d a (weight p) = (bern p).real E := by
  have h' : (bern p).real E = ∫ x, E.indicator (fun _ => (1:ℝ)) x *
      E.indicator (fun _ => (1:ℝ)) x ∂bern p := by
    rw [← integral_indicator_one hE]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ E <;> simp [hx]
  unfold Shows at h
  rw [h']
  simp_rw [h]
  rw [pair_sum p d d a a (fun s => s) (fun _ => rfl)]
  unfold energy
  refine Finset.sum_congr rfl (fun s hs => ?_)
  simp [hs, sq]

theorem mean_move_inter (p : Bias) (i : ℕ) {Y W : Event} (hY : MeasurableSet Y)
    (hi : rho (perm i) ⁻¹' Y ⊆ W) :
    (bern p).real Y =
      ∫ x, Y.indicator (fun _ => (1:ℝ)) (rho (perm i) x) *
        W.indicator (fun _ => (1:ℝ)) x ∂bern p := by
  have heq : (bern p).real (rho (perm i) ⁻¹' Y) = (bern p).real Y :=
    congrArg ENNReal.toReal (bern_preimage p (perm i).injective hY)
  rw [← heq, ← integral_indicator_one (hY.preimage (measurable_rho _))]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : rho (perm i) x ∈ Y
  · have hW : x ∈ W := hi hx
    simp [hW, hx]
  · simp [hx]

theorem covariance (p : Bias) (i : ℕ) {Y W : Event}
    (hY : MeasurableSet Y) (hW : MeasurableSet W) (hi : rho (perm i) ⁻¹' Y ⊆ W)
    {d e : Finset (Finset ℕ)} {a b : Finset ℕ → ℝ}
    (hd : ∅ ∈ d) (he : ∅ ∈ e) (ha : Shows p Y d a) (hb : Shows p W e b) :
    (bern p).real Y - (bern p).real Y * (bern p).real W =
      cross (d.erase ∅) e a b (weight p) i := by
  have h := mean_move_inter p i hY hi
  have hm (s : Finset ℕ) (x : Board) : walsh p s (rho (perm i) x) =
      walsh p (moved i s) x := by
    unfold walsh moved
    rw [Finset.prod_map]
    rfl
  have hy := mean p hY hd ha
  have hw := mean p hW he hb
  unfold Shows at ha hb
  simp_rw [ha, hb, hm] at h
  rw [pair_sum p d e a b (moved i) (fun s => weight_map p s (perm i).toEmbedding),
    ← Finset.add_sum_erase _ _ hd] at h
  have hh : (∑ t ∈ e, if moved i ∅ = t then a ∅ * b t * weight p ∅ else 0)
      = a ∅ * b ∅ := by simp [moved, he]
  rw [hh, ← hy, ← hw] at h
  unfold cross
  linarith only [h]

theorem expansion_poly (p : Bias) (u : Finset ℕ) (hu : u.card = 65536)
    {Y W : Event} (hY : MeasurableSet Y) (hW : MeasurableSet W)
    (hPY : IsPoly p Y) (hPW : IsPoly p W)
    (hi : ∀ i ∈ u, rho (perm i) ⁻¹' Y ⊆ W) :
    min (8 * (bern p).real Y) (15 / 16) ≤ (bern p).real W := by
  obtain ⟨d,a,hd,ha⟩ := hPY
  obtain ⟨e,b,he,hb⟩ := hPW
  refine expansion_count (d.erase ∅) e a b (weight p) (Finset.notMem_erase _ _)
    (weight_nonneg p) (fun i s => weight_map p s (perm i).toEmbedding)
    u hu _ _ measureReal_nonneg ?_ (energy_exact p hW hb).le
    (fun i hi' => (covariance p i hY hW (hi i hi') hd he ha hb).le)
  rw [← energy_exact p hY ha]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
    (fun _ _ _ => mul_nonneg (sq_nonneg _) (weight_nonneg _ _))

end Prognostics.Borel.Expansion

namespace Prognostics.Borel
open Expansion

theorem uniformExpansion : UniformExpansion := by
  classical
  let u := Finset.range 65536
  let Q := u.image perm
  refine ⟨Q, fun p _ _ Y hY => pass_to_borel p Q ?_ Y hY⟩
  intro C s hC hs
  refine expansion_poly p u (Finset.card_range _) hC (meas_spread Q hC)
    (poly_of_supported p hs) (poly_of_supported p (supported_spread Q hs)) ?_
  intro i hi x hx
  exact mem_spread.mpr ⟨perm i, Finset.mem_image.mpr ⟨i,hi,rfl⟩, hx⟩

end Prognostics.Borel
