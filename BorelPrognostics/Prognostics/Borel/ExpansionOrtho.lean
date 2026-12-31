import Prognostics.Borel.ExpansionPoly
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Independence.InfinitePi

/-! # Orthogonality of finite Walsh monomials -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
namespace Prognostics.Borel.Expansion

theorem walsh_continuous (p : Bias) (s : Finset ℕ) : Continuous (walsh p s) := by
  exact continuous_finsetProd _ fun i _ => (continuous_of_discreteTopology (f := bit p)).comp
    (continuous_apply i)

theorem cont_int {f : Board → ℝ} (p : Bias) (hf : Continuous f) :
    Integrable f (bern p) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem bit_integral (p : Bias) : (∫ b, bit p b ∂coin p) = 0 := by
  unfold coin
  have h (a : ℝ) (b : Bool) :
      Integrable (bit p) (ENNReal.ofReal a • Measure.dirac b) := by
    letI : IsFiniteMeasure (ENNReal.ofReal a • Measure.dirac b) :=
      ⟨by simp [Measure.smul_apply, ENNReal.ofReal_lt_top]⟩
    exact (continuous_of_discreteTopology (f := bit p)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_add_measure (h _ _) (h _ _),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal p.property.1, ENNReal.toReal_ofReal (sub_nonneg.mpr p.property.2)]
  simp [bit]
  ring

theorem bit_integral_coord (p : Bias) (n : ℕ) :
    (∫ x, bit p (x n) ∂bern p) = 0 := by
  let X : Board → Bool := fun x => x n
  have hX : Measurable X := measurable_pi_apply n
  have hb : Measurable (bit p) := continuous_of_discreteTopology.measurable
  change (∫ x, bit p (X x) ∂bern p) = 0
  rw [← integral_map hX.aemeasurable hb.aestronglyMeasurable]
  have hi : (bern p).map X = coin p :=
    Measure.infinitePi_map_eval (fun _ : ℕ => coin p) n
  rw [hi, bit_integral]

theorem factor (p : Bias) (s : Finset ℕ) (f : ℕ → Bool → ℝ) :
    (∫ x, ∏ i ∈ s, f i (x i) ∂bern p) = ∏ i ∈ s, ∫ b, f i b ∂coin p := by
  have hi : iIndepFun (fun (n : ℕ) (x : Board) => x n) (bern p) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => coin p)
      (X := fun _ => id) (fun _ => measurable_id)
  have hj : iIndepFun (fun (i : s) (x : Board) => x i.val) (bern p) :=
    hi.precomp (g := fun i : s => i.val) Subtype.val_injective
  have hf (i : ℕ) : Measurable (f i) := continuous_of_discreteTopology.measurable
  have hcoe (x : Board) : (∏ i ∈ s, f i (x i)) = ∏ i : s, f i.val (x i.val) :=
    (Finset.prod_coe_sort s (fun i => f i (x i))).symm
  simp_rw [hcoe]
  rw [← Finset.prod_coe_sort s (fun i => ∫ b, f i b ∂coin p)]
  rw [hj.integral_fun_prod_comp (f := fun i => f i.val)
    (fun i => (measurable_pi_apply i.val).aemeasurable)
    (fun i => (hf i.val).aestronglyMeasurable)]
  refine Finset.prod_congr rfl ?_
  intro i _
  have hX : Measurable (fun x : Board => x i.val) := measurable_pi_apply _
  rw [← integral_map hX.aemeasurable (hf i.val).aestronglyMeasurable]
  have he : (bern p).map (fun x => x i.val) = coin p :=
    Measure.infinitePi_map_eval (fun _ : ℕ => coin p) i.val
  rw [he]

def atom (p : Bias) (s : Finset ℕ) (i : ℕ) (b : Bool) : ℝ :=
  if i ∈ s then bit p b else 1

theorem walsh_extend (p : Bias) {s u : Finset ℕ} (h : s ⊆ u) (x : Board) :
    walsh p s x = ∏ i ∈ u, atom p s i (x i) := by
  calc
    _ = ∏ i ∈ s, atom p s i (x i) :=
      Finset.prod_congr rfl (fun i hi => (if_pos hi).symm)
    _ = _ := Finset.prod_subset h (fun _ _ hn => if_neg hn)

theorem ortho_left (p : Bias) (s t : Finset ℕ) (i : ℕ) (hi : i ∈ s) (hj : i ∉ t) :
    (∫ x, walsh p s x * walsh p t x ∂bern p) = 0 := by
  have h1 : s ⊆ s ∪ t := Finset.subset_union_left
  have h2 : t ⊆ s ∪ t := Finset.subset_union_right
  simp_rw [walsh_extend p h1,
    walsh_extend p h2,
    ← Finset.prod_mul_distrib]
  rw [factor p (s ∪ t) (fun j b => atom p s j b * atom p t j b)]
  apply Finset.prod_eq_zero (Finset.mem_union_left t hi)
  simp [atom, hi, hj, bit_integral]

theorem ortho (p : Bias) (s t : Finset ℕ) (h : s ≠ t) :
    (∫ x, walsh p s x * walsh p t x ∂bern p) = 0 := by
  by_cases hst : s ⊆ t
  · have hts : ¬ t ⊆ s := fun ht => h (Finset.Subset.antisymm hst ht)
    obtain ⟨i,hi,hj⟩ := Finset.not_subset.mp hts
    simp_rw [mul_comm (walsh p s _) (walsh p t _)]
    exact ortho_left p t s i hi hj
  · obtain ⟨i,hi,hj⟩ := Finset.not_subset.mp hst
    exact ortho_left p s t i hi hj

def weight (p : Bias) (s : Finset ℕ) : ℝ := ∫ x, walsh p s x * walsh p s x ∂bern p

lemma weight_nonneg (p : Bias) (s : Finset ℕ) : 0 ≤ weight p s :=
  integral_nonneg (fun _ => mul_self_nonneg _)

@[simp] theorem weight_empty (p : Bias) : weight p ∅ = 1 := by
  simp [weight]

theorem weight_map (p : Bias) (s : Finset ℕ) (g : ℕ ↪ ℕ) :
    weight p (s.map g) = weight p s := by
  have h (t : Finset ℕ) : weight p t =
      ∏ _i ∈ t, (∫ b, bit p b * bit p b ∂coin p) := by
    unfold weight walsh
    simp_rw [← Finset.prod_mul_distrib]
    exact factor p t (fun _ b => bit p b * bit p b)
  simp only [h, Finset.prod_map]

end Prognostics.Borel.Expansion
