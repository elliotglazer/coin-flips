import Prognostics.Borel.Basic
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# Empirical bias of a Bernoulli board

The event `biasEvent D` requires actual convergence, including when `0 ∈ D`.
The total estimator takes value zero on the exceptional set. The proofs
work at both endpoint biases and use no measurability assumption about
the set of biases when computing the probability of the event.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

noncomputable section
namespace Prognostics.Borel

/-- Encode a head by one and a tail by zero. -/
def headValue (b : Bool) : ℝ := if b then 1 else 0

theorem measurable_headValue : Measurable headValue := measurable_of_finite _

/-- Proportion of heads among the first `n` bits, with the empty average set to zero. -/
def frequency (x : Board) (n : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n, headValue (x i)) / n

theorem measurable_frequency (n : ℕ) : Measurable (fun x => frequency x n) :=
  (Finset.measurable_sum (f := fun (i : ℕ) (x : Board) => headValue (x i))
    (Finset.range n) fun i _ => measurable_headValue.comp (measurable_pi_apply i)).div_const _

theorem frequency_mem_Icc (x : Board) (n : ℕ) :
    frequency x n ∈ Set.Icc (0 : ℝ) 1 := by
  have hb (b : Bool) : headValue b ∈ Set.Icc (0 : ℝ) 1 := by
    cases b <;> simp [headValue]
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ => (hb (x i)).1) (Nat.cast_nonneg n)
  · by_cases hn : n = 0
    · simp [frequency, hn]
    rw [frequency, div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)), one_mul]
    exact (Finset.sum_le_sum (s := Finset.range n) fun i _ => (hb (x i)).2).trans
      (by simp)

/-- The empirical limit exists and equals the specified bias. -/
def frequencySet (p : Bias) : Event :=
  {x | Tendsto (frequency x) atTop (𝓝 (p : ℝ))}

theorem measurableSet_frequencySet (p : Bias) : MeasurableSet (frequencySet p) :=
  measurableSet_tendsto (l := atTop) (𝓝 (p : ℝ)) measurable_frequency

/-- Domain of the partial empirical limit. -/
def frequencyDomain : Event := {x | ∃ a : ℝ, Tendsto (frequency x) atTop (𝓝 a)}

theorem measurableSet_frequencyDomain : MeasurableSet frequencyDomain :=
  measurableSet_exists_tendsto (l := atTop) measurable_frequency

theorem mem_frequencyDomain_iff {x : Board} :
    x ∈ frequencyDomain ↔ ∃ p : Bias, x ∈ frequencySet p := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨⟨a, isClosed_Icc.mem_of_tendsto ha
      (Eventually.of_forall (frequency_mem_Icc x))⟩, ha⟩
  · rintro ⟨p, hp⟩
    exact ⟨p.val, hp⟩

open scoped Classical in
private def estimateReal : Board → ℝ :=
  frequencyDomain.piecewise (fun x => limUnder atTop (frequency x)) (fun _ => 0)

private theorem estimateReal_of_mem_frequencySet {x : Board} {p : Bias}
    (h : x ∈ frequencySet p) : estimateReal x = p.val := by
  have hx := mem_frequencyDomain_iff.mpr ⟨p, h⟩
  simp only [estimateReal, Set.piecewise, if_pos hx]
  exact Tendsto.limUnder_eq h

private theorem estimateReal_mem (x : Board) : estimateReal x ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hx : x ∈ frequencyDomain
  · obtain ⟨p, hp⟩ := mem_frequencyDomain_iff.mp hx
    rw [estimateReal_of_mem_frequencySet hp]
    exact p.property
  · simp [estimateReal, Set.piecewise, hx]

/-- Empirical limit, extended by zero on divergent boards. -/
def estimate (x : Board) : Bias := ⟨estimateReal x, estimateReal_mem x⟩

theorem measurable_estimate : Measurable estimate := by
  have hlim : Measurable (fun x => limUnder atTop (frequency x)) :=
    (StronglyMeasurable.limUnder (l := atTop) (f := fun n x => frequency x n)
      fun n => (measurable_frequency n).stronglyMeasurable).measurable
  have hr : Measurable estimateReal :=
    Measurable.piecewise measurableSet_frequencyDomain hlim measurable_const
  exact hr.subtype_mk

theorem estimate_of_mem_frequencySet {x : Board} {p : Bias}
    (h : x ∈ frequencySet p) : estimate x = p :=
  Subtype.ext (estimateReal_of_mem_frequencySet h)

theorem estimate_of_notMem_frequencyDomain {x : Board}
    (h : x ∉ frequencyDomain) : (estimate x : ℝ) = 0 := by
  simp [estimate, estimateReal, Set.piecewise, h]

theorem mem_frequencySet_estimate {x : Board} (hx : x ∈ frequencyDomain) :
    x ∈ frequencySet (estimate x) := by
  obtain ⟨p, hp⟩ := mem_frequencyDomain_iff.mp hx
  rwa [estimate_of_mem_frequencySet hp]

theorem frequencySet_disjoint {p q : Bias} (h : p ≠ q) :
    Disjoint (frequencySet p) (frequencySet q) :=
  Set.disjoint_left.mpr fun _ hp hq =>
    h ((estimate_of_mem_frequencySet hp).symm.trans (estimate_of_mem_frequencySet hq))

/-- The bias event of the manuscript, defined on the domain of convergence. -/
def biasEvent (D : Set Bias) : Event := {x | ∃ p ∈ D, x ∈ frequencySet p}

theorem biasEvent_eq (D : Set Bias) :
    biasEvent D = frequencyDomain ∩ estimate ⁻¹' D := by
  ext x
  constructor
  · rintro ⟨p, hp, hx⟩
    refine ⟨mem_frequencyDomain_iff.mpr ⟨p, hx⟩, ?_⟩
    change estimate x ∈ D
    rwa [estimate_of_mem_frequencySet hx]
  · rintro ⟨hx, hD⟩
    exact ⟨estimate x, hD, mem_frequencySet_estimate hx⟩

theorem measurableSet_biasEvent {D : Set Bias} (hD : MeasurableSet D) :
    MeasurableSet (biasEvent D) := by
  rw [biasEvent_eq]
  exact measurableSet_frequencyDomain.inter (hD.preimage measurable_estimate)

@[simp] theorem biasEvent_singleton (p : Bias) : biasEvent {p} = frequencySet p := by
  ext x
  simp [biasEvent]

@[simp] theorem biasEvent_univ : biasEvent Set.univ = frequencyDomain := by
  simp [biasEvent_eq]

/-- Evaluation of a single coordinate has the same distribution as the base coin. -/
theorem identDistrib_headValue (p : Bias) (i : ℕ) :
    IdentDistrib (fun x : Board => headValue (x i)) headValue (bern p) (coin p) := by
  have h : IdentDistrib (fun x : Board => x i) id (bern p) (coin p) :=
    ⟨(measurable_pi_apply i).aemeasurable, measurable_id.aemeasurable,
     (Measure.infinitePi_map_eval (fun _ : ℕ => coin p) i).trans (Measure.map_id.symm)⟩
  exact h.comp measurable_headValue

theorem integral_headValue_coin (p : Bias) :
    ∫ b, headValue b ∂coin p = (p : ℝ) := by
  rw [integral_fintype Integrable.of_finite]
  simp [headValue, Measure.real, coin, ENNReal.toReal_ofReal p.property.1]

/-- The actual strong law, specialized to the infinite product of `coin p`. -/
theorem frequencySet_ae (p : Bias) : ∀ᵐ x ∂bern p, x ∈ frequencySet p := by
  let X : ℕ → Board → ℝ := fun i x => headValue (x i)
  have hi : iIndepFun X (bern p) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => coin p) (X := fun _ => headValue)
      (fun _ => measurable_headValue)
  have h0 : Integrable (X 0) (bern p) :=
    (identDistrib_headValue p 0).integrable_iff.mpr Integrable.of_finite
  have hm : (∫ x, X 0 x ∂bern p) = p.val :=
    (identDistrib_headValue p 0).integral_eq.trans (integral_headValue_coin p)
  have hs := strong_law_ae_real X h0 (fun _ _ h => hi.indepFun h)
    (fun i => (identDistrib_headValue p i).trans (identDistrib_headValue p 0).symm)
  rw [hm] at hs
  exact hs

theorem estimate_ae (p : Bias) : ∀ᵐ x ∂bern p, estimate x = p :=
  (frequencySet_ae p).mono fun _ hx => estimate_of_mem_frequencySet hx

theorem frequencyDomain_ae (p : Bias) : ∀ᵐ x ∂bern p, x ∈ frequencyDomain :=
  (frequencySet_ae p).mono fun _ hx => mem_frequencyDomain_iff.mpr ⟨p, hx⟩

theorem biasEvent_ae_iff (p : Bias) (D : Set Bias) :
    ∀ᵐ x ∂bern p, x ∈ biasEvent D ↔ p ∈ D := by
  rw [biasEvent_eq]
  filter_upwards [frequencyDomain_ae p, estimate_ae p] with x hx he
  simp [hx, he]

theorem bern_biasEvent_of_mem {p : Bias} {D : Set Bias} (h : p ∈ D) :
    bern p (biasEvent D) = 1 := by
  have he : biasEvent D =ᵐ[bern p] (Set.univ : Event) := by
    filter_upwards [biasEvent_ae_iff p D] with x hx
    exact propext ⟨fun _ => Set.mem_univ x, fun _ => hx.mpr h⟩
  exact (measure_congr he).trans measure_univ

theorem bern_biasEvent_of_notMem {p : Bias} {D : Set Bias} (h : p ∉ D) :
    bern p (biasEvent D) = 0 := by
  have he : biasEvent D =ᵐ[bern p] (∅ : Event) := by
    filter_upwards [biasEvent_ae_iff p D] with x hx
    exact propext ⟨fun hx' => h (hx.mp hx'), False.elim⟩
  exact (measure_congr he).trans measure_empty

theorem bern_frequencySet_self (p : Bias) : bern p (frequencySet p) = 1 := by
  rw [← biasEvent_singleton]
  exact bern_biasEvent_of_mem (Set.mem_singleton p)

theorem bern_frequencySet_ne {p q : Bias} (h : p ≠ q) : bern p (frequencySet q) = 0 := by
  rw [← biasEvent_singleton]
  exact bern_biasEvent_of_notMem h

end Prognostics.Borel
