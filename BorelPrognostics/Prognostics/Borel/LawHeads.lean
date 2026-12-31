import Prognostics.Borel.LawKernel

/-! # A determining family for laws of binary sequences

Probabilities of all-heads events alone determine a binary law. Such a
probability under a Bernoulli mixture is the corresponding ordinary moment.
-/

open MeasureTheory MeasurableSpace
open scoped ENNReal
noncomputable section
namespace Prognostics.Borel

/-- The coordinates in `s` must all be heads. All other coordinates are free. -/
def headsOn (s : Finset ℕ) : Event := {x | ∀ i ∈ s, x i = true}

@[simp] theorem mem_headsOn {s : Finset ℕ} {x : Board} :
    x ∈ headsOn s ↔ ∀ i ∈ s, x i = true := Iff.rfl

@[simp] theorem headsOn_empty : headsOn ∅ = Set.univ := by
  ext
  simp

theorem headsOn_pi (s : Finset ℕ) :
    headsOn s = Set.pi (s : Set ℕ) (fun _ => ({true} : Set Bool)) := rfl

theorem measurableSet_headsOn (s : Finset ℕ) : MeasurableSet (headsOn s) := by
  rw [headsOn_pi]
  exact .pi s.countable_toSet fun _ _ => measurableSet_singleton _

theorem isPiSystem_headsOn : IsPiSystem (Set.range headsOn) := by
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ _
  refine ⟨s ∪ t, ?_⟩
  ext x
  simp only [mem_headsOn, Set.mem_inter_iff, Finset.mem_union]
  exact ⟨fun h => ⟨fun i hi => h i (.inl hi), fun i hi => h i (.inr hi)⟩,
    fun h i hi => hi.elim (h.1 i) (h.2 i)⟩

theorem generateFrom_headsOn :
    generateFrom (Set.range headsOn) = (inferInstance : MeasurableSpace Board) := by
  apply le_antisymm
  · apply generateFrom_le
    rintro _ ⟨s, rfl⟩
    exact measurableSet_headsOn s
  · change MeasurableSpace.pi ≤ generateFrom (Set.range headsOn)
    rw [MeasurableSpace.pi_eq_generateFrom_projections]
    apply generateFrom_le
    rintro _ ⟨i, A, _, rfl⟩
    have hh : MeasurableSet[generateFrom (Set.range headsOn)] (headsOn {i}) :=
      measurableSet_generateFrom (Set.mem_range_self _)
    by_cases ht : true ∈ A <;> by_cases hf : false ∈ A
    · rw [show (Function.eval i : Board → Bool) ⁻¹' A = Set.univ by
        ext x
        change x i ∈ A ↔ True
        cases x i <;> simp [ht, hf]]
      exact .univ
    · rw [show (Function.eval i : Board → Bool) ⁻¹' A = headsOn {i} by
        ext x
        simp only [Set.mem_preimage, Function.eval, mem_headsOn,
          Finset.mem_singleton, forall_eq]
        cases x i <;> simp [ht, hf]]
      exact hh
    · rw [show (Function.eval i : Board → Bool) ⁻¹' A = (headsOn {i})ᶜ by
        ext x
        simp only [Set.mem_preimage, Function.eval, Set.mem_compl_iff, mem_headsOn,
          Finset.mem_singleton, forall_eq]
        cases x i <;> simp [ht, hf]]
      exact hh.compl
    · rw [show (Function.eval i : Board → Bool) ⁻¹' A = ∅ by
        ext x
        change x i ∈ A ↔ False
        cases x i <;> simp [ht, hf]]
      exact @MeasurableSet.empty Board (generateFrom (Set.range headsOn))

/-- Equality on all finite all-heads events determines a finite measure. -/
theorem ext_headsOn {μ ν : Measure Board} [IsFiniteMeasure μ]
    (h : ∀ s, μ (headsOn s) = ν (headsOn s)) : μ = ν := by
  refine ext_of_generate_finite _ generateFrom_headsOn.symm isPiSystem_headsOn ?_ ?_
  · rintro _ ⟨s, rfl⟩
    exact h s
  · simpa only [headsOn_empty] using h ∅

theorem bern_headsOn (p : Bias) (s : Finset ℕ) :
    bern p (headsOn s) = ENNReal.ofReal (p.val ^ s.card) := by
  rw [headsOn_pi, bern, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _),
    ENNReal.ofReal_pow p.property.1]
  simp [coin]

theorem bind_bern_headsOn (ν : Measure Bias) [IsFiniteMeasure ν] (s : Finset ℕ) :
    (ν.bind bern) (headsOn s) = ENNReal.ofReal (∫ p : Bias, p.val ^ s.card ∂ν) := by
  have hi : Integrable (fun p : Bias => p.val ^ s.card) ν := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg p.property.1 _)]
    exact pow_le_one₀ p.property.1 p.property.2
  rw [Measure.bind_apply (measurableSet_headsOn s) measurable_bern.aemeasurable,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun p => pow_nonneg p.property.1 _)]
  exact lintegral_congr fun p => bern_headsOn p s

end Prognostics.Borel
