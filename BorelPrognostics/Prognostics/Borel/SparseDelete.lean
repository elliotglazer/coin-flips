import Prognostics.Borel.SparsePrefix

/-!
# Deleting a prefix in a product measure

The deletion cost is controlled by the least mass of a prefix atom. This bound
is uniform in the event, and requires only independence of the two coordinate
sets in question.
-/

open MeasureTheory Filter Set
open scoped ENNReal Function

noncomputable section
namespace Prognostics.Borel.Sparse

def overwrite {n : ℕ} (w : Fin n → Bool) (x : Board) : Board :=
  fun i => if h : i < n then w ⟨i, h⟩ else x i

theorem measurable_overwrite {n : ℕ} (w : Fin n → Bool) :
    Measurable (overwrite w) := by
  refine measurable_pi_lambda _ fun i => ?_
  by_cases hi : i < n
  · simp only [overwrite, dif_pos hi]
    exact measurable_const
  · simp only [overwrite, dif_neg hi]
    exact measurable_pi_apply i

theorem supported_overwrite {n : ℕ} (w : Fin n → Bool) (E : Event) :
    Supported (Ici n) (overwrite w ⁻¹' E) := by
  intro x y hxy
  have he : overwrite w x = overwrite w y := by
    funext i
    by_cases hi : i < n
    · simp [overwrite, hi]
    · simp only [overwrite, dif_neg hi]
      exact hxy (le_of_not_gt hi)
  rw [mem_preimage, mem_preimage, he]

/-- A point lies here when some replacement of its first n bits belongs to E. -/
def erasePrefix (n : ℕ) (E : Event) : Event :=
  ⋃ w : Fin n → Bool, overwrite w ⁻¹' E

theorem subset_erasePrefix (n : ℕ) (E : Event) : E ⊆ erasePrefix n E := by
  intro x hx
  let w : Fin n → Bool := fun i => x i
  have he : overwrite w x = x := by
    funext i
    simp [overwrite, w]
  exact mem_iUnion.mpr ⟨w, show overwrite w x ∈ E from he.symm ▸ hx⟩

theorem erasePrefix_mono (n : ℕ) : Monotone (erasePrefix n) := by
  intro E F hEF
  exact iUnion_mono fun _ => preimage_mono hEF

theorem supported_erasePrefix {n m : ℕ} {E : Event} (hE : Supported (Iio m) E) :
    Supported (Ico n m) (erasePrefix n E) := by
  intro x y hxy
  simp only [erasePrefix, mem_iUnion, mem_preimage]
  refine exists_congr fun w => hE ?_
  intro i hi
  by_cases hin : i < n
  · simp [overwrite, hin]
  · simp only [overwrite, dif_neg hin]
    exact hxy ⟨le_of_not_gt hin, hi⟩

def wordEvent {n : ℕ} (w : Fin n → Bool) : Event :=
  {x | ∀ i : Fin n, x i = w i}

theorem supported_wordEvent {n : ℕ} (w : Fin n → Bool) :
    Supported (Iio n) (wordEvent w) := by
  intro x y hxy
  simp only [wordEvent, mem_setOf_eq]
  exact forall_congr' fun i => by rw [hxy (show i.val ∈ Iio n from i.isLt)]

theorem wordEvent_eq_cylinder {n : ℕ} (w : Fin n → Bool) :
    wordEvent w = PiNat.cylinder (overwrite w (fun _ => false)) n := by
  ext x
  rw [PiNat.mem_cylinder_iff]
  constructor
  · intro hx i hi
    simpa [overwrite, hi] using hx ⟨i, hi⟩
  · intro hx i
    simpa [overwrite, i.isLt] using hx i i.isLt

theorem matching_subset {n : ℕ} (w : Fin n → Bool) (E : Event) :
    wordEvent w ∩ overwrite w ⁻¹' E ⊆ E := by
  rintro x ⟨hx, he⟩
  have heq : overwrite w x = x := by
    funext i
    by_cases hi : i < n
    · simpa [overwrite, hi] using (hx ⟨i, hi⟩).symm
    · simp [overwrite, hi]
  rwa [mem_preimage, heq] at he

/-- If every initial word has mass at least c and the initial segment is independent
of the tail, prefix deletion costs at most a factor of c⁻¹. The multiplicative form
also applies when c vanishes. -/
theorem measure_erasePrefix {μ : Measure Board} {n : ℕ} {c : ℝ≥0∞}
    (hword : ∀ w : Fin n → Bool, c ≤ μ (wordEvent w))
    (hind : ∀ {E F : Event}, MeasurableSet E → MeasurableSet F →
      Supported (Iio n) E → Supported (Ici n) F → μ (E ∩ F) = μ E * μ F)
    {E : Event} (hE : MeasurableSet E) :
    c * μ (erasePrefix n E) ≤ μ E := by
  let B (w : Fin n → Bool) := overwrite w ⁻¹' E
  let D (w : Fin n → Bool) := wordEvent w ∩ B w
  have mA (w : Fin n → Bool) := (isOpen_of_prefix (supported_wordEvent w)).measurableSet
  have mB (w : Fin n → Bool) : MeasurableSet (B w) := hE.preimage (measurable_overwrite w)
  have mD (w : Fin n → Bool) : MeasurableSet (D w) := (mA w).inter (mB w)
  have hd : Pairwise (Disjoint on D) := by
    intro w v hne
    refine disjoint_left.mpr ?_
    intro x hx hy
    exact hne (funext fun i => (hx.1 i).symm.trans (hy.1 i))
  have hD (w : Fin n → Bool) : c * μ (B w) ≤ μ (D w) := by
    rw [show μ (D w) = μ (wordEvent w) * μ (B w) from
      hind (mA w) (mB w) (supported_wordEvent w) (supported_overwrite w E)]
    exact mul_le_mul_left (hword w) _
  calc
    _ ≤ c * ∑' w, μ (B w) := mul_le_mul_right (measure_iUnion_le B) _
    _ = ∑' w, c * μ (B w) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' w, μ (D w) := ENNReal.tsum_le_tsum hD
    _ = μ (⋃ w, D w) := (measure_iUnion hd mD).symm
    _ ≤ μ E := measure_mono (iUnion_subset fun w => matching_subset w E)

/-- Lower bound on the mass of every length-n prefix for a fixed bias. -/
theorem bern_wordEvent_lower (p : Bias) {n : ℕ} (w : Fin n → Bool) :
    min (ENNReal.ofReal p.val) (ENNReal.ofReal (1 - p.val)) ^ n ≤ bern p (wordEvent w) := by
  let a := min (ENNReal.ofReal p.val) (ENNReal.ofReal (1 - p.val))
  have hb (b : Bool) : a ≤ coin p {b} := by
    cases b <;> simp [coin, a]
  rw [wordEvent_eq_cylinder, PiNat.cylinder_eq_pi, bern,
    Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  calc
    _ = ∏ _i ∈ Finset.range n, a := by simp [a]
    _ ≤ _ := Finset.prod_le_prod' fun _ _ => hb _

end Prognostics.Borel.Sparse
