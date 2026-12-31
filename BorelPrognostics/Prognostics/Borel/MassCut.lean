import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms

/-! # A measurable choice of a subevent of prescribed mass

Given a measurable injection into the real line, take all rational initial
segments whose mass is small enough. For a finite atomless measure the union
has exactly the prescribed mass. The opposite tails cover the rest up to at
most one point. This avoids choosing a quantile, even for zero or full mass.

Only countably many evaluations of the measure occur. Consequently the
construction is measurable even when the measure and target vary with the
sample, as in the application to prescribed Bernoulli profiles.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Prognostics.Borel

variable {Ω : Type*} [MeasurableSpace Ω] {C : Set Ω} {z : Ω → ℝ}

/-- The rational initial segments of `C` in the order induced by `z`. -/
def massPrefix (C : Set Ω) (z : Ω → ℝ) (q : ℚ) : Set Ω :=
  C ∩ {x | z x ≤ (q : ℝ)}

theorem measurableSet_massPrefix (hC : MeasurableSet C) (hz : Measurable z) (q : ℚ) :
    MeasurableSet (massPrefix C z q) :=
  hC.inter (measurableSet_le hz measurable_const)

omit [MeasurableSpace Ω] in
theorem massPrefix_mono (C : Set Ω) (z : Ω → ℝ) : Monotone (massPrefix C z) := by
  intro q r h x hx
  refine ⟨hx.1, ?_⟩
  change z x ≤ (r : ℝ)
  exact le_trans (show z x ≤ (q : ℝ) from hx.2) (Rat.cast_le.mpr h)

/-- All rational initial segments that fit inside the prescribed mass. -/
def massCut (C : Set Ω) (z : Ω → ℝ) (μ : Measure Ω) (a : ℝ≥0∞) : Set Ω :=
  ⋃ q ∈ {r : ℚ | μ (massPrefix C z r) ≤ a}, massPrefix C z q

theorem mem_massCut {μ : Measure Ω} {a : ℝ≥0∞} {x : Ω} :
    x ∈ massCut C z μ a ↔ ∃ q : ℚ, μ (massPrefix C z q) ≤ a ∧ x ∈ massPrefix C z q := by
  simp only [massCut, mem_iUnion, mem_setOf_eq, exists_prop]

theorem massCut_subset (C : Set Ω) (z : Ω → ℝ) (μ : Measure Ω) (a : ℝ≥0∞) :
    massCut C z μ a ⊆ C := by
  intro x hx
  obtain ⟨_, _, hx⟩ := mem_massCut.mp hx
  exact hx.1

theorem measure_massCut_le (C : Set Ω) (z : Ω → ℝ) (μ : Measure Ω) (a : ℝ≥0∞) :
    μ (massCut C z μ a) ≤ a := by
  rw [massCut, measure_biUnion_eq_iSup (Set.to_countable _)]
  · exact iSup_le fun _ => iSup_le fun h => h
  · intro q hq r hr
    rcases le_total q r with h | h
    · exact ⟨r, hr, massPrefix_mono C z h, Subset.rfl⟩
    · exact ⟨q, hq, Subset.rfl, massPrefix_mono C z h⟩

/-- The initial segment union has the exact target mass, since rational cuts
separate points and the possible one-point gap has zero mass. -/
theorem measure_massCut (hC : MeasurableSet C) (hz : Measurable z) (hinj : Function.Injective z)
    (μ : Measure Ω) [IsFiniteMeasure μ] [NoAtoms μ] {a : ℝ≥0∞} (ha : a ≤ μ C) :
    μ (massCut C z μ a) = a := by
  let T := {r : ℚ | a < μ (massPrefix C z r)}
  let R := ⋃ r ∈ T, C \ massPrefix C z r
  have hR : μ R ≤ μ C - a := by
    unfold R
    rw [measure_biUnion_eq_iSup (Set.to_countable _)]
    · refine iSup_le fun r => iSup_le fun hr => ?_
      rw [measure_diff (show massPrefix C z r ⊆ C from inter_subset_left)
        (measurableSet_massPrefix hC hz r).nullMeasurableSet (measure_ne_top μ _)]
      exact tsub_le_tsub_left (le_of_lt hr) _
    · intro q hq r hr
      rcases le_total q r with h | h
      · exact ⟨q, hq, Subset.rfl, diff_subset_diff_right (massPrefix_mono C z h)⟩
      · exact ⟨r, hr, diff_subset_diff_right (massPrefix_mono C z h), Subset.rfl⟩
  let G := C \ (massCut C z μ a ∪ R)
  have hgap : ∀ x ∈ G, ∀ y ∈ G, z x ≤ z y := by
    intro x hx y hy
    by_contra! h
    obtain ⟨r, hyr, hrx⟩ := exists_rat_btwn h
    rcases le_or_gt (μ (massPrefix C z r)) a with hr | hr
    · exact hy.2 (.inl (mem_massCut.mpr ⟨r, hr, hy.1, hyr.le⟩))
    · exact hx.2 (.inr (mem_iUnion₂.mpr ⟨r, hr, hx.1, fun h' => hrx.not_ge h'.2⟩))
  have hG : G.Subsingleton := fun x hx y hy =>
    hinj (le_antisymm (hgap x hx y hy) (hgap y hy x hx))
  have hcover : C ⊆ (massCut C z μ a ∪ R) ∪ G := by
    intro x hx
    by_cases h : x ∈ massCut C z μ a ∪ R
    · exact .inl h
    · exact .inr ⟨hx, h⟩
  refine le_antisymm (measure_massCut_le _ _ _ _) ?_
  apply (ENNReal.add_le_add_iff_right
    (ne_top_of_le_ne_top (measure_ne_top μ C) (tsub_le_self (a := μ C) (b := a)))).mp
  calc
    a + (μ C - a) = μ C := add_tsub_cancel_of_le ha
    _ ≤ μ ((massCut C z μ a ∪ R) ∪ G) := measure_mono hcover
    _ ≤ μ (massCut C z μ a ∪ R) + μ G := measure_union_le _ _
    _ = μ (massCut C z μ a ∪ R) := by rw [hG.measure_zero μ, add_zero]
    _ ≤ μ (massCut C z μ a) + μ R := measure_union_le _ _
    _ ≤ μ (massCut C z μ a) + (μ C - a) := add_le_add_right hR _

/-- Measurability for a family of cuts evaluated at the sample itself. -/
theorem measurableSet_massCut_diagonal (hC : MeasurableSet C) (hz : Measurable z)
    {κ : Ω → Measure Ω} (hκ : ∀ E, MeasurableSet E → Measurable (fun x => κ x E))
    {a : Ω → ℝ≥0∞} (ha : Measurable a) :
    MeasurableSet {x | x ∈ massCut C z (κ x) (a x)} := by
  have h : {x | x ∈ massCut C z (κ x) (a x)} =
      ⋃ r : ℚ, {x | κ x (massPrefix C z r) ≤ a x} ∩ massPrefix C z r := by
    ext x
    simp only [mem_setOf_eq, mem_massCut, mem_iUnion, mem_inter_iff]
  rw [h]
  exact MeasurableSet.iUnion fun r =>
    (measurableSet_le (hκ _ (measurableSet_massPrefix hC hz r)) ha).inter
      (measurableSet_massPrefix hC hz r)

/-- If an observable identifies the parameter almost surely under each
atomless law, a single measurable subevent realizes the whole mass profile.
The parameter set `D` need not be measurable. -/
theorem prescribed_mass_family [StandardBorelSpace Ω]
    {Θ : Type*} [MeasurableSpace Θ] {κ : Θ → Measure Ω} [∀ p, IsFiniteMeasure (κ p)]
    (hκ : ∀ E, MeasurableSet E → Measurable (fun p => κ p E))
    {L : Ω → Θ} (hL : Measurable L) {D : Set Θ}
    (hrecover : ∀ p ∈ D, ∀ᵐ x ∂κ p, L x = p) (hatoms : ∀ p ∈ D, NoAtoms (κ p))
    (hC : MeasurableSet C) {a : Θ → ℝ≥0∞} (ha : Measurable a)
    (hle : ∀ p ∈ D, a p ≤ κ p C) :
    ∃ K : Set Ω, MeasurableSet K ∧ K ⊆ C ∧ ∀ p ∈ D, κ p K = a p := by
  let K := {x | x ∈ massCut C (embeddingReal Ω) (κ (L x)) (a (L x))}
  have hK : MeasurableSet K :=
    measurableSet_massCut_diagonal hC (measurable_embeddingReal Ω)
      (κ := fun x => κ (L x)) (fun E hE => (hκ E hE).comp hL) (ha.comp hL)
  refine ⟨K, hK, fun x hx => massCut_subset _ _ (κ (L x)) (a (L x)) hx, ?_⟩
  intro p hp
  letI : NoAtoms (κ p) := hatoms p hp
  rw [← measure_massCut hC (measurable_embeddingReal Ω)
    (measurableEmbedding_embeddingReal Ω).injective (κ p) (hle p hp)]
  apply measure_congr
  filter_upwards [hrecover p hp] with x hx
  change (x ∈ massCut C (embeddingReal Ω) (κ (L x)) (a (L x))) =
    (x ∈ massCut C (embeddingReal Ω) (κ p) (a p))
  rw [hx]

end Prognostics.Borel
