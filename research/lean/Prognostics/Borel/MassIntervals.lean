import Prognostics.Borel.MassCut

/-! # Open cuts for nonatomic measures with a real-valued coordinate

A rational lower cut can be made open at the cost of at most one point.
The opposite open tail leaves at most one further point uncovered. Thus the
intersection of these two open sets realizes the difference of their
thresholds. The description by rational witnesses is jointly measurable.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Prognostics.Borel.RationalMass

variable {Ω : Type*} [MeasurableSpace Ω] {z : Ω → ℝ} {μ : Measure Ω} {a b : ℝ≥0∞}

/-- Union of the open lower rays whose closed versions fit the threshold. -/
def lower (z : Ω → ℝ) (μ : Measure Ω) (b : ℝ≥0∞) : Set Ω :=
  {x | ∃ q : ℚ, μ (massPrefix univ z q) ≤ b ∧ z x < q}

/-- Open tail associated to a threshold. -/
def upper (z : Ω → ℝ) (μ : Measure Ω) (a : ℝ≥0∞) : Set Ω :=
  {x | ∃ q : ℚ, a < μ (massPrefix univ z q) ∧ (q : ℝ) < z x}

def band (z : Ω → ℝ) (μ : Measure Ω) (a b : ℝ≥0∞) : Set Ω :=
  lower z μ b ∩ upper z μ a

theorem isOpen_band [TopologicalSpace Ω] (hz : Continuous z) (μ : Measure Ω) (a b : ℝ≥0∞) :
    IsOpen (band z μ a b) := by
  unfold band lower upper
  simp only [setOf_exists, setOf_and]
  exact (isOpen_iUnion fun _ => isOpen_const.inter (isOpen_lt hz continuous_const)).inter
    (isOpen_iUnion fun _ => isOpen_const.inter (isOpen_lt continuous_const hz))

/-- Joint measurability for a measurable family of laws and varying endpoints. -/
theorem measurableSet_band {T : Type*} [MeasurableSpace T] (hz : Measurable z)
    {κ : T → Measure Ω} (hκ : ∀ E, MeasurableSet E → Measurable fun p => κ p E)
    {a b : T → ℝ≥0∞} (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {u : T × Ω | u.2 ∈ band z (κ u.1) (a u.1) (b u.1)} := by
  have hq (q : ℚ) : Measurable (fun u : T × Ω => κ u.1 (massPrefix univ z q)) :=
    (hκ _ (measurableSet_massPrefix MeasurableSet.univ hz q)).comp measurable_fst
  have hz' : Measurable (fun u : T × Ω => z u.2) := hz.comp measurable_snd
  simp only [band, lower, upper, mem_inter_iff, mem_setOf_eq]
  simp only [setOf_and, setOf_exists]
  exact (MeasurableSet.iUnion fun q =>
    (measurableSet_le (hq q) (hb.comp measurable_fst)).inter
      (measurableSet_lt hz' measurable_const)).inter
    (MeasurableSet.iUnion fun q =>
    (measurableSet_lt (ha.comp measurable_fst) (hq q)).inter
      (measurableSet_lt measurable_const hz'))

theorem lower_subset : lower z μ b ⊆ massCut univ z μ b := by
  rintro x ⟨q, hq, hx⟩
  exact mem_massCut.mpr ⟨q, hq, mem_univ _, hx.le⟩

theorem cut_subset_compl_upper : massCut univ z μ a ⊆ (upper z μ a)ᶜ := by
  intro x hx
  obtain ⟨q, hq, hq'⟩ := mem_massCut.mp hx
  rintro ⟨r, hr, hr'⟩
  have h : r ≤ q := Rat.cast_le.mp
    (hr'.le.trans (show z x ≤ (q : ℝ) from hq'.2))
  exact hr.not_ge ((measure_mono (massPrefix_mono univ z h)).trans hq)

theorem band_disjoint {c d : ℝ≥0∞} (h : b ≤ c) :
    Disjoint (band z μ a b) (band z μ c d) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨q, hq, hq'⟩ := mem_massCut.mp (lower_subset hx.1)
  exact cut_subset_compl_upper (mem_massCut.mpr ⟨q, hq.trans h, hq'⟩) hy.2

private theorem remove_boundary [NoAtoms μ] {E F : Set Ω}
    (h : E ⊆ F) (hs : (F \ E).Subsingleton) : μ E = μ F := by
  refine le_antisymm (measure_mono h) ?_
  calc
    μ F = μ (E ∪ (F \ E)) := by rw [union_diff_cancel h]
    _ ≤ μ E + μ (F \ E) := measure_union_le _ _
    _ = μ E := by rw [hs.measure_zero μ, add_zero]

variable [IsFiniteMeasure μ] [NoAtoms μ]

theorem measure_lower (hz : Measurable z) (hi : Function.Injective z) (hb : b ≤ μ univ) :
    μ (lower z μ b) = b := by
  refine (remove_boundary lower_subset ?_).trans (measure_massCut MeasurableSet.univ hz hi μ hb)
  let G := massCut univ z μ b \ lower z μ b
  have hle (x : Ω) (hx : x ∈ G) (y : Ω) (hy : y ∈ G) : z x ≤ z y := by
    obtain ⟨q, hq, hxq⟩ := mem_massCut.mp hx.1
    have hl : (q : ℝ) ≤ z y := le_of_not_gt fun h => hy.2 ⟨q, hq, h⟩
    exact le_trans hxq.2 hl
  exact fun x hx y hy => hi (le_antisymm (hle x hx y hy) (hle y hy x hx))

theorem measure_compl_upper (hz : Measurable z) (hi : Function.Injective z) (ha : a ≤ μ univ) :
    μ (upper z μ a)ᶜ = a := by
  refine (remove_boundary cut_subset_compl_upper ?_).symm.trans
    (measure_massCut MeasurableSet.univ hz hi μ ha)
  let G := (upper z μ a)ᶜ \ massCut univ z μ a
  have hle (x : Ω) (hx : x ∈ G) (y : Ω) (hy : y ∈ G) : z x ≤ z y := by
    by_contra! h
    obtain ⟨r, hyr, hrx⟩ := exists_rat_btwn h
    rcases le_or_gt (μ (massPrefix univ z r)) a with hr | hr
    · exact hy.2 (mem_massCut.mpr ⟨r, hr, mem_univ _, hyr.le⟩)
    · exact hx.1 ⟨r, hr, hrx⟩
  exact fun x hx y hy => hi (le_antisymm (hle x hx y hy) (hle y hy x hx))

/-- The open band has exactly the requested mass. -/
theorem measure_band (hz : Measurable z) (hi : Function.Injective z)
    (hab : a ≤ b) (hb : b ≤ μ univ) : μ (band z μ a b) = b - a := by
  have ha := hab.trans hb
  refine le_antisymm ?_ ?_
  · have hmono : massCut univ z μ a ⊆ massCut univ z μ b := by
      intro x hx
      obtain ⟨q, hq, hq'⟩ := mem_massCut.mp hx
      exact mem_massCut.mpr ⟨q, hq.trans hab, hq'⟩
    have hs : band z μ a b ⊆ massCut univ z μ b \ massCut univ z μ a :=
      fun _ hx => ⟨lower_subset hx.1, fun h => cut_subset_compl_upper h hx.2⟩
    have hm : MeasurableSet (massCut univ z μ a) :=
      MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
        measurableSet_massPrefix MeasurableSet.univ hz q
    refine (measure_mono hs).trans_eq ?_
    rw [measure_diff hmono hm.nullMeasurableSet (measure_ne_top _ _),
      measure_massCut MeasurableSet.univ hz hi μ hb, measure_massCut MeasurableSet.univ hz hi μ ha]
  · have hcover : lower z μ b ⊆ band z μ a b ∪ (upper z μ a)ᶜ := by
      intro x hx
      by_cases h : x ∈ upper z μ a
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h
    apply tsub_le_iff_right.mpr
    calc
      b = μ (lower z μ b) := (measure_lower hz hi hb).symm
      _ ≤ μ (band z μ a b ∪ (upper z μ a)ᶜ) := measure_mono hcover
      _ ≤ μ (band z μ a b) + μ (upper z μ a)ᶜ := measure_union_le _ _
      _ = μ (band z μ a b) + a := by rw [measure_compl_upper hz hi ha]

end Prognostics.Borel.RationalMass
