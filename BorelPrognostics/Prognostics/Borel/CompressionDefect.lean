import Prognostics.Borel.CompressionFinite
import Prognostics.Borel.CompressionBlocks

/-! ## The compression defect is null

We take a section along a chosen track. If it is nonempty, a single
point in that section determines both finite bounds needed for every
other point. The branchwise map then sends the section into the event
that its first hit is uniquely latest, allowing a null set of misses.
-/
open MeasureTheory Set Function
noncomputable section
namespace Prognostics.Borel
namespace Compression

variable {r : Ranking} {C : Event} {d : Board → ℕ} {i : Index}

theorem trackHit_iff {x : Board} :
    x ∈ trackHit enc.toEmbedding i C ↔ readTrack i x ∈ hit C := by
  rw [mem_hit]
  simp only [trackHit, mem_iUnion, mem_preimage, row_track, Equiv.toEmbedding_apply]

theorem read_self (y x : Board) (i : Index) :
    readTrack i (splice (slot i) y x) = x := by
  funext n
  exact splice_apply (injective_slot i) y x n

theorem read_other {j : Index} (hj : j ≠ i) (y x : Board) :
    readTrack j (splice (slot i) y x) = readTrack j y := by
  funext n
  exact splice_out (slot i) y x (slots_distinct (Ne.symm hj) n)

theorem common_bound {x y : Board} (hx : x ∈ good C \ rare C d i)
    (hy : y ∈ good C \ rare C d i)
    (he : ∀ j, j ≠ i → readTrack j x = readTrack j y) :
    bound d (top (ranks C y)) (readTrack i x) ≤ top (branches C d y) := by
  have hxr : ¬high (ranks C x) i := fun h => hx.2 ⟨hx.1, Or.inl h⟩
  have hyr : ¬high (ranks C y) i := fun h => hy.2 ⟨hy.1, Or.inl h⟩
  have hxb : ¬high (branches C d x) i := fun h => hx.2 ⟨hx.1, Or.inr h⟩
  have hxy : ∀ j, j ≠ i → ranks C x j = ranks C y j :=
    fun j hj => congrArg (first C) (he j hj)
  have heq : top (ranks C x) = top (ranks C y) :=
    le_antisymm (top_le_of_not_high hxr hxy)
      (top_le_of_not_high hyr (fun j hj => (hxy j hj).symm))
  have hbd : ∀ j, j ≠ i → branches C d x j = branches C d y j := by
    intro j hj
    simp only [branches, heq, he j hj]
  rw [← heq]
  exact (le_top (branches C d x) i).trans (top_le_of_not_high hxb hbd)

def misses (C : Event) (i : Index) : Event :=
  (⋃ j, trackHit enc.toEmbedding j C) \ trackHit enc.toEmbedding i C

theorem measurable_misses (hC : MeasurableSet C) (i : Index) : MeasurableSet (misses C i) :=
  (MeasurableSet.iUnion fun j => measurableSet_trackHit enc.toEmbedding j hC).diff
    (measurableSet_trackHit enc.toEmbedding i hC)

theorem lands {z y : Board} (hy : y ∈ good C)
    (he : ∀ j, j ≠ i → readTrack j z = readTrack j y)
    (hlate : ∀ m, m ≤ top (ranks C y) → row m (readTrack i z) ∉ C) :
    z ∈ rare C d i ∪ misses C i := by
  have hh : ∀ j, j ≠ i → readTrack j z ∈ hit C := by
    intro j hj
    rw [he j hj]
    exact mem_good.mp hy j
  by_cases hz : readTrack i z ∈ hit C
  · left
    have hG : z ∈ good C := by
      apply mem_good.mpr
      intro j
      by_cases hj : j = i
      · rwa [hj]
      · exact hh j hj
    refine ⟨hG, Or.inl ?_⟩
    intro j hj
    have hgt : top (ranks C y) < ranks C z i :=
      lt_of_not_ge fun h => hlate _ h (first_mem hz)
    exact lt_of_le_of_lt (by
      rw [show ranks C z j = ranks C y j from congrArg (first C) (he j hj)]
      exact le_top _ _) hgt
  · right
    obtain ⟨j,hj⟩ := exists_ne i
    exact ⟨mem_iUnion.mpr ⟨j, trackHit_iff.mpr (hh j hj)⟩,
      fun h => hz (trackHit_iff.mp h)⟩

theorem section_comparison (hr : SectionOrder r) (f : OrbitInjection)
    (hd : Measurable d) (γ : ℕ → Equiv.Perm ℕ) (hf : ∀ x, f.toFun x = rho (γ (d x)) x)
    (i : Index) (y : Board) :
    r (splice (slot i) y ⁻¹' (good f.defect \ rare f.defect d i))
      (splice (slot i) y ⁻¹' (rare f.defect d i ∪ misses f.defect i)) := by
  let u := splice (slot i) y
  let C := f.defect
  have hC : MeasurableSet C := f.measurableSet_defect
  have hR := measurable_rare hC hd i
  have hS := ((measurable_good hC).diff hR).preimage (measurable_splice (slot i) y)
  have hT := (hR.union (measurable_misses hC i)).preimage (measurable_splice (slot i) y)
  by_cases h : (u ⁻¹' (good C \ rare C d i)).Nonempty
  · obtain ⟨w, hw⟩ := h
    change u w ∈ good C \ rare C d i at hw
    have he : ∀ x j, j ≠ i → readTrack j (u x) = readTrack j (u w) := by
      intro x j hj
      exact (read_other hj y x).trans (read_other hj y w).symm
    apply compare_push hr hS hT f (top (ranks C (u w))) (top (branches C d (u w))) hd γ hf
    · intro x hx
      have hbd := common_bound (x := u x) hx hw (he x)
      rw [show readTrack i (u x) = x from read_self y x i] at hbd
      exact hbd
    · intro x _
      apply lands hw.1 (he _)
      intro m hm
      unfold u
      rw [read_self]
      exact late_push hm
  · have he : u ⁻¹' (good C \ rare C d i) = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    change r (u ⁻¹' (good C \ rare C d i)) _
    rw [he]
    exact hr.pos hT

theorem compression_comparison (hr : SectionOrder r) (hs : Selection r) (f : OrbitInjection)
    (hd : Measurable d) (γ : ℕ → Equiv.Perm ℕ) (hf : ∀ x, f.toFun x = rho (γ (d x)) x)
    (i : Index) : r (good f.defect \ rare f.defect d i) (rare f.defect d i) := by
  have hC := f.measurableSet_defect
  have hR := measurable_rare hC hd i
  have hL := (measurable_good hC).diff hR
  have hM := measurable_misses hC i
  have nM : Null r (misses f.defect i) := hr.trackHit_miss hs enc.toEmbedding hC i
  exact hr.trans hL (hR.union hM) hR
    (hr.sections hs (injective_slot i) hL (hR.union hM)
      (section_comparison hr f hd γ hf i)) (hr.null_absorb hR hM nM).1

end Compression

open Compression in
/-- The defect of every Borel injection along finite coordinate orbits is null. -/
theorem SectionOrder.compression_defect {r : Ranking} (hr : SectionOrder r)
    (hs : Selection r) (f : OrbitInjection) : Null r f.defect := by
  obtain ⟨γ,d,hd,hf⟩ := f.branches
  apply hr.trackHit_transfer hs enc.toEmbedding f.measurableSet_defect
  have he : (⋂ i, trackHit enc.toEmbedding i f.defect) = good f.defect := by
    ext x
    rw [mem_iInter, mem_good]
    exact forall_congr' fun _ => trackHit_iff
  rw [he]
  exact good_null hr f.measurableSet_defect hd (compression_comparison hr hs f hd γ hf)

end Prognostics.Borel
