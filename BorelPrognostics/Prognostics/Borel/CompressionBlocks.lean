import Prognostics.Borel.CompressionRanks
import Prognostics.Borel.CalcTracks

/-! ## Three disjoint blocks of tracks suffice

For four distinct labels i,j,k,l, the two pieces Rᵢ \ Rⱼ and Rᵢ ∩ Rⱼ
can be moved to Rⱼ \ Rᵢ and Rₖ ∩ Rₗ. Both images lie in G \ Rᵢ, and
they are disjoint, since no three labels can be exceptional. Cancellation
then makes the event avoiding i,j,k null. Every board in G avoids one
of the three blocks in its entirety.
-/
open MeasureTheory Set Function
noncomputable section
namespace Prognostics.Borel.Compression

variable {r : Ranking} {C : Event} {d : Board → ℕ}

def avoid (C : Event) (d : Board → ℕ) (i j k : Index) : Event :=
  ((good C \ rare C d i) \ rare C d j) \ rare C d k

theorem measurable_avoid (hC : MeasurableSet C) (hd : Measurable d) (i j k : Index) :
    MeasurableSet (avoid C d i j k) :=
  (((measurable_good hC).diff (measurable_rare hC hd i)).diff
    (measurable_rare hC hd j)).diff (measurable_rare hC hd k)

theorem avoid_null (hr : SectionOrder r) (hC : MeasurableSet C) (hd : Measurable d)
    {i j k l : Index} (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hi : r (good C \ rare C d i) (rare C d i)) :
    Null r (avoid C d i j k) := by
  let R := rare C d
  have hm : ∀ a, MeasurableSet (R a) := measurable_rare hC hd
  have hL := (measurable_good hC).diff (hm i)
  have hdif : r (R i \ R j) (R j \ R i) := by
    have h := (hr.perm (permTracks (Equiv.swap i j)) ((hm i).diff (hm j))).1
    simpa only [R, preimage_diff, perm_rare, Equiv.swap_apply_left,
      Equiv.swap_apply_right] using h
  have hint : r (R i ∩ R j) (R k ∩ R l) := by
    let π := (Equiv.swap i k).trans (Equiv.swap j l)
    have hei : π i = k := by
      simp only [π, Equiv.trans_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hjk) hkl]
    have hej : π j = l := by
      simp only [π, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm hij) hjk,
        Equiv.swap_apply_left]
    have h := (hr.perm (permTracks π) ((hm i).inter (hm j))).1
    simpa only [R, preimage_inter, perm_rare, hei, hej] using h
  have ds : Disjoint (R i \ R j) (R i ∩ R j) :=
    disjoint_left.mpr fun _ ha hb => ha.2 hb.2
  have dt : Disjoint (R j \ R i) (R k ∩ R l) :=
    disjoint_left.mpr fun _ ha hb => no_three hjk hjl hkl ha.1 hb.1 hb.2
  have hcmp := hr.union_le_union ((hm i).diff (hm j)) ((hm j).diff (hm i))
    ((hm i).inter (hm j)) ((hm k).inter (hm l)) ds dt hdif hint
  have hdecomp : (R i \ R j) ∪ (R i ∩ R j) = R i := by
    ext x
    simp only [mem_union, mem_diff, mem_inter_iff]
    grind
  rw [hdecomp] at hcmp
  have hB := ((hm j).diff (hm i)).union ((hm k).inter (hm l))
  have hsub : (R j \ R i) ∪ (R k ∩ R l) ⊆ good C \ R i := by
    rintro x (h | h)
    · exact ⟨h.1.1, h.2⟩
    · exact ⟨h.1.1, fun a => no_three hik hil hkl a h.1 h.2⟩
  have hn := hr.null_sdiff hL hB hsub (hr.trans hL (hm i) hB hi hcmp)
  refine hr.null_mono (measurable_avoid hC hd i j k) (hL.diff hB) ?_ hn
  intro x hx
  exact ⟨hx.1.1, fun h => h.elim (fun a => hx.1.2 a.1) (fun b => hx.2 b.1)⟩

theorem good_null (hr : SectionOrder r) (hC : MeasurableSet C) (hd : Measurable d)
    (hcmp : ∀ i, r (good C \ rare C d i) (rare C d i)) : Null r (good C) := by
  let U (i : Fin 3) := avoid C d (i,0) (i,1) (i,2)
  have hm : ∀ i, MeasurableSet (U i) := fun i => measurable_avoid hC hd _ _ _
  have hn : ∀ i, Null r (U i) := by
    intro i
    obtain ⟨j, hj⟩ := exists_ne i
    exact avoid_null hr hC hd (l := (j,0)) (by simp) (by simp) (by simp [Ne.symm hj])
      (by simp) (by simp) (by simp) (hcmp (i,0))
  refine hr.null_mono (measurable_good hC) (MeasurableSet.iUnion hm) ?_
    (hr.null_iUnion_finite U hm hn)
  intro x hx
  by_contra h
  have hh : ∀ i : Fin 3, ∃ j : Fin 3, x ∈ rare C d (i,j) := by
    intro i
    by_contra he
    exact h (mem_iUnion.mpr ⟨i, ⟨⟨hx, fun a => he ⟨0,a⟩⟩,
      fun b => he ⟨1,b⟩⟩, fun c => he ⟨2,c⟩⟩)
  obtain ⟨a, ha⟩ := hh 0
  obtain ⟨b, hb⟩ := hh 1
  obtain ⟨c, hc⟩ := hh 2
  exact no_three (by simp) (by simp) (by simp) ha hb hc

end Prognostics.Borel.Compression
