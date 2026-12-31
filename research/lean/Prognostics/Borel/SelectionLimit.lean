import Prognostics.Borel.SelectionNull
import Prognostics.Borel.MatchingSplit

/-!
# A limiting obstruction to comparisons

Suppose Aₙ compares below Bₙ for every n. It cannot happen, at any bias selected
by the null ideal, that almost every board eventually belongs to Aₙ and avoids Bₙ.
The idea is to compare the two cutoffs on independent halves. Ties have positive
probability because the rank is integer valued. Conglomerability, exchange of halves
and cancellation would force all ties to be null.

This uses only a representation of the null ideal, and does not assume that the
preorder is closed under limits of comparisons.
-/

open MeasureTheory Set Filter
noncomputable section

namespace Prognostics.Borel
namespace Cutoff

def tail (A B : ℕ → Event) (p : Bias) (n : ℕ) : Event :=
  frequencySet p ∩ ⋂ m : ℕ, ⋂ (_ : n ≤ m), A m \ B m

theorem measurable_tail {A B : ℕ → Event} (hA : ∀ n, MeasurableSet (A n))
    (hB : ∀ n, MeasurableSet (B n)) (p : Bias) (n : ℕ) :
    MeasurableSet (tail A B p n) :=
  (measurableSet_frequencySet p).inter (MeasurableSet.iInter fun m =>
    MeasurableSet.iInter fun _ => (hA m).diff (hB m))

theorem full_tail {A B : ℕ → Event} {p : Bias}
    (ha : ∀ᵐ x ∂bern p, ∀ᶠ n in atTop, x ∈ A n ∧ x ∉ B n) :
    bern p (⋃ n, tail A B p n) = 1 := by
  have h : ∀ᵐ x ∂bern p, x ∈ ⋃ n, tail A B p n := by
    filter_upwards [frequencySet_ae p, ha] with x hx h
    obtain ⟨n, hn⟩ := eventually_atTop.1 h
    exact mem_iUnion.mpr ⟨n, hx, mem_iInter.mpr fun m => mem_iInter.mpr (hn m)⟩
  exact (measure_congr (show (⋃ n, tail A B p n) =ᵐ[bern p] (univ : Event) from
    h.mono fun x hx => propext ⟨fun _ => mem_univ x, fun _ => hx⟩)).trans measure_univ

private theorem witness (C : ℕ → Event) (x : Board) :
    ∃ n, x ∈ C n ∨ x ∉ ⋃ i, C i := by
  by_cases hx : x ∈ ⋃ i, C i
  · obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact ⟨n, Or.inl hn⟩
  · exact ⟨0, Or.inr hx⟩

open Classical in
def rank (C : ℕ → Event) (x : Board) : ℕ := Nat.find (witness C x)

theorem rank_spec {C : ℕ → Event} {x : Board} (hx : x ∈ ⋃ i, C i) :
    x ∈ C (rank C x) := by
  classical
  exact (Nat.find_spec (witness C x)).resolve_right (not_not.mpr hx)

theorem measurable_rank {C : ℕ → Event} (hC : ∀ n, MeasurableSet (C n)) :
    Measurable (rank C) := by
  classical
  exact measurable_find (witness C) fun n => (hC n).union (MeasurableSet.iUnion hC).compl

/-- Both halves have cutoffs, and the even one is no later. -/
def earlier (C : ℕ → Event) : Event :=
  even ⁻¹' (⋃ n, C n) ∩ odd ⁻¹' (⋃ n, C n) ∩
    {x | rank C (even x) ≤ rank C (odd x)}

theorem measurable_earlier {C : ℕ → Event} (hC : ∀ n, MeasurableSet (C n)) :
    MeasurableSet (earlier C) :=
  ((measurable_even (MeasurableSet.iUnion hC)).inter
    (measurable_odd (MeasurableSet.iUnion hC))).inter
    (measurableSet_le ((measurable_rank hC).comp measurable_even)
      ((measurable_rank hC).comp measurable_odd))

theorem mem_earlier {C : ℕ → Event} {x : Board} :
    x ∈ earlier C ↔
      (even x ∈ ⋃ n, C n) ∧ (odd x ∈ ⋃ n, C n) ∧ rank C (even x) ≤ rank C (odd x) :=
  and_assoc

private theorem exchange_even (x : Board) : even (rho Matching.exchange x) = odd x := by
  funext n
  change x (Matching.flipIndex (2 * n)) = x (2 * n + 1)
  rw [Matching.flipIndex, if_pos (by omega)]

private theorem exchange_odd (x : Board) : odd (rho Matching.exchange x) = even x := by
  have h := exchange_even (rho Matching.exchange x)
  rw [Matching.exchange_twice] at h
  exact h.symm

theorem mem_later {C : ℕ → Event} {x : Board} :
    x ∈ Matching.turn (earlier C) ↔
      (odd x ∈ ⋃ n, C n) ∧ (even x ∈ ⋃ n, C n) ∧ rank C (odd x) ≤ rank C (even x) := by
  rw [Matching.turn, mem_preimage, mem_earlier, exchange_even, exchange_odd]

/-- The equal-rank diagonal has positive probability whenever the cutoff exists
almost surely. The two halves can both attain the same integer of positive mass. -/
theorem tie_nonzero {C : ℕ → Event} (hC : ∀ n, MeasurableSet (C n))
    (p : Bias) (hf : bern p (⋃ n, C n) = 1) :
    bern p (Matching.turn (earlier C) \ (Matching.turn (earlier C) \ earlier C)) ≠ 0 := by
  intro hz
  let K (n : ℕ) : Event := (⋃ i, C i) ∩ {x | rank C x = n}
  have hm (n : ℕ) : MeasurableSet (K n) :=
    (MeasurableSet.iUnion hC).inter (measurableSet_eq_fun (measurable_rank hC) measurable_const)
  have hzero (n : ℕ) : bern p (K n) = 0 := by
    have hs : even ⁻¹' K n ∩ odd ⁻¹' K n ⊆
        Matching.turn (earlier C) \ (Matching.turn (earlier C) \ earlier C) := by
      intro x hx
      have he : rank C (even x) = n := hx.1.2
      have ho : rank C (odd x) = n := hx.2.2
      exact ⟨mem_later.mpr ⟨hx.2.1, hx.1.1, (ho.trans he.symm).le⟩,
        fun h => h.2 (mem_earlier.mpr ⟨hx.1.1, hx.2.1, (he.trans ho.symm).le⟩)⟩
    have hu := measure_mono_null hs hz
    rw [bern_even_odd p (hm n) (hm n), mul_eq_zero] at hu
    exact hu.elim id id
  have hs : (⋃ i, C i) ⊆ ⋃ n, K n := fun x hx => mem_iUnion.mpr ⟨rank C x, hx, rfl⟩
  exact one_ne_zero (hf.symm.trans (measure_mono_null hs (measure_iUnion_null hzero)))

private theorem split_comparison {r : Ranking} (hr : SectionOrder r)
    {A B : ℕ → Event} (hA : ∀ n, MeasurableSet (A n)) (hB : ∀ n, MeasurableSet (B n))
    (hab : ∀ n, r (A n) (B n)) (p : Bias) :
    let C := tail A B p
    let G := ⋃ n, C n
    let D := earlier C
    r D ((Matching.turn D \ D) ∪ (even ⁻¹' Gᶜ ∩ odd ⁻¹' G)) := by
  intro C G D
  have hC : ∀ n, MeasurableSet (C n) := measurable_tail hA hB p
  have hG : MeasurableSet G := MeasurableSet.iUnion hC
  have hD : MeasurableSet D := measurable_earlier hC
  have hT := ((Matching.turn_meas hD).diff hD).union
    ((measurable_even hG.compl).inter (measurable_odd hG))
  apply hr.cong hD hT
  intro y
  have hleft := measurableSet_sect hD y
  have hright := measurableSet_sect hT y
  by_cases hy : y ∈ G
  · let n := rank C y
    have hcut {x : Board} (hx : x ∈ G) (hle : rank C x ≤ n) : x ∈ A n ∧ x ∉ B n :=
      mem_iInter.mp (mem_iInter.mp (rank_spec hx).2 n) hle
    have ht : r (sect D y) (A n) := by
      refine hr.mono hleft (hA n) ?_
      intro x hx
      have h := mem_earlier.mp (show interleave x y ∈ earlier C from hx)
      rw [even_interleave, odd_interleave] at h
      exact (hcut h.1 h.2.2).1
    refine hr.trans hleft (hA n) hright ht
      (hr.trans (hA n) (hB n) hright (hab n) (hr.mono (hB n) hright ?_))
    intro x hx
    change interleave x y ∈ (Matching.turn D \ D) ∪ (even ⁻¹' Gᶜ ∩ odd ⁻¹' G)
    by_cases hxG : x ∈ G
    · left
      have hgt : n < rank C x := lt_of_not_ge fun he => (hcut hxG he).2 hx
      refine ⟨mem_later.mpr ?_, fun he => ?_⟩
      · rw [even_interleave, odd_interleave]
        exact ⟨hy, hxG, hgt.le⟩
      · have hd := mem_earlier.mp (show interleave x y ∈ earlier C from he)
        rw [even_interleave, odd_interleave] at hd
        exact hgt.not_ge hd.2.2
    · right
      simpa only [mem_inter_iff, mem_preimage, even_interleave, odd_interleave] using
        (show x ∈ Gᶜ ∧ y ∈ G from ⟨hxG, hy⟩)
  · refine hr.trans hleft MeasurableSet.empty hright (hr.mono hleft MeasurableSet.empty ?_)
      (hr.pos hright)
    intro x hx
    have h := mem_earlier.mp (show interleave x y ∈ earlier C from hx)
    rw [odd_interleave] at h
    exact (hy h.2.1).elim

end Cutoff

open Cutoff in
/-- No sequence of comparisons can eventually have the left event occur and the right
event fail almost surely at a represented bias. -/
theorem NullProfile.no_eventual_reversal {r : Ranking} {P : Set Bias}
    (h : NullProfile r P) (hr : SectionOrder r) {A B : ℕ → Event}
    (hA : ∀ n, MeasurableSet (A n)) (hB : ∀ n, MeasurableSet (B n))
    (hab : ∀ n, r (A n) (B n)) {p : Bias} (hp : p ∈ P)
    (ha : ∀ᵐ x ∂bern p, ∀ᶠ n in atTop, x ∈ A n ∧ x ∉ B n) : False := by
  let C := tail A B p
  let G := ⋃ n, C n
  let D := earlier C
  let T := Matching.turn D
  let N := even ⁻¹' Gᶜ ∩ odd ⁻¹' G
  have hC : ∀ n, MeasurableSet (C n) := measurable_tail hA hB p
  have hG : MeasurableSet G := MeasurableSet.iUnion hC
  have hD : MeasurableSet D := measurable_earlier hC
  have hT : MeasurableSet T := Matching.turn_meas hD
  have hN : MeasurableSet N := (measurable_even hG.compl).inter (measurable_odd hG)
  have hf : bern p G = 1 := full_tail ha
  have hn : Null r N := by
    apply (h.null_iff hN).mpr
    intro q _
    rw [bern_even_odd q hG.compl hG]
    by_cases he : q = p
    · subst q
      rw [(prob_compl_eq_zero_iff hG).mpr hf, zero_mul]
    · have hs : G ⊆ frequencySet p := by
        intro x hx
        obtain ⟨n, hx⟩ := mem_iUnion.mp hx
        exact hx.1
      rw [measure_mono_null hs (bern_frequencySet_ne he), mul_zero]
  have htd := hT.diff hD
  have hle : r T (T \ D) :=
    hr.trans hT hD htd (hr.perm Matching.exchange hD).2
      (hr.trans hD (htd.union hN) htd (split_comparison hr hA hB hab p)
        (hr.null_absorb htd hN hn).1)
  have hz := hr.null_sdiff hT htd diff_subset hle
  exact tie_nonzero hC p hf ((h.null_iff (hT.diff htd)).mp hz p hp)

end Prognostics.Borel
