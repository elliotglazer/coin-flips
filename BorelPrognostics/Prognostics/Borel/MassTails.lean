import Prognostics.Borel.Basic
import Mathlib.MeasureTheory.Measure.Real

/-! # A countable-additivity test for sequences of orbit measures

If masses converge on each term of a disjoint union but fail to converge on
the union, some tail must carry positive mass at arbitrarily late stages
while each fixed finite part has at most half that mass. This is precisely
the counting inequality needed for a compression on finite orbits.
-/

open MeasureTheory Set Filter Function
open scoped Topology

namespace Prognostics.Borel

/-- A Borel set and an increasing Borel exhaustion. -/
structure MassExhaustion where
  carrier : Event
  part : ℕ → Event
  measurable : ∀ k, MeasurableSet (part k)
  mono : Monotone part
  cover : (⋃ k, part k) = carrier

namespace MassExhaustion

theorem measurable_carrier (t : MassExhaustion) : MeasurableSet t.carrier :=
  t.cover ▸ MeasurableSet.iUnion t.measurable

theorem subset (t : MassExhaustion) (k : ℕ) : t.part k ⊆ t.carrier :=
  t.cover ▸ subset_iUnion _ k

/-- At arbitrarily late levels, two copies of a fixed part fit inside
the carrier. -/
def escapes (t : MassExhaustion) (M : ℕ → Board → Measure Board) : Event :=
  {x | ∀ k N : ℕ, ∃ n ≥ N, 0 < (M n x).real t.carrier ∧
    2 * (M n x).real (t.part k) ≤ (M n x).real t.carrier}

theorem outside_escapes (t : MassExhaustion) {M : ℕ → Board → Measure Board}
    {x : Board} (hx : x ∉ t.escapes M) :
    ∃ k : ℕ, ∀ᶠ n in atTop, (M n x).real t.carrier ≤ 2 * (M n x).real (t.part k) := by
  unfold escapes at hx
  simp only [mem_setOf_eq] at hx
  push Not at hx
  obtain ⟨k, N, h⟩ := hx
  refine ⟨k, eventually_atTop.mpr ⟨N, fun n hn => ?_⟩⟩
  rcases le_or_gt ((M n x).real t.carrier) 0 with hzero | hpos
  · exact hzero.trans (mul_nonneg (by norm_num) measureReal_nonneg)
  · exact (h n hn hpos).le

/-- Each tail inherits an exhaustion by differences of the original sets. -/
def tail (t : MassExhaustion) (N : ℕ) : MassExhaustion where
  carrier := t.carrier \ t.part N
  part k := t.part (N + k) \ t.part N
  measurable k := (t.measurable _).diff (t.measurable _)
  mono _ _ h := diff_subset_diff_left (t.mono (Nat.add_le_add_left h N))
  cover := by
    refine Subset.antisymm (iUnion_subset fun _ => diff_subset_diff_left (t.subset _)) ?_
    rintro x ⟨hx, hN⟩
    rw [← t.cover] at hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨k, t.mono (Nat.le_add_left k N) hk, hN⟩

theorem tendsto_part (t : MassExhaustion) (μ : Measure Board) [IsFiniteMeasure μ] :
    Tendsto (fun k => μ.real (t.part k)) atTop (𝓝 (μ.real t.carrier)) := by
  have h := tendsto_measure_iUnion_atTop (μ := μ) t.mono
  rw [t.cover] at h
  exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp h

/-- If the masses converge on the approximants, either they converge on
the union or one of the tails permits finite doubling. -/
theorem tendsto_carrier (t : MassExhaustion) {M : ℕ → Board → Measure Board}
    [∀ n x, IsProbabilityMeasure (M n x)] {x : Board} {μ : Measure Board}
    [IsProbabilityMeasure μ] {L : Filter ℕ} (hL : L ≤ atTop)
    (hp : ∀ k, Tendsto (fun n => (M n x).real (t.part k)) L (𝓝 (μ.real (t.part k))))
    (hx : ∀ N, x ∉ (t.tail N).escapes M) :
    Tendsto (fun n => (M n x).real t.carrier) L (𝓝 (μ.real t.carrier)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨N, hN⟩ := ((t.tendsto_part μ).eventually (lt_mem_nhds ha)).exists
    filter_upwards [(hp N).eventually (lt_mem_nhds hN)] with n hn
    exact lt_of_lt_of_le hn (measureReal_mono (t.subset N))
  · intro b hb
    have hl : 2 * μ.real t.carrier - b < μ.real t.carrier := by linarith
    obtain ⟨N, hN⟩ := ((t.tendsto_part μ).eventually (lt_mem_nhds hl)).exists
    obtain ⟨k, hk⟩ := (t.tail N).outside_escapes (hx N)
    have hup : 2 * μ.real (t.part (N + k)) - μ.real (t.part N) < b := by
      have hsub := measureReal_mono (μ := μ) (t.subset (N + k))
      change 2 * μ.real t.carrier - b < μ.real (t.part N) at hN
      linarith
    have ht := ((hp (N + k)).const_mul 2).sub (hp N)
    filter_upwards [hk.filter_mono hL, ht.eventually (gt_mem_nhds hup)] with n hn hn'
    change (M n x).real (t.carrier \ t.part N) ≤
      2 * (M n x).real (t.part (N + k) \ t.part N) at hn
    rw [measureReal_diff (t.subset N) (t.measurable N),
      measureReal_diff (t.mono (Nat.le_add_right N k)) (t.measurable N)] at hn
    change 2 * (M n x).real (t.part (N + k)) - (M n x).real (t.part N) < b at hn'
    change (M n x).real t.carrier < b
    linarith

/-- The usual finite partial unions, packaged as a Borel exhaustion. -/
def partialUnions (E : ℕ → Event) (hE : ∀ i, MeasurableSet (E i)) : MassExhaustion where
  carrier := ⋃ i, E i
  part k := ⋃ i ∈ Finset.range k, E i
  measurable _ := MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hE i
  mono := by
    intro k m h x hx
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le h), hx⟩
  cover := by
    ext x
    simp only [mem_iUnion, Finset.mem_range, exists_prop]
    exact ⟨fun ⟨_, i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i+1, i, Nat.lt_succ_self _, h⟩⟩

theorem tendsto_partialUnions {E : ℕ → Event} (hE : ∀ i, MeasurableSet (E i))
    (hd : Pairwise (Disjoint on E)) {ν : ℕ → Measure Board}
    [∀ n, IsProbabilityMeasure (ν n)] {μ : Measure Board} [IsProbabilityMeasure μ]
    {L : Filter ℕ}
    (hp : ∀ i, Tendsto (fun n => (ν n).real (E i)) L (𝓝 (μ.real (E i)))) (k : ℕ) :
    Tendsto (fun n => (ν n).real ((partialUnions E hE).part k)) L
      (𝓝 (μ.real ((partialUnions E hE).part k))) := by
  have hsum (ρ : Measure Board) [IsProbabilityMeasure ρ] :
      ρ.real ((partialUnions E hE).part k) = ∑ i ∈ Finset.range k, ρ.real (E i) :=
    measureReal_biUnion_finset (hd.set_pairwise _) (fun i _ => hE i)
  simp only [hsum]
  exact tendsto_finsetSum _ fun i _ => hp i

end MassExhaustion
end Prognostics.Borel
