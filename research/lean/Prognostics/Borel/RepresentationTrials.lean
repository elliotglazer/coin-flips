import Prognostics.Borel.Calculus
import Prognostics.Borel.LawProduct
import Prognostics.Borel.MatchingSplit

/-!
# Two independent searches through a countable family

If every member of a sequence is null in the ranking, the event that
*both* halves hit its union is null. Compare the two first-hit indices and
use conglomerability on the earlier side. This does not require either
countable closure or selection invariance. A system of disjoint rows then
turns a positive-probability event into a probability-one event.

The only permutation used here is the even/odd exchange defined in
`MatchingSplit`. No matching or expansion assumption is involved.
-/

open Set MeasureTheory
open scoped ENNReal
namespace Prognostics.Borel
namespace SectionOrder

variable {r : Ranking}

private theorem even_exchange (x : Board) : even (rho Matching.exchange x) = odd x := by
  funext n
  change x (Matching.flipIndex (2*n)) = x (2*n+1)
  rw [Matching.flipIndex, if_pos (by omega)]

private theorem odd_exchange (x : Board) : odd (rho Matching.exchange x) = even x := by
  have h := even_exchange (rho Matching.exchange x)
  rw [Matching.exchange_twice] at h
  exact h.symm

private theorem null_exchange (hr : SectionOrder r) {E : Event}
    (hE : MeasurableSet E) (h : Null r E) : Null r (Matching.turn E) :=
  hr.trans (Matching.turn_meas hE) hE MeasurableSet.empty
    (hr.perm Matching.exchange hE).2 h

/-- The even half hits some test no later than the first odd hit.
Both halves must hit. -/
private def earlier (A : ℕ → Event) : Event :=
  ⋃ n : ℕ, even ⁻¹' A n ∩ odd ⁻¹' ((⋃ j, A j) \ ⋃ i ∈ Finset.range n, A i)

private theorem measurable_earlier {A : ℕ → Event} (hA : ∀ i, MeasurableSet (A i)) :
    MeasurableSet (earlier A) :=
  MeasurableSet.iUnion fun n => (measurable_even (hA n)).inter
    (measurable_odd ((MeasurableSet.iUnion hA).diff
      ((Finset.range n).measurableSet_biUnion fun i _ => hA i)))

private theorem null_earlier (hr : SectionOrder r) {A : ℕ → Event}
    (hA : ∀ i, MeasurableSet (A i)) (hn : ∀ i, Null r (A i)) : Null r (earlier A) := by
  apply hr.cong (measurable_earlier hA) MeasurableSet.empty
  intro y
  change r (sect (earlier A) y) ∅
  have hsect := measurableSet_sect (measurable_earlier hA) y
  by_cases hy : y ∈ ⋃ i, A i
  · obtain ⟨m, hm⟩ := mem_iUnion.mp hy
    let s := Finset.range (m+1)
    refine hr.null_mono hsect (s.measurableSet_biUnion fun i _ => hA i) ?_
      (hr.null_biUnion s A (fun i _ => hA i) (fun i _ => hn i))
    intro x hx
    obtain ⟨n, hn'⟩ := mem_iUnion.mp (show interleave x y ∈ earlier A from hx)
    simp only [mem_inter_iff, mem_preimage, even_interleave, odd_interleave, mem_diff] at hn'
    have hnm : n ≤ m := le_of_not_gt fun h =>
      hn'.2.2 (mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr h, hm⟩)
    exact mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hnm), hn'.1⟩
  · apply hr.mono hsect MeasurableSet.empty
    intro x hx
    obtain ⟨n, hn'⟩ := mem_iUnion.mp (show interleave x y ∈ earlier A from hx)
    have hy' := hn'.2.1
    rw [odd_interleave] at hy'
    exact (hy hy').elim

private theorem earlier_of_le {A : ℕ → Event} {x : Board} {n m : ℕ}
    (he : even x ∈ A n) (ho : odd x ∈ A m) (hle : n ≤ m)
    (hfirst : ∀ i < m, odd x ∉ A i) : x ∈ earlier A := by
  refine mem_iUnion.mpr ⟨n, he, mem_iUnion.mpr ⟨m, ho⟩, ?_⟩
  intro h
  obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.mp h
  exact hfirst i (lt_of_lt_of_le (Finset.mem_range.mp hi) hle) hi'

/-- A doubly witnessed countable union of null events is null in every
section preorder. No closure under countable unions is assumed. -/
theorem null_double_union (hr : SectionOrder r) {A : ℕ → Event}
    (hA : ∀ i, MeasurableSet (A i)) (hn : ∀ i, Null r (A i)) :
    Null r (even ⁻¹' (⋃ i, A i) ∩ odd ⁻¹' (⋃ i, A i)) := by
  classical
  have he := measurable_earlier hA
  have hu := MeasurableSet.iUnion hA
  have h := hr.null_earlier hA hn
  refine hr.null_mono ((measurable_even hu).inter (measurable_odd hu))
    (he.union (Matching.turn_meas he)) ?_
    (hr.null_union he (Matching.turn_meas he) h (hr.null_exchange he h))
  intro x hx
  have ha : ∃ i, even x ∈ A i := mem_iUnion.mp hx.1
  have hb : ∃ i, odd x ∈ A i := mem_iUnion.mp hx.2
  rcases le_total (Nat.find ha) (Nat.find hb) with hl | hl
  · exact Or.inl (earlier_of_le (Nat.find_spec ha) (Nat.find_spec hb) hl
      (fun _ hi => Nat.find_min hb hi))
  · right
    change rho Matching.exchange x ∈ earlier A
    apply earlier_of_le (n := Nat.find hb) (m := Nat.find ha)
    · rw [even_exchange]
      exact Nat.find_spec hb
    · rw [odd_exchange]
      exact Nat.find_spec ha
    · exact hl
    · rw [odd_exchange]
      exact fun _ hi => Nat.find_min ha hi

/-- Successive trials use the even coordinates of the current board and
pass the odd coordinates to the next trial. -/
private def trial (E : Event) : ℕ → Event
  | 0 => even ⁻¹' E
  | n + 1 => odd ⁻¹' trial E n

private theorem measurable_trial {E : Event} (hE : MeasurableSet E) (n : ℕ) :
    MeasurableSet (trial E n) := by
  induction n with
  | zero => exact measurable_even hE
  | succ n ih => exact measurable_odd ih

private theorem null_even_copy (hr : SectionOrder r) {E : Event} (hE : MeasurableSet E)
    (h : Null r E) : Null r (even ⁻¹' E) := by
  apply hr.cong (measurable_even hE) MeasurableSet.empty
  intro y
  have hsect : sect (even ⁻¹' E) y = E := by ext x; simp [sect]
  rw [hsect]
  exact h

private theorem null_trial (hr : SectionOrder r) {E : Event} (hE : MeasurableSet E)
    (h : Null r E) (n : ℕ) : Null r (trial E n) := by
  induction n with
  | zero => exact hr.null_even_copy hE h
  | succ n ih =>
    have ht := hr.null_exchange (measurable_even (measurable_trial hE n))
      (hr.null_even_copy (measurable_trial hE n) ih)
    have hturn : Matching.turn (even ⁻¹' trial E n) = odd ⁻¹' trial E n := by
      ext x
      simp only [Matching.turn, mem_preimage, even_exchange]
    rw [hturn] at ht
    exact ht

private theorem trial_union_full (p : Bias) {E : Event} (hE : MeasurableSet E)
    (hp : 0 < bern p E) : bern p (⋃ n, trial E n) = 1 := by
  let T := ⋃ n, trial E n
  have hT : MeasurableSet T := MeasurableSet.iUnion (measurable_trial hE)
  have heq : T = even ⁻¹' E ∪ odd ⁻¹' T := by
    calc
      T = trial E 0 ∪ ⋃ n, trial E (n+1) := (union_iUnion_nat_succ (trial E)).symm
      _ = even ⁻¹' E ∪ odd ⁻¹' T := by
        dsimp only [T]
        rw [preimage_iUnion]
        rfl
  have hc : Tᶜ = even ⁻¹' Eᶜ ∩ odd ⁻¹' Tᶜ := by
    calc
      Tᶜ = (even ⁻¹' E ∪ odd ⁻¹' T)ᶜ := congrArg (·ᶜ) heq
      _ = _ := by rw [compl_union]; rfl
  have hid : bern p Tᶜ = bern p Eᶜ * bern p Tᶜ :=
    (congrArg (bern p) hc).trans (bern_even_odd p hE.compl hT.compl)
  apply (prob_compl_eq_zero_iff hT).mp
  by_contra hn
  have hlt : bern p Eᶜ < 1 := by
    rw [prob_compl_eq_one_sub hE]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hp.ne'
  have h := ENNReal.mul_lt_mul_left hn (measure_ne_top (bern p) Tᶜ) hlt
  rw [one_mul, ← hid] at h
  exact lt_irrefl _ h

/-- A single null event whose Bernoulli probability is one exactly at the
biases giving the original null event positive mass, and zero elsewhere.
In particular this amplification uses the six basic order rules, with
no universal comparison or universal nullity hypothesis. -/
theorem null_amplification (hr : SectionOrder r) {E : Event} (hE : MeasurableSet E)
    (hn : Null r E) : ∃ U : Event, MeasurableSet U ∧ Null r U ∧
      (∀ p : Bias, 0 < bern p E → bern p U = 1) ∧
      (∀ p : Bias, bern p E = 0 → bern p U = 0) := by
  let T := ⋃ n, trial E n
  have hT : MeasurableSet T := MeasurableSet.iUnion (measurable_trial hE)
  refine ⟨even ⁻¹' T ∩ odd ⁻¹' T, (measurable_even hT).inter (measurable_odd hT),
    hr.null_double_union (measurable_trial hE) (hr.null_trial hE hn), ?_, ?_⟩
  · intro p hp
    have ht : bern p T = 1 := trial_union_full p hE hp
    rw [bern_even_odd p hT hT, ht, one_mul]
  · intro p hp
    have ht : bern p T = 0 := by
      apply measure_iUnion_null
      intro n
      induction n with
      | zero => exact (bern_even p hE).trans hp
      | succ n ih => exact (bern_odd p (measurable_trial hE n)).trans ih
    rw [bern_even_odd p hT hT, ht, zero_mul]

end SectionOrder
end Prognostics.Borel
