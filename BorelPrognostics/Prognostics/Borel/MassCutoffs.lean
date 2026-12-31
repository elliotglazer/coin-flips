import Prognostics.Borel.MassTails

/-! # Borel cutoffs for simultaneous orbit quotas

An exhaustion with escaping mass can be regrouped into countably many
classes whose demands satisfy geometric bounds. Each cutoff is the first
integer passing countably many tests. To prove existence, suppose each
candidate fails. A finite chain of failures then gives disjoint increments
whose combined mass exceeds that of the whole carrier.
-/

open MeasureTheory Filter Set Classical

noncomputable section
namespace Prognostics.Borel.MassExhaustion

variable (t : MassExhaustion) (M : ℕ → Board → Measure Board)

/-- An admissible cutoff at resolution j. For each later part there are
arbitrarily late levels where the increment is small and at least half
of the carrier is still free. -/
def goodCut (j k : ℕ) : Event :=
  {x | ∀ l ≥ k, ∀ N : ℕ, ∃ n ≥ N,
    0 < (M n x).real t.carrier ∧
    2 * (M n x).real (t.part l) ≤ (M n x).real t.carrier ∧
    (2 : ℝ) ^ (j+3) * ((M n x).real (t.part l) - (M n x).real (t.part k))
      ≤ (M n x).real t.carrier}

theorem goodCut_exists [∀ n x, IsProbabilityMeasure (M n x)] (j : ℕ) (x : Board) :
    ∃ k : ℕ, j ≤ k ∧ (x ∉ t.escapes M ∨ x ∈ t.goodCut M j k) := by
  by_cases hx : x ∈ t.escapes M
  · by_contra h
    have bad (k : ℕ) (hk : j ≤ k) : x ∉ t.goodCut M j k :=
      fun h' => h ⟨k, hk, Or.inr h'⟩
    unfold goodCut at bad
    simp only [mem_setOf_eq] at bad
    push Not at bad
    let c : ℕ := 2 ^ (j + 3)
    have hc : (c : ℝ) = 2 ^ (j + 3) := by simp [c]
    have hc' : 0 < (c : ℝ) := by rw [hc]; positivity
    have chain (s : ℕ) : ∃ k ≥ j, ∃ N : ℕ, ∀ n ≥ N, 0 < (M n x).real t.carrier →
        2 * (M n x).real (t.part k) ≤ (M n x).real t.carrier →
        (s : ℝ) * (M n x).real t.carrier ≤ (c : ℝ) * (M n x).real (t.part k) := by
      induction s with
      | zero =>
        refine ⟨j, le_rfl, 0, ?_⟩
        intro n _ _ _
        rw [Nat.cast_zero, zero_mul]
        exact mul_nonneg hc'.le measureReal_nonneg
      | succ s ih =>
        obtain ⟨k, hk, N, hN⟩ := ih
        obtain ⟨l, hl, N', hN'⟩ := bad k hk
        refine ⟨l, hk.trans hl, max N N', ?_⟩
        intro n hn hp hpart
        have hle : (M n x).real (t.part k) ≤ (M n x).real (t.part l) :=
          measureReal_mono (t.mono hl)
        have hprev := hN n (le_trans (le_max_left _ _) hn) hp (by linarith)
        have hstep := hN' n (le_trans (le_max_right _ _) hn) hp hpart
        rw [← hc] at hstep
        rw [Nat.cast_succ]
        linarith only [hprev, hstep]
    obtain ⟨k, _, N, hN⟩ := chain c
    obtain ⟨n, hn, hp, hpart⟩ := hx k N
    have hle := le_of_mul_le_mul_left (hN n hn hp hpart) hc'
    linarith
  · exact ⟨j, le_rfl, Or.inl hx⟩

variable [∀ n x, IsProbabilityMeasure (M n x)]

/-- Least admissible cutoff not below the requested resolution. -/
def cutoff (j : ℕ) (x : Board) : ℕ := Nat.find (t.goodCut_exists M j x)

theorem le_cutoff (j : ℕ) (x : Board) : j ≤ t.cutoff M j x :=
  (Nat.find_spec (t.goodCut_exists M j x)).1

theorem cutoff_spec (j : ℕ) {x : Board} (hx : x ∈ t.escapes M) :
    x ∈ t.goodCut M j (t.cutoff M j x) :=
  (Nat.find_spec (t.goodCut_exists M j x)).2.resolve_left (not_not.mpr hx)

theorem cutoff_mono (x : Board) : Monotone (fun j => t.cutoff M j x) := by
  intro i j hij
  refine Nat.find_min' (t.goodCut_exists M i x) ⟨hij.trans (t.le_cutoff M j x), ?_⟩
  by_cases hx : x ∈ t.escapes M
  · right
    intro l hl N
    obtain ⟨n, hn, hp, hpart, hsmall⟩ := t.cutoff_spec M j hx l hl N
    refine ⟨n, hn, hp, hpart, le_trans ?_ hsmall⟩
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.add_le_add_right hij 3))
      (sub_nonneg.mpr (measureReal_mono (t.mono hl)))
  · exact Or.inl hx

private theorem often_congr {P Q : ℕ → Prop} (h : ∀ᶠ n in atTop, P n ↔ Q n) :
    (∀ N, ∃ n ≥ N, P n) ↔ ∀ N, ∃ n ≥ N, Q n := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp h
  constructor
  · intro hp N
    obtain ⟨n, hn, hP⟩ := hp (max N m)
    exact ⟨n, (le_max_left _ _).trans hn, (hm n ((le_max_right _ _).trans hn)).mp hP⟩
  · intro hq N
    obtain ⟨n, hn, hQ⟩ := hq (max N m)
    exact ⟨n, (le_max_left _ _).trans hn, (hm n ((le_max_right _ _).trans hn)).mpr hQ⟩

omit [∀ n x, IsProbabilityMeasure (M n x)] in
theorem escapes_congr {x y : Board} (h : ∀ᶠ n in atTop, M n x = M n y) :
    x ∈ t.escapes M ↔ y ∈ t.escapes M := by
  apply forall_congr'
  intro k
  apply often_congr
  filter_upwards [h] with n hn
  rw [hn]

omit [∀ n x, IsProbabilityMeasure (M n x)] in
theorem goodCut_congr (j k : ℕ) {x y : Board} (h : ∀ᶠ n in atTop, M n x = M n y) :
    x ∈ t.goodCut M j k ↔ y ∈ t.goodCut M j k := by
  apply forall_congr'
  intro l
  apply forall_congr'
  intro _
  apply often_congr
  filter_upwards [h] with n hn
  rw [hn]

theorem cutoff_congr (j : ℕ) {x y : Board} (h : ∀ᶠ n in atTop, M n x = M n y) :
    t.cutoff M j x = t.cutoff M j y := by
  unfold cutoff
  apply Nat.find_congr'
  intro k
  exact and_congr Iff.rfl (or_congr (not_congr (t.escapes_congr M h)) (t.goodCut_congr M j k h))

variable (hM : ∀ n (A : Event), MeasurableSet A → Measurable fun x => (M n x).real A)
include hM

omit [∀ n x, IsProbabilityMeasure (M n x)] in
theorem measurable_escapes : MeasurableSet (t.escapes M) := by
  simp only [escapes, setOf_forall, setOf_exists, setOf_and]
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun N =>
    MeasurableSet.iUnion fun n => (MeasurableSet.const _).inter ?_
  have hc := hM n _ t.measurable_carrier
  exact (measurableSet_lt measurable_const hc).inter
    (measurableSet_le (measurable_const.mul (hM n _ (t.measurable k))) hc)

omit [∀ n x, IsProbabilityMeasure (M n x)] in
theorem measurable_goodCut (j k : ℕ) : MeasurableSet (t.goodCut M j k) := by
  simp only [goodCut, setOf_forall, setOf_exists, setOf_and]
  refine MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n =>
      (MeasurableSet.const _).inter ?_
  have hc := hM n _ t.measurable_carrier
  have hl := hM n _ (t.measurable l)
  have hk := hM n _ (t.measurable k)
  exact (measurableSet_lt measurable_const hc).inter
    ((measurableSet_le (measurable_const.mul hl) hc).inter
    (measurableSet_le (measurable_const.mul (hl.sub hk)) hc))

theorem measurable_cutoff (j : ℕ) : Measurable (t.cutoff M j) :=
  measurable_find (t.goodCut_exists M j) fun k =>
    (MeasurableSet.const _).inter
      ((t.measurable_escapes M hM).compl.union (t.measurable_goodCut M hM j k))

end Prognostics.Borel.MassExhaustion
