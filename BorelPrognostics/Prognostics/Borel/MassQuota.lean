import Prognostics.Borel.MassEscape
import Prognostics.Borel.MassCutoffs
import Prognostics.Borel.RepresentationOrbitMeasure

/-! # Geometric counting quotas on finite permutation orbits

For each escaping exhaustion, retain the part of its carrier above the
first cutoff. Assign each retained board to the first later cutoff that
contains it. The cutoffs agree across an entire orbit, so each class has
an arbitrarily late finite level at which its cardinality obeys its quota.
The retained parts meet every orbit in the original invariant Borel set.
-/

open MeasureTheory Set Filter Classical

noncomputable section
namespace Prognostics.Borel

namespace MassExhaustion
variable (t : MassExhaustion)

private theorem orbitMeasurable (n : ℕ) (A : Event) (hA : MeasurableSet A) :
    Measurable (fun x => (orbitMeasure n x).real A) :=
  measurable_orbitMeasure_real n hA

private theorem eventually_eq {n : ℕ} {x y : Board} (h : y ∈ orbitLevel n x) :
    ∀ᶠ m in atTop, orbitMeasure m x = orbitMeasure m y := by
  filter_upwards [eventually_ge_atTop n] with m hm
  exact orbitMeasure_eq (orbitLevel_mono x hm h)

private theorem measurable_cutPart (j : ℕ) :
    MeasurableSet {x | x ∈ t.part (t.cutoff orbitMeasure j x)} := by
  have he : {x | x ∈ t.part (t.cutoff orbitMeasure j x)} =
      ⋃ k, {x | t.cutoff orbitMeasure j x = k} ∩ t.part k := by
    ext x
    simp
  rw [he]
  exact MeasurableSet.iUnion fun k =>
    (measurableSet_eq_fun (t.measurable_cutoff orbitMeasure orbitMeasurable j)
      measurable_const).inter (t.measurable k)

/-- First later cutoff containing the board. Off the carrier use index zero. -/
private theorem group_exists (x : Board) :
    ∃ j : ℕ, x ∉ t.carrier ∨ x ∈ t.part (t.cutoff orbitMeasure (j+1) x) := by
  by_cases hx : x ∈ t.carrier
  · rw [← t.cover] at hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact ⟨j, Or.inr (t.mono ((Nat.le_succ j).trans (t.le_cutoff _ _ x)) hj)⟩
  · exact ⟨0, Or.inl hx⟩

def quotaIndex (x : Board) : ℕ := Nat.find (t.group_exists x)

theorem measurable_quotaIndex : Measurable t.quotaIndex :=
  measurable_find t.group_exists fun j =>
    t.measurable_carrier.compl.union (t.measurable_cutPart (j+1))

/-- The portion of the escaping carrier on which the quota argument works. -/
def quotaSet (X : Event) : Event :=
  X ∩ t.escapes orbitMeasure ∩ (t.carrier \ {x | x ∈ t.part (t.cutoff orbitMeasure 0 x)})

theorem measurable_quotaSet {X : Event} (hX : MeasurableSet X) : MeasurableSet (t.quotaSet X) :=
  (hX.inter (t.measurable_escapes orbitMeasure orbitMeasurable)).inter
    (t.measurable_carrier.diff (t.measurable_cutPart 0))

theorem quotaSet_subset (X : Event) : t.quotaSet X ⊆ X := fun _ hx => hx.1.1

private theorem quotaSet_on_class {X : Event}
    (hinv : ∀ σ : OrbitPerm, rho σ.val ⁻¹' X = X)
    {x : Board} (hx : x ∈ X) (he : x ∈ t.escapes orbitMeasure)
    {n : ℕ} {y : Board} (hy : y ∈ orbitLevel n x) :
    y ∈ t.quotaSet X ↔ y ∈ t.carrier \ t.part (t.cutoff orbitMeasure 0 x) := by
  have hyX : y ∈ X := by
    obtain ⟨σ, rfl⟩ := mem_orbitLevel_orbit hy
    change x ∈ rho σ.val ⁻¹' X
    rwa [hinv]
  have hxy := eventually_eq hy
  have hye := (t.escapes_congr orbitMeasure hxy).mp he
  simp only [quotaSet, mem_inter_iff, hyX, hye, true_and, mem_diff, mem_setOf_eq,
    t.cutoff_congr orbitMeasure 0 hxy]

private theorem quotaIndex_on_class {X : Event} {x y : Board} {n j : ℕ}
    (h : y ∈ orbitLevel n x) (hy : y ∈ t.quotaSet X) (hj : t.quotaIndex y = j) :
    y ∈ t.part (t.cutoff orbitMeasure (j+1) x) \ t.part (t.cutoff orbitMeasure j x) := by
  have hxy := eventually_eq h
  rw [t.cutoff_congr orbitMeasure (j+1) hxy, t.cutoff_congr orbitMeasure j hxy]
  constructor
  · rw [← hj]
    exact (Nat.find_spec (t.group_exists y)).resolve_left (not_not.mpr hy.2.1)
  · cases j with
    | zero => exact hy.2.2
    | succ j =>
      intro hpart
      have hle : t.quotaIndex y ≤ j := Nat.find_min' (t.group_exists y) (Or.inr hpart)
      omega

private theorem orbit_exists_mem {n : ℕ} {x : Board} {A : Event} (hA : MeasurableSet A)
    (hp : 0 < (orbitMeasure n x).real A) : ∃ y ∈ orbitLevel n x, y ∈ A := by
  rw [orbitMeasure_real n x hA] at hp
  have hpos : 0 < ((orbitLevel n x).filter (· ∈ A)).card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_div] at hp
    exact (lt_irrefl _ hp)
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  exact ⟨y, Finset.mem_filter.mp hy⟩

private theorem orbit_card_bound {n : ℕ} {x : Board} {A B : Event}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (j : ℕ)
    (h : 2 ^ (j+2) * (orbitMeasure n x).real A ≤ (orbitMeasure n x).real B)
    {P Q : Board → Prop} [DecidablePred P] [DecidablePred Q]
    (hP : ∀ y ∈ orbitLevel n x, P y → y ∈ A)
    (hQ : ∀ y ∈ orbitLevel n x, y ∈ B → Q y) :
    2 ^ (j+2) * ((orbitLevel n x).filter P).card ≤ ((orbitLevel n x).filter Q).card := by
  rw [orbitMeasure_real n x hA, orbitMeasure_real n x hB, ← mul_div_assoc] at h
  have hd : (0 : ℝ) < ((orbitLevel n x).card : ℝ) :=
    Nat.cast_pos.mpr (orbitLevel_card_pos n x)
  have hcard := (div_le_div_iff_of_pos_right hd).mp h
  have h' : 2 ^ (j+2) * ((orbitLevel n x).filter (· ∈ A)).card ≤
      ((orbitLevel n x).filter (· ∈ B)).card := by exact_mod_cast hcard
  refine le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
    (le_trans h' (Finset.card_le_card ?_))
  · intro y hy
    obtain ⟨hy, hp⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hy, hP y hy hp⟩
  · intro y hy
    obtain ⟨hy, hb⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hy, hQ y hy hb⟩

/-- Each orbit escaping this exhaustion meets the retained set. -/
theorem escapes_subset_saturation {X : Event}
    (hinv : ∀ σ : OrbitPerm, rho σ.val ⁻¹' X = X) :
    X ∩ t.escapes orbitMeasure ⊆ saturation (t.quotaSet X) := by
  rintro x ⟨hx, he⟩
  let k := t.cutoff orbitMeasure 0 x
  obtain ⟨n, _, hp, hpart⟩ := he k 0
  let R := t.carrier \ t.part k
  have hR : 0 < (orbitMeasure n x).real R := by
    rw [show R = t.carrier \ t.part k from rfl,
      measureReal_diff (t.subset k) (t.measurable k)]
    linarith
  obtain ⟨y, hyn, hyr⟩ :=
    orbit_exists_mem (t.measurable_carrier.diff (t.measurable k)) hR
  exact mem_saturation_iff_orbitLevel.mpr
    ⟨n, y, hyn, (t.quotaSet_on_class hinv hx he hyn).mpr hyr⟩

/-- The geometric quota for a single class. The first cutoff has already
been removed, leaving at least half the original carrier at the chosen level. -/
theorem quota_bound {X : Event} (hinv : ∀ σ : OrbitPerm, rho σ.val ⁻¹' X = X)
    {x : Board} (hx : x ∈ t.quotaSet X) (j N : ℕ) :
    ∃ n ≥ N, 2 ^ (j+2) *
        ((orbitLevel n x).filter (fun y => y ∈ t.quotaSet X ∧ t.quotaIndex y = j)).card ≤
        ((orbitLevel n x).filter (· ∈ t.quotaSet X)).card := by
  let k := fun i => t.cutoff orbitMeasure i x
  have hk : Monotone k := t.cutoff_mono orbitMeasure x
  have hsub : t.part (k j) ⊆ t.part (k (j+1)) := t.mono (hk (Nat.le_succ j))
  have hsub' : t.part (k 0) ⊆ t.part (k (j+1)) := t.mono (hk (Nat.zero_le _))
  obtain ⟨n, hn, _, hhalf, hinc⟩ :=
    t.cutoff_spec orbitMeasure j hx.1.2 (k (j+1)) (hk (Nat.le_succ j)) N
  let B := t.part (k (j+1)) \ t.part (k j)
  let R := t.carrier \ t.part (k 0)
  have hB : MeasurableSet B := (t.measurable _).diff (t.measurable _)
  have hR : MeasurableSet R := t.measurable_carrier.diff (t.measurable _)
  have hsmall : 2 ^ (j+2) * (orbitMeasure n x).real B ≤ (orbitMeasure n x).real R := by
    unfold B R
    rw [measureReal_diff hsub (t.measurable _),
      measureReal_diff (t.subset _) (t.measurable _)]
    have hfirst := measureReal_mono (μ := orbitMeasure n x) hsub'
    change 2 ^ (j + 3) * ((orbitMeasure n x).real (t.part (k (j+1))) -
      (orbitMeasure n x).real (t.part (k j))) ≤ (orbitMeasure n x).real t.carrier at hinc
    rw [pow_succ] at hinc
    linarith only [hhalf, hinc, hfirst]
  refine ⟨n, hn, orbit_card_bound hB hR j hsmall ?_ ?_⟩
  · rintro y hy ⟨hy', hj⟩
    exact t.quotaIndex_on_class hy hy' hj
  · intro y hy
    exact (t.quotaSet_on_class hinv hx.1.1 hx.1.2 hy).mpr

end MassExhaustion

/-- In the absence of an invariant probability supported on X, countably
many Borel subsets of X meet all its orbits. Each admits a Borel grouping
with geometric counting bounds on finite prefix orbits. -/
theorem mass_quota_cover (X : Event) (hX : MeasurableSet X)
    (hinv : ∀ σ : OrbitPerm, rho σ.val ⁻¹' X = X)
    (hno : ¬ ∃ μ : Measure Board, IsProbabilityMeasure μ ∧ Exchangeable μ ∧ μ X = 1) :
    ∃ (A : ℕ → Event) (p : ℕ → Board → ℕ),
      (∀ i, MeasurableSet (A i)) ∧ (∀ i, Measurable (p i)) ∧
      (∀ i, A i ⊆ X) ∧ X ⊆ ⋃ i, saturation (A i) ∧
      ∀ i, ∀ x ∈ A i, ∃ n, 2 ^ (p i x + 2) *
        ((orbitLevel n x).filter (fun y => y ∈ A i ∧ p i y = p i x)).card ≤
        ((orbitLevel n x).filter (· ∈ A i)).card := by
  obtain ⟨t, ht⟩ := mass_escape_cover orbitMeasure orbitMeasure_eventually X hX
    (orbitMeasure_invariant hX hinv) hno
  refine ⟨fun i => (t i).quotaSet X, fun i => (t i).quotaIndex,
    fun i => (t i).measurable_quotaSet hX, fun i => (t i).measurable_quotaIndex,
    fun i => (t i).quotaSet_subset X, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (ht hx)
    exact mem_iUnion.mpr ⟨i, (t i).escapes_subset_saturation hinv ⟨hx, hi⟩⟩
  · intro i x hx
    obtain ⟨n, _, hn⟩ := (t i).quota_bound hinv hx ((t i).quotaIndex x) 0
    exact ⟨n, hn⟩

end Prognostics.Borel
