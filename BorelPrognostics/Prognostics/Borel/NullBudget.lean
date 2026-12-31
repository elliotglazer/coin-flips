import Prognostics.Borel.CompressionQuota
import Prognostics.Borel.FrequencyCluster
import Prognostics.Borel.NullOrbit
import Prognostics.Borel.SparseParametric

/-!
# Orbit quotas from a parametric prefix cover

For a board x, take the smallest accumulation point p of its prefix
frequencies. This value is constant on the entire finite-permutation orbit.
Label x by the first test in the cover at p which it passes. Each label's
share is twice its test probability plus a positive summable allowance.
Along the subsequence tending to p, the finite orbit's density of the test
event eventually fits inside that allowance. The proof also applies when
p is an endpoint or the frequency of x does not converge.
-/

open MeasureTheory Set Filter
open scoped ENNReal Classical
noncomputable section
namespace Prognostics.Borel.NullOrbit

private theorem quarter_bound {f : ℕ → ℝ≥0∞}
    (hf : ∑' i, f i < (1 / 4 : ℝ≥0∞)) (s : Finset ℕ) :
    ∑ i ∈ s, (f i).toReal ≤ (1 / 4 : ℝ) := by
  have hq : (1 / 4 : ℝ≥0∞) ≠ ∞ := by simp
  have htop := ne_top_of_le_ne_top hq hf.le
  have h := ENNReal.toReal_mono hq ((ENNReal.sum_le_tsum s).trans hf.le)
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.ne_top_of_tsum_ne_top htop i)] at h
  simpa using h

/-- A Borel labelling by successful tests. Boards outside X are given a
default label so the labelling is total. -/
private theorem label_exists {X : Event} (hX : MeasurableSet X)
    {C : Bias → ℕ → Event}
    (hm : ∀ i, MeasurableSet {z : Bias × Board | z.2 ∈ C z.1 i})
    (hcov : ∀ p, X ⊆ limsup (C p) atTop) :
    ∃ label : Board → ℕ, Measurable label ∧
      ∀ x ∈ X, x ∈ C (clusterBias x) (label x) := by
  have h (x : Board) : ∃ i, x ∉ X ∨ x ∈ C (clusterBias x) i := by
    by_cases hx : x ∈ X
    · have hy := hcov (clusterBias x) hx
      rw [mem_limsup_iff_frequently_mem, frequently_atTop] at hy
      obtain ⟨i, _, hi⟩ := hy 0
      exact ⟨i, .inr hi⟩
    · exact ⟨0, .inl hx⟩
  refine ⟨fun x => Nat.find (h x), measurable_find h ?_, ?_⟩
  · intro i
    exact hX.compl.union ((measurable_clusterBias.prodMk measurable_id) (hm i))
  · intro x hx
    exact (Nat.find_spec (h x)).resolve_left (not_not.mpr hx)

/-- Within one finite orbit every labelled point passes the same test at
the same bias, so the label count is bounded by a single clopen count. -/
private theorem label_bound {X : Event} {C : Bias → ℕ → Event} {label : Board → ℕ}
    (hl : ∀ x ∈ X, x ∈ C (clusterBias x) (label x)) (n : ℕ) (x : Board) :
    ((orbitLevel n x).filter (fun y => y ∈ X ∧ label y = label x)).card ≤
      ((orbitLevel n x).filter (· ∈ C (clusterBias x) (label x))).card := by
  apply Finset.card_le_card
  intro y hy
  obtain ⟨hy, hX, hlabel⟩ := Finset.mem_filter.mp hy
  refine Finset.mem_filter.mpr ⟨hy, ?_⟩
  obtain ⟨σ, rfl⟩ := mem_orbitLevel_orbit hy
  have h := hl _ hX
  rwa [clusterBias_invariant, hlabel] at h

/-- The one finite-orbit estimate needed for compression. It is enough to
find one level for the test selected by each point. -/
theorem quota_of_prefix_bound
    (hb : ∀ (x : Board) {k : ℕ} {E : Event}, Supported (Iio k) E →
      ∀ ε : ℝ, 0 < ε → ∃ n, density n x E < (bern (clusterBias x) E).toReal + ε)
    {X : Event} (hX : MeasurableSet X)
    (hinv : ∀ σ : OrbitPerm, rho σ.val ⁻¹' X = X)
    (h0 : ∀ p, bern p X = 0) : Nonempty (OrbitQuota X) := by
  obtain ⟨C, hm, hc⟩ := parametric_prefix_cover hX h0
  obtain ⟨label, hmeas, hl⟩ := label_exists hX hm (fun p => (hc p).2.1)
  have hq : 0 < (1 / 4 : ℝ≥0∞) :=
    ENNReal.div_pos_iff.mpr ⟨one_ne_zero, ENNReal.ofNat_ne_top⟩
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hq.ne' ℕ
  have hδ' (i : ℕ) : 0 < (δ i).toReal :=
    ENNReal.toReal_pos (hδ i).ne'
      (ENNReal.ne_top_of_tsum_ne_top (ne_top_of_le_ne_top (by simp) hsum.le) i)
  let share (i : ℕ) (x : Board) : ℝ :=
    2 * ((bern (clusterBias x) (C (clusterBias x) i)).toReal + (δ i).toReal)
  refine ⟨⟨label, share, hmeas, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    have hmass : Measurable (fun p => bern p (C p i)) :=
      measurable_bern_family (A := fun p => C p i) (hm i)
    exact measurable_const.mul ((hmass.comp measurable_clusterBias).ennreal_toReal.add
      measurable_const)
  · intro i x
    exact mul_nonneg (by norm_num) (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  · intro i σ x
    simp only [share, clusterBias_invariant]
  · intro x s
    unfold share
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    linarith [quarter_bound (hc (clusterBias x)).2.2 s, quarter_bound hsum s]
  · intro x hx
    obtain ⟨n, hn⟩ := hb x ((hc (clusterBias x)).1 (label x)) _ (hδ' (label x))
    refine ⟨n, ?_⟩
    have hxall : (orbitLevel n x).filter (· ∈ X) = orbitLevel n x := by
      apply Finset.filter_true_of_mem
      intro y hy
      obtain ⟨σ, rfl⟩ := mem_orbitLevel_orbit hy
      change x ∈ rho σ.val ⁻¹' X
      rwa [hinv]
    have hpos : 0 < ((orbitLevel n x).card : ℝ) := Nat.cast_pos.mpr (card_pos n x)
    have hcount := (div_lt_iff₀ hpos).mp hn
    rw [hxall]
    unfold share
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((Nat.cast_le.mpr (label_bound hl n x)).trans hcount.le) (by norm_num)

end Prognostics.Borel.NullOrbit
