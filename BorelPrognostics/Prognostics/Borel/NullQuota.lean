import Prognostics.Borel.NullBudget
import Prognostics.Borel.CalcMoments

/-! # The finite-orbit quota for every invariant universally null event -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Prognostics.Borel

/-- A prefix event can be tested at a finite orbit level with arbitrarily
small positive excess over its probability at the invariant cluster bias. -/
theorem NullOrbit.clusterBias_prefix_lt (x : Board) {k : ℕ} {E : Event}
    (hE : Supported (Iio k) E) (ε : ℝ) (hε : 0 < ε) :
    ∃ n, NullOrbit.density n x E < (bern (clusterBias x) E).toReal + ε := by
  obtain ⟨φ, hφ, hlim⟩ := clusterBias_subseq x
  have hd := NullOrbit.tendsto_density (p := clusterBias x) hφ hlim hE
  obtain ⟨m, hm⟩ := (hd.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).exists
  exact ⟨φ m, hm⟩

/-- Give each member of an invariant universally null event a Borel label and
an invariant fraction of its finite orbits large enough to accommodate two
copies of every point with that label at a suitable level. -/
theorem quota_of_bern_null {X : Event} (hX : MeasurableSet X)
    (hinv : ∀ σ : OrbitPerm, rho σ.val ⁻¹' X = X)
    (h0 : ∀ p, bern p X = 0) : Nonempty (OrbitQuota X) :=
  NullOrbit.quota_of_prefix_bound NullOrbit.clusterBias_prefix_lt hX hinv h0

end Prognostics.Borel
