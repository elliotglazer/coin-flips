import Prognostics.Borel.FrequencyCluster
import Prognostics.Borel.OrbitLimitContinuity
import Prognostics.Borel.LawDeFinetti
import Prognostics.Borel.RepresentationOrbitMeasure

/-!
# Subsequence limits of the finite permutation orbit measures

For each board one subsequence works at once for all clopen tests. The bias
is the invariant lower empirical limit, including when the full sequence of
frequencies diverges or this limit is an endpoint.
-/

open Filter MeasureTheory
open scoped Topology
noncomputable section
namespace Prognostics.Borel

variable (sampling : ∀ (x : Board) (C : Event) {k : ℕ}, MeasurableSet C →
    Supported (Finset.range k : Set ℕ) C →
    Tendsto (fun n => (orbitMeasure n x).real C -
      (bern (Exchangeable.empiricalBias n x)).real C) atTop (𝓝 0))

include sampling

theorem tendsto_orbitMeasure_clopen {x : Board} {φ : ℕ → ℕ} {p : Bias}
    (hφ : StrictMono φ) (hp : Tendsto (fun n => frequency x (φ n)) atTop (𝓝 p.val))
    {K : Event} (hK : IsClopen K) :
    Tendsto (fun n => (orbitMeasure (φ n) x).real K) atTop (𝓝 ((bern p).real K)) := by
  obtain ⟨k, hs⟩ := clopen_supported_prefix hK
  have h1 := (sampling x K hK.isOpen.measurableSet hs).comp
    hφ.tendsto_atTop
  have h2 : Tendsto (fun n => Exchangeable.empiricalBias (φ n) x) atTop (𝓝 p) :=
    tendsto_subtype_rng.mpr hp
  have h3 := ((continuous_bern_real_of_finset hs).tendsto p).comp h2
  simpa only [Function.comp_def, sub_add_cancel, zero_add] using h1.add h3

/-- A single subsequence works for every clopen event. -/
theorem clusterBias_orbit_subseq (x : Board) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ K : Event, IsClopen K →
      Tendsto (fun n => (orbitMeasure (φ n) x).real K) atTop
        (𝓝 ((bern (clusterBias x)).real K)) := by
  obtain ⟨φ, hm, ht⟩ := clusterBias_subseq x
  exact ⟨φ, hm, fun _ hK => tendsto_orbitMeasure_clopen sampling hm ht hK⟩

theorem clusterBias_density_frequently_lt (x : Board) {K : Event} (hK : IsClopen K)
    {q : ℝ} (hq : (bern (clusterBias x)).real K < q) :
    ∃ᶠ n in atTop, (orbitMeasure n x).real K < q := by
  obtain ⟨φ, hm, ht⟩ := clusterBias_orbit_subseq sampling x
  rw [frequently_atTop]
  intro N
  obtain ⟨n, hn, hlt⟩ := ((hm.tendsto_atTop.eventually (eventually_ge_atTop N)).and
    ((tendsto_order.mp (ht K hK)).2 _ hq)).exists
  exact ⟨φ n, hn, hlt⟩

theorem clusterBias_density_lt (x : Board) {K : Event} (hK : IsClopen K)
    {q : ℝ} (hq : (bern (clusterBias x)).real K < q) :
    ∃ n, (orbitMeasure n x).real K < q :=
  (clusterBias_density_frequently_lt sampling x hK hq).exists

theorem clusterBias_density_frequently_gt (x : Board) {K : Event} (hK : IsClopen K)
    {q : ℝ} (hq : q < (bern (clusterBias x)).real K) :
    ∃ᶠ n in atTop, q < (orbitMeasure n x).real K := by
  obtain ⟨φ, hm, ht⟩ := clusterBias_orbit_subseq sampling x
  rw [frequently_atTop]
  intro N
  obtain ⟨n, hn, hlt⟩ := ((hm.tendsto_atTop.eventually (eventually_ge_atTop N)).and
    ((tendsto_order.mp (ht K hK)).1 _ hq)).exists
  exact ⟨φ n, hn, hlt⟩

end Prognostics.Borel
