import Prognostics.Borel.OrbitLimit
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Weak limits of the uniform measures on finite prefix orbits

For an arbitrary board, all weak accumulation points are Bernoulli
products. Their parameters are precisely the accumulation points of
the empirical frequencies. A single board need not have a limit.
-/

open Filter MeasureTheory Set
open scoped Topology
noncomputable section
namespace Prognostics.Borel

def orbitLaw (x : Board) (n : ℕ) : ProbabilityMeasure Board := ⟨orbitMeasure n x, inferInstance⟩

def bernLaw (p : Bias) : ProbabilityMeasure Board := ⟨bern p, inferInstance⟩

theorem isClopen_headsOn (s : Finset ℕ) : IsClopen (headsOn s) := by
  have he : headsOn s = ⋂ i ∈ s, (fun x : Board => x i) ⁻¹' {true} := by
    ext x
    simp
  rw [he]
  exact isClopen_biInter_finset fun i _ =>
    (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply i)

private theorem tendsto_test_clopen {ι : Type*} {L : Filter ι}
    {f : ι → ProbabilityMeasure Board} {ν : ProbabilityMeasure Board}
    (ht : Tendsto f L (𝓝 ν)) {C : Event} (hC : IsClopen C) :
    Tendsto (fun i => (f i : Measure Board).real C) L (𝓝 ((ν : Measure Board).real C)) := by
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' ht
    (show (ν : Measure Board) (frontier C) = 0 by rw [hC.frontier_eq, measure_empty])
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h

/-- Only the all-heads cylinders are needed for weak convergence on binary boards. -/
theorem tendsto_board_laws_iff_headsOn {ι : Type*} {L : Filter ι}
    {f : ι → ProbabilityMeasure Board} {ν : ProbabilityMeasure Board} :
    Tendsto f L (𝓝 ν) ↔ ∀ s, Tendsto (fun i => (f i : Measure Board).real (headsOn s))
      L (𝓝 ((ν : Measure Board).real (headsOn s))) := by
  constructor
  · exact fun h s => tendsto_test_clopen h (isClopen_headsOn s)
  · intro h
    apply tendsto_nhds_of_unique_mapClusterPt
    intro ξ hξ
    obtain ⟨U, hU, hu⟩ := mapClusterPt_iff_ultrafilter.mp hξ
    apply Subtype.ext
    change (ξ : Measure Board) = (ν : Measure Board)
    apply ext_headsOn
    intro s
    apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
    exact tendsto_nhds_unique (tendsto_test_clopen hu (isClopen_headsOn s))
      ((h s).mono_left hU)

theorem continuous_bernLaw : Continuous bernLaw := by
  apply continuous_iff_continuousAt.mpr
  intro p
  exact tendsto_board_laws_iff_headsOn.mpr fun s =>
    (continuous_bern_real_of_clopen (isClopen_headsOn s)).tendsto p

private theorem head_mass (p : Bias) :
    (bern p).real (headsOn {0}) = p.val := by
  rw [Measure.real, bern_headsOn, Finset.card_singleton, pow_one,
    ENNReal.toReal_ofReal p.property.1]

theorem tendsto_orbitLaw_of_frequency {x : Board} {p : Bias} {L : Filter ℕ}
    (hL : L ≤ atTop) (h : Tendsto (frequency x) L (𝓝 p.val)) :
    Tendsto (orbitLaw x) L (𝓝 (bernLaw p)) := by
  have hp : Tendsto (fun n => Exchangeable.empiricalBias n x) L (𝓝 p) :=
    tendsto_subtype_rng.mpr h
  apply tendsto_board_laws_iff_headsOn.mpr
  intro s
  have he := (tendsto_orbit_headsOn_sub_bern x s).mono_left hL
  have hm := ((continuous_bern_real_of_clopen (isClopen_headsOn s)).tendsto p).comp hp
  simpa only [Function.comp_def, sub_add_cancel, zero_add] using he.add hm

theorem tendsto_frequency_of_orbitLaw {x : Board} {ν : ProbabilityMeasure Board} {L : Filter ℕ}
    (hL : L ≤ atTop) (h : Tendsto (orbitLaw x) L (𝓝 ν)) :
    Tendsto (frequency x) L (𝓝 ((ν : Measure Board).real (headsOn {0}))) := by
  have ht : Tendsto (fun n => (orbitMeasure n x).real (headsOn {0})) L
      (𝓝 ((ν : Measure Board).real (headsOn {0}))) :=
    tendsto_test_clopen h (isClopen_headsOn {0})
  have he : Tendsto (fun n => (orbitMeasure n x).real (headsOn {0}) - frequency x n)
      L (𝓝 0) := by
    simpa only [head_mass, Exchangeable.empiricalBias] using
      (tendsto_orbit_headsOn_sub_bern x {0}).mono_left hL
  simpa only [sub_sub_cancel, sub_zero] using ht.sub he

theorem tendsto_orbitLaw_iff {x : Board} {p : Bias} {L : Filter ℕ} (hL : L ≤ atTop) :
    Tendsto (orbitLaw x) L (𝓝 (bernLaw p)) ↔ Tendsto (frequency x) L (𝓝 p.val) := by
  refine ⟨fun h => ?_, tendsto_orbitLaw_of_frequency hL⟩
  have ht : Tendsto (frequency x) L (𝓝 ((bern p).real (headsOn {0}))) :=
    tendsto_frequency_of_orbitLaw hL h
  rwa [head_mass] at ht

/-- A board has a weakly convergent subsequence at each of its empirical
cluster points, and no other weak limits are possible. -/
theorem orbitLaw_clusterPt_iff (x : Board) (ν : ProbabilityMeasure Board) :
    MapClusterPt ν atTop (orbitLaw x) ↔
      ∃ p : Bias, ν = bernLaw p ∧ MapClusterPt p.val atTop (frequency x) := by
  constructor
  · intro h
    obtain ⟨U, hU, hu⟩ := mapClusterPt_iff_ultrafilter.mp h
    let p : Bias := ⟨(ν : Measure Board).real (headsOn {0}),
      measureReal_nonneg, measureReal_le_one⟩
    have hp : Tendsto (frequency x) U (𝓝 p.val) := tendsto_frequency_of_orbitLaw hU hu
    exact ⟨p, tendsto_nhds_unique hu (tendsto_orbitLaw_of_frequency hU hp),
      mapClusterPt_iff_ultrafilter.mpr ⟨U, hU, hp⟩⟩
  · rintro ⟨p, rfl, hp⟩
    obtain ⟨U, hU, hu⟩ := mapClusterPt_iff_ultrafilter.mp hp
    exact mapClusterPt_iff_ultrafilter.mpr ⟨U, hU, tendsto_orbitLaw_of_frequency hU hu⟩

theorem clusterBias_orbitLaw_subseq (x : Board) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (orbitLaw x ∘ φ) atTop (𝓝 (bernLaw (clusterBias x))) := by
  obtain ⟨φ, hm, ht⟩ := clusterBias_subseq x
  exact ⟨φ, hm, tendsto_map'_iff.mp (tendsto_orbitLaw_of_frequency
    (show map φ atTop ≤ atTop from hm.tendsto_atTop) (tendsto_map'_iff.mpr ht))⟩

end Prognostics.Borel
