import Prognostics.Borel.MassBudget
import Prognostics.Borel.MassJoin
import Prognostics.Borel.CompressionAllocation

/-! # Nadkarni's compression implication for finite coordinate permutations

The finite prefix orbits exhaust the action. Weak compactness and a Borel
induction give a countable cover by sets with escaping finite-orbit mass.
Geometric quotas allow two disjoint copies of a carrier in each of these
sets. Choosing one carrier per orbit gives the required Borel compression.
-/

namespace Prognostics.Borel

/-- The precise compression statement used in the auxiliary nullity theorem.
It is proved here for the finite-permutation action on binary boards. -/
theorem nadkarni_hyperfinite : Nadkarni := by
  intro X hX hinv hno
  obtain ⟨A, hA, _, hcov, hq⟩ := mass_orbit_quota_cover X hX hinv hno
  apply compress_of_saturation_cover hX hinv hA hcov
  intro i
  obtain ⟨q⟩ := hq i
  exact q.compress (hA i)

end Prognostics.Borel
