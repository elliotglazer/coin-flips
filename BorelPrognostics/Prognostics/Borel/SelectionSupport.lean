import Prognostics.Borel.LawMaps
import Prognostics.Borel.NullSupport

/-! # The support and pullback formulations of weak independence -/

open Set

namespace Prognostics.Borel

/-- On a Borel event, dependence only on a coordinate half is equivalent to being a
pullback from that half. Thus the formulation of (WI) in Basic is equivalent to the
support-based formulation. No axioms about the ranking are needed. -/
theorem weakIndependence_iff_supported (r : Ranking) :
    WeakIndependence r ↔
      ∀ {E F : Event}, MeasurableSet E → MeasurableSet F →
        Supported (range fun n : ℕ => 2 * n) E →
        Supported (range fun n : ℕ => 2 * n + 1) F →
        Null r (E ∩ F) → Null r E ∨ Null r F := by
  constructor
  · intro hw E F hE hF hsE hsF
    obtain ⟨A, hA, rfl⟩ := hsE.factor NullSupport.ev_inj hE
    obtain ⟨B, hB, rfl⟩ := hsF.factor NullSupport.od_inj hF
    exact hw hA hB
  · intro hw E F hE hF
    exact hw (hE.preimage measurable_even) (hF.preimage measurable_odd)
      (supported_rho (fun n => 2 * n) E) (supported_rho (fun n => 2 * n + 1) F)

end Prognostics.Borel
