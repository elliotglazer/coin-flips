import Prognostics.Borel.Characterization
open Prognostics.Borel
noncomputable section

example (r : Ranking) :
    Prognostic r ↔ ∃! p : Bias, ∀ {E F : Event}, MeasurableSet E → MeasurableSet F →
      (r E F ↔ bern p E ≤ bern p F) :=
  prognostic_iff r

example : Bias ≃ BorelPrognostic := bernoulliEquiv
