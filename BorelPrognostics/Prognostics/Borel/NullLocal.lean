import Prognostics.Borel.Calculus
import Prognostics.Borel.Frequency
import Prognostics.Borel.LawProduct
import Prognostics.Borel.NullCover

/-!
# Fixed-bias localization using an even-coordinate estimate

We use the total estimator on the even subsequence as the bias label. For
each sparse piece, choose a further infinite subsequence of the evens which
can be added to the support while retaining an infinite complement. The two
estimators agree outside a universally null event supported on the evens.
This avoids any assumption that the full-board empirical limit exists in
the section order before the global nullity theorem has been proved.
-/

open Set MeasureTheory Filter
noncomputable section
namespace Prognostics.Borel
namespace NullSupport

/-- Bias estimated from a selected sequence of coordinates. -/
def readout (t : ℕ → ℕ) : Board → Bias := estimate ∘ rho t

theorem measurable_readout (t : ℕ → ℕ) : Measurable (readout t) :=
  measurable_estimate.comp (measurable_rho t)

theorem readout_ae (p : Bias) {t : ℕ → ℕ} (ht : Function.Injective t) :
    ∀ᵐ x ∂bern p, readout t x = p :=
  (measurePreserving_rho p ht).quasiMeasurePreserving.ae (estimate_ae p)

theorem readout_eq {t : ℕ → ℕ} {x y : Board} (h : EqOn x y (range t)) :
    readout t x = readout t y :=
  congrArg estimate (show rho t x = rho t y from funext fun n => h (mem_range_self n))

/-- The disagreement of two selected estimators. -/
def discrepancy (t u : ℕ → ℕ) : Event := {x | readout t x ≠ readout u x}

theorem measurableSet_discrepancy (t u : ℕ → ℕ) : MeasurableSet (discrepancy t u) :=
  (measurableSet_eq_fun (measurable_readout t) (measurable_readout u)).compl

theorem null_discrepancy {r : Ranking} (hsp : SparseNullity r)
    {t u : ℕ → ℕ} (ht : Function.Injective t) (hu : Function.Injective u)
    (hc : (range t ∪ range u)ᶜ.Infinite) : Null r (discrepancy t u) := by
  refine hsp hc ?_ (measurableSet_discrepancy t u) ?_
  · intro x y h
    change readout t x ≠ readout u x ↔ readout t y ≠ readout u y
    rw [readout_eq (t := t) (h.mono subset_union_left),
      readout_eq (t := u) (h.mono subset_union_right)]
  · intro p
    have hh : ∀ᵐ x ∂bern p, readout t x = readout u x := by
      filter_upwards [readout_ae p ht, readout_ae p hu] with x h₁ h₂
      exact h₁.trans h₂.symm
    exact ae_iff.mp hh

/-- Restricting a null event at one bias to the corresponding readout fiber
makes it universally Bernoulli-null. -/
theorem zero_on_readout {p : Bias} {N : Event} (hN : bern p N = 0)
    {t : ℕ → ℕ} (ht : Function.Injective t) (q : Bias) :
    bern q (N ∩ readout t ⁻¹' {p}) = 0 := by
  by_cases h : q = p
  · subst q
    exact measure_mono_null inter_subset_left hN
  · refine measure_mono_null ?_ (ae_iff.mp (readout_ae q ht))
    intro x hx he
    exact h (he.symm.trans hx.2)

end NullSupport

open NullSupport
namespace SectionOrder

variable {r : Ranking} (hr : SectionOrder r)
include hr

/-- A single sparse piece can be localized to the even readout. -/
theorem localize_piece (hsp : SparseNullity r) {p : Bias} {M : Event}
    (hM : SparsePiece p M) : Null r (M ∩ readout ev ⁻¹' {p}) := by
  obtain ⟨hm, hn, s, hs, hsup⟩ := hM
  obtain ⟨t, ht, hte, hc⟩ := room hs
  have hme (u : ℕ → ℕ) : MeasurableSet (M ∩ readout u ⁻¹' {p}) :=
    hm.inter (measurable_readout u (measurableSet_singleton p))
  have n₁ : Null r (M ∩ readout t ⁻¹' {p}) := by
    refine hsp hc ?_ (hme t) (zero_on_readout hn ht)
    intro x y h
    exact and_congr (hsup (h.mono subset_union_left))
      (supported_rho t (estimate ⁻¹' {p}) (h.mono subset_union_right))
  have n₂ := null_discrepancy hsp ev_inj ht
    (by rw [union_eq_self_of_subset_right hte]; exact ev_coinfinite)
  have hd := measurableSet_discrepancy ev t
  refine hr.null_mono (hme ev) ((hme t).union hd) ?_ (hr.null_union (hme t) hd n₁ n₂)
  intro x hx
  by_cases he : readout ev x = readout t x
  · exact Or.inl ⟨hx.1, he.symm.trans hx.2⟩
  · exact Or.inr he

/-- The fixed-bias localization needed for every individual section.
The four-piece cover may depend on this section without any uniformity. -/
theorem localize_cover (hsp : SparseNullity r) {p : Bias} {N : Event}
    (hm : MeasurableSet N) (hcover : HasSparseCover p N) :
    Null r (N ∩ readout ev ⁻¹' {p}) := by
  obtain ⟨M, hsub, hpiece⟩ := hcover
  let A (i : Fin 4) := M i ∩ readout ev ⁻¹' {p}
  have hb := measurable_readout ev (measurableSet_singleton p)
  have hA (i : Fin 4) : MeasurableSet (A i) := (hpiece i).1.inter hb
  have hnull : Null r (⋃ i, A i) := by
    simpa only [Finset.mem_univ, iUnion_true] using
      hr.null_biUnion Finset.univ A (fun i _ => hA i)
        (fun i _ => hr.localize_piece hsp (hpiece i))
  refine hr.null_mono (hm.inter hb) (MeasurableSet.iUnion hA) ?_ hnull
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hsub hx.1)
  exact mem_iUnion.mpr ⟨i, hi, hx.2⟩

end SectionOrder
end Prognostics.Borel
