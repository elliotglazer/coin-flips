import Prognostics.Borel.LawKernel
import Prognostics.Borel.NullLocal
import Prognostics.Borel.NullSections

/-!
# From nullity on copies to universal Bernoulli nullity

The reduction needs a sparse cover for each fixed interior bias. Covers need
not be measurable as functions of the bias or the section. Only the exceptional
board event is used before taking sections. Its two components are supported on
proper coordinate subsets, so sparse nullity alone applies to them.
-/

open Set MeasureTheory
noncomputable section
namespace Prognostics.Borel

/-- The fixed-bias covering input to the global theorem. -/
def InteriorSparseCover : Prop :=
  ∀ {p : Bias}, 0 < p.val → p.val < 1 →
    ∀ {N : Event}, bern p N = 0 → HasSparseCover p N

theorem InteriorSparseCover.all (h : InteriorSparseCover) {p : Bias} {N : Event}
    (hN : bern p N = 0) : HasSparseCover p N := by
  refine HasSparseCover.of_interior ?_ h hN
  rintro q (hq | hq)
  · rw [show q = 0 from Subtype.ext hq]
    exact ⟨_, bern_zero⟩
  · rw [show q = 1 from Subtype.ext hq]
    exact ⟨_, bern_one⟩

namespace NullSupport

/-- Reading the even half of each half leaves the other coordinates unused.
The second part discards sections with nonzero mass at the estimated bias. -/
def exceptional (E : Event) : Event :=
  discrepancy (ev ∘ ev) (od ∘ ev) ∪ odd ⁻¹' badSections (readout ev) E

theorem measurableSet_exceptional {E : Event} (hE : MeasurableSet E) :
    MeasurableSet (exceptional E) :=
  (measurableSet_discrepancy _ _).union
    (measurable_odd (measurableSet_badSections measurable_bern (measurable_readout ev) hE))

theorem null_exceptional {r : Ranking} (hr : SectionOrder r) (hsp : SparseNullity r)
    {E : Event} (hE : MeasurableSet E) (hn : ∀ p : Bias, bern p E = 0) :
    Null r (exceptional E) := by
  have hb := measurableSet_badSections measurable_bern (measurable_readout ev) hE
  refine hr.null_union (measurableSet_discrepancy _ _) (measurable_odd hb)
    (null_discrepancy hsp (ev_inj.comp ev_inj) (od_inj.comp ev_inj)
      estimator_coinfinite) ?_
  refine hsp od_coinfinite (supported_rho od _) (measurable_odd hb) ?_
  intro p
  exact (bern_odd p hb).trans (badSections_null (readout_ae p ev_inj)
    (ae_sect_zero_of_prod hE ((bern_interleave p hE).trans (hn p))))

/-- Every board in a retained section certifies both facts needed by localization. -/
theorem retained {E : Event} {x y : Board} (hx : x ∈ sect (E \ exceptional E) y) :
    x ∈ sect E y ∩ readout ev ⁻¹' {readout ev y} ∧
      bern (readout ev y) (sect E y) = 0 := by
  have he : readout ev (even (interleave x y)) = readout ev (odd (interleave x y)) :=
    not_not.mp (fun h => hx.2 (Or.inl h))
  have hz : bern (readout ev (odd (interleave x y)))
      (sect E (odd (interleave x y))) = 0 :=
    not_not.mp (fun h => hx.2 (Or.inr h))
  rw [even_interleave, odd_interleave] at he
  rw [odd_interleave] at hz
  exact ⟨⟨hx.1, he⟩, hz⟩

end NullSupport

open NullSupport
variable {r : Ranking}

/-- Conglomerability combines the localized sections. No assertion about a
common null set across uncountably many sections is needed. -/
theorem SectionOrder.universal_of_sparse (hr : SectionOrder r)
    (hsp : SparseNullity r) (hcover : InteriorSparseCover) : UniversalNullity r := by
  intro E hE hn
  have hm := measurableSet_exceptional hE
  have hz := null_exceptional hr hsp hE hn
  have hg := hE.diff hm
  refine hr.trans hE hg MeasurableSet.empty (hr.null_remove hE hm hz).2 ?_
  apply hr.cong hg MeasurableSet.empty
  intro y
  change Null r (sect (E \ exceptional E) y)
  have hgy := measurableSet_sect hg y
  have hey := measurableSet_sect hE y
  by_cases hy : bern (readout ev y) (sect E y) = 0
  · have hlabel := measurable_readout ev (measurableSet_singleton (readout ev y))
    exact hr.null_mono hgy (hey.inter hlabel) (fun _ hx => (retained hx).1)
      (hr.localize_cover hsp hey (hcover.all hy))
  · exact hr.null_mono hgy MeasurableSet.empty (fun _ hx => (hy (retained hx).2).elim)
      (hr.refl MeasurableSet.empty)

/-- The only order-theoretic input beyond the section axioms is the
auxiliary nullity theorem on the induced orders. -/
theorem SectionOrder.universal_of_copies (hr : SectionOrder r)
    (haux : CopyNullity r) (hcover : InteriorSparseCover) : UniversalNullity r :=
  hr.universal_of_sparse (haux.sparse bern_preimage) hcover

theorem UniversalNullity.copies (hn : UniversalNullity r) : CopyNullity r := by
  intro j hj _ E hE hz
  exact hn (measurable_rho j hE) (fun p => (bern_preimage p hj hE).trans (hz p))

/-- Localization with the actual full empirical frequency, as in the paper. -/
theorem UniversalNullity.localize (hn : UniversalNullity r) {p : Bias} {N : Event}
    (hm : MeasurableSet N) (hz : bern p N = 0) : Null r (N ∩ frequencySet p) := by
  apply hn (hm.inter (measurableSet_frequencySet p))
  intro q
  by_cases h : q = p
  · subst q
    exact measure_mono_null inter_subset_left hz
  · exact measure_mono_null inter_subset_right (bern_frequencySet_ne h)

/-- The countable row corollary allows a different universally null event
on each row. The rows may overlap and need not cover the board. -/
theorem UniversalNullity.rows (hn : UniversalNullity r) {ι : Type*} [Countable ι]
    {t : ι → ℕ → ℕ} (ht : ∀ i, Function.Injective (t i))
    {E : ι → Event} (hm : ∀ i, MeasurableSet (E i))
    (hz : ∀ (i : ι) (p : Bias), bern p (E i) = 0) :
    Null r (⋃ i, rho (t i) ⁻¹' E i) := by
  refine hn (MeasurableSet.iUnion (fun i => measurable_rho (t i) (hm i))) ?_
  intro p
  exact measure_iUnion_null_iff.mpr (fun i => (bern_preimage p (ht i) (hm i)).trans (hz i p))

end Prognostics.Borel
