import Prognostics.Borel.SparseCodes
import Prognostics.Borel.LawKernel
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Uniformly coded outer approximation for Bernoulli laws

For each fixed Borel event we find a measurable family of open supersets, one
per bias, whose excess probability is uniformly small. Countable intersections
use a bias-dependent finite intersection selected by the measurable excess.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

noncomputable section
namespace Prognostics.Borel.SparseParam

def excess (E : Event) (U : Joint) (p : Bias) : ℝ≥0∞ :=
  bern p (fiber U p \ E)

theorem measurable_excess {U : Joint} (hU : MeasurableSet U)
    {E : Event} (hE : MeasurableSet E) : Measurable (excess E U) := by
  let κ : Kernel Bias Board := ⟨bern, measurable_bern⟩
  exact Kernel.measurable_kernel_prodMk_left_of_finite (κ := κ)
    (hU.diff (hE.preimage measurable_snd))
    (fun p => by change IsFiniteMeasure (bern p); infer_instance)

/-- An open cover with an explicit joint code for each requested precision. -/
def Upper (E : Event) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ U : Joint, Coded U ∧
    ∀ p : Bias, E ⊆ fiber U p ∧ excess E U p < ε

theorem upper_of_prefix {E : Event} {n : ℕ} (hE : Supported (Iio n) E) : Upper E := by
  intro ε hε
  have hc : Prefix n (Prod.snd ⁻¹' E) :=
    ⟨(Sparse.isOpen_of_prefix hE).measurableSet.preimage measurable_snd, fun _ => hE⟩
  refine ⟨_, Coded.of_prefix hc, fun p => ⟨Subset.rfl, ?_⟩⟩
  change bern p (E \ E) < ε
  simpa using hε

theorem upper_iUnion {E : ℕ → Event} (hE : ∀ n, Upper (E n)) : Upper (⋃ n, E n) := by
  intro ε hε
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  choose U hU hcov using fun n => hE n (δ n) (hδ n)
  refine ⟨_, Coded.iUnion hU, fun p => ⟨?_, ?_⟩⟩
  · intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨n, (hcov n p).1 hn⟩
  · have hsub : fiber (⋃ n, U n) p \ (⋃ n, E n) ⊆ ⋃ n, (fiber (U n) p \ E n) := by
      rintro x ⟨hx, hnot⟩
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨n, hn, fun h => hnot (mem_iUnion.mpr ⟨n, h⟩)⟩
    exact lt_of_le_of_lt ((measure_mono hsub).trans ((measure_iUnion_le _).trans
      (ENNReal.tsum_le_tsum fun n => (hcov n p).2.le))) hsum

/-- Taking the union of all acceptable approximations realizes the first
acceptable index, because the family is decreasing. -/
theorem select_decreasing {U : ℕ → Joint} {E : Event} {ε : ℝ≥0∞}
    (hE : MeasurableSet E) (hU : ∀ n, Coded (U n)) (hmono : Antitone U)
    (hcover : ∀ p n, E ⊆ fiber (U n) p)
    (hok : ∀ p, ∃ n, excess E (U n) p < ε) :
    ∃ V : Joint, Coded V ∧ ∀ p, E ⊆ fiber V p ∧ excess E V p < ε := by
  classical
  let good (n : ℕ) := {p : Bias | excess E (U n) p < ε}
  have hg (n : ℕ) : MeasurableSet (good n) :=
    measurableSet_lt (measurable_excess (hU n).measurableSet hE) measurable_const
  let V := ⋃ n, (Prod.fst ⁻¹' good n) ∩ U n
  refine ⟨V, Coded.iUnion (fun n => (Coded.bias (hg n)).inter (hU n)), ?_⟩
  intro p
  let k := Nat.find (hok p)
  have hk : excess E (U k) p < ε := Nat.find_spec (hok p)
  refine ⟨fun x hx => mem_iUnion.mpr ⟨k, hk, hcover p k hx⟩, ?_⟩
  have hsub : fiber V p ⊆ fiber (U k) p := by
    intro x hx
    obtain ⟨n, hpn, hn⟩ := mem_iUnion.mp hx
    exact hmono (Nat.find_min' (hok p) hpn) hn
  have hdiff : fiber V p \ E ⊆ fiber (U k) p \ E := fun _ hx => ⟨hsub hx.1, hx.2⟩
  exact lt_of_le_of_lt (measure_mono hdiff) hk

/-- A point outside the target intersection but in all the approximations
must lie in at least one of their individual excess sets. -/
theorem upper_iInter {E : ℕ → Event} (hm : ∀ n, MeasurableSet (E n))
    (hE : ∀ n, Upper (E n)) : Upper (⋂ n, E n) := by
  classical
  intro ε hε
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  choose U hU hcov using fun n => hE n (δ n) (hδ n)
  let T (n : ℕ) := ⋂ j ∈ Finset.range n, U j
  have hT (n : ℕ) : Coded (T n) := Coded.finset_inter hU _
  have hmono : Antitone T := by
    intro n m hnm z hz
    exact mem_iInter₂.mpr fun j hj => mem_iInter₂.mp hz j (Finset.range_mono hnm hj)
  refine select_decreasing (MeasurableSet.iInter hm) hT hmono ?_ ?_
  · intro p n x hx
    exact mem_iInter₂.mpr fun j _ => (hcov j p).1 (mem_iInter.mp hx j)
  · intro p
    let D (n : ℕ) := fiber (T n) p \ (⋂ j, E j)
    have hD (n : ℕ) : MeasurableSet (D n) :=
      (measurable_prodMk_left (hT n).measurableSet).diff (MeasurableSet.iInter hm)
    have hd : Antitone D := by
      intro n m hnm x hx
      exact ⟨hmono hnm hx.1, hx.2⟩
    have hsub : (⋂ n, D n) ⊆ ⋃ j, (fiber (U j) p \ E j) := by
      intro x hx
      have hnot : x ∉ ⋂ j, E j := (mem_iInter.mp hx 0).2
      rw [mem_iInter] at hnot
      obtain ⟨j, hj⟩ := not_forall.mp hnot
      have hz := (mem_iInter.mp hx (j + 1)).1
      exact mem_iUnion.mpr ⟨j, mem_iInter₂.mp hz j (Finset.mem_range.mpr (Nat.lt_succ_self j)), hj⟩
    have hlt : bern p (⋂ n, D n) < ε :=
      lt_of_le_of_lt ((measure_mono hsub).trans ((measure_iUnion_le _).trans
        (ENNReal.tsum_le_tsum fun n => (hcov n p).2.le))) hsum
    rw [hd.measure_iInter (fun n => (hD n).nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩, iInf_lt_iff] at hlt
    exact hlt

theorem upper_prefix_pair {E : Event} {n : ℕ} (hE : Supported (Iio n) E) :
    Upper E ∧ Upper Eᶜ :=
  ⟨upper_of_prefix hE, upper_of_prefix (n := n) (fun _ _ hxy => not_congr (hE hxy))⟩

/-- Induction on the Borel σ-algebra generated by the prefix cylinders. -/
theorem upper_borel {E : Event} (hE : MeasurableSet E) : Upper E := by
  let C : Set Event := {A | ∃ (x : Board) (n : ℕ), A = PiNat.cylinder x n}
  have hgen : (inferInstance : MeasurableSpace Board) = MeasurableSpace.generateFrom C :=
    BorelSpace.measurable_eq.trans
      (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).borel_eq_generateFrom
  have h : MeasurableSet[MeasurableSpace.generateFrom C] E := hgen.le E hE
  clear hE
  suffices Upper E ∧ Upper Eᶜ from this.1
  induction E, h using MeasurableSpace.generateFrom_induction with
  | hC A hA _ =>
    obtain ⟨x, n, rfl⟩ := hA
    apply upper_prefix_pair (n := n)
    intro y z hyz
    rw [PiNat.mem_cylinder_iff, PiNat.mem_cylinder_iff]
    exact forall_congr' fun i => forall_congr' fun hi => by rw [hyz hi]
  | empty => exact upper_prefix_pair (n := 0) (fun _ _ _ => Iff.rfl)
  | compl A _ ih => exact ⟨ih.2, by rw [compl_compl]; exact ih.1⟩
  | iUnion A hm ih =>
    refine ⟨upper_iUnion (fun n => (ih n).1), ?_⟩
    rw [compl_iUnion]
    exact upper_iInter (fun n => (show MeasurableSet (A n) from hgen.ge (A n) (hm n)).compl)
      (fun n => (ih n).2)

end Prognostics.Borel.SparseParam
