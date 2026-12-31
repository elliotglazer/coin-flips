import Prognostics.Borel.SparsePrefix

/-!
# Measurable codes for a bias-dependent open cover

The open subsets of the cube used below come with an increasing sequence of
jointly Borel prefix approximations. Having the codes themselves be measurable
lets us select new covers according to a Borel condition on the bias.
-/

open MeasureTheory Filter Set
noncomputable section
namespace Prognostics.Borel.SparseParam

abbrev Joint := Set (Bias × Board)
def fiber (U : Joint) (p : Bias) : Event := Prod.mk p ⁻¹' U

/-- Joint Borel measurability with a common bound on the coordinates examined. -/
def Prefix (n : ℕ) (U : Joint) : Prop :=
  MeasurableSet U ∧ ∀ p, Supported (Iio n) (fiber U p)

namespace Prefix

variable {m n : ℕ} {U V : Joint}

theorem mono (hU : Prefix m U) (hmn : m ≤ n) : Prefix n U := by
  refine ⟨hU.1, ?_⟩
  intro p x y hxy
  exact hU.2 p (fun _ hi => hxy (lt_of_lt_of_le hi hmn))

theorem empty (n : ℕ) : Prefix n ∅ :=
  ⟨MeasurableSet.empty, fun _ _ _ _ => Iff.rfl⟩

theorem bias {A : Set Bias} (hA : MeasurableSet A) (n : ℕ) :
    Prefix n (Prod.fst ⁻¹' A) :=
  ⟨hA.preimage measurable_fst, fun _ _ _ _ => Iff.rfl⟩

theorem inter (hU : Prefix n U) (hV : Prefix n V) : Prefix n (U ∩ V) := by
  refine ⟨hU.1.inter hV.1, ?_⟩
  intro p x y hxy
  exact and_congr (hU.2 p hxy) (hV.2 p hxy)

theorem diff (hU : Prefix n U) (hV : Prefix n V) : Prefix n (U \ V) := by
  refine ⟨hU.1.diff hV.1, ?_⟩
  intro p x y hxy
  exact and_congr (hU.2 p hxy) (not_congr (hV.2 p hxy))

theorem iUnion {ι : Type} [Countable ι] {F : ι → Joint} (h : ∀ i, Prefix n (F i)) :
    Prefix n (⋃ i, F i) := by
  refine ⟨MeasurableSet.iUnion (fun i => (h i).1), ?_⟩
  intro p x y hxy
  simp only [fiber, mem_preimage, mem_iUnion]
  exact exists_congr fun i => (h i).2 p hxy

theorem biUnion {F : ℕ → Joint} {s : Set ℕ} (h : ∀ i ∈ s, Prefix n (F i)) :
    Prefix n (⋃ i ∈ s, F i) := by
  refine ⟨MeasurableSet.iUnion (fun i => MeasurableSet.iUnion fun hi => (h i hi).1), ?_⟩
  intro p x y hxy
  simp only [fiber, mem_preimage, mem_iUnion]
  exact exists_congr fun i => exists_congr fun hi => (h i hi).2 p hxy

end Prefix

/-- A jointly measurable open family displayed as increasing prefix events. -/
def Coded (U : Joint) : Prop :=
  ∃ A : ℕ → Joint, Monotone A ∧ (∀ n, Prefix n (A n)) ∧ (⋃ n, A n) = U

namespace Coded

variable {U V : Joint}

theorem measurableSet (h : Coded U) : MeasurableSet U := by
  obtain ⟨A, _, hA, rfl⟩ := h
  exact MeasurableSet.iUnion fun n => (hA n).1

theorem of_prefix {n : ℕ} (h : Prefix n U) : Coded U := by
  let A (m : ℕ) := if n ≤ m then U else ∅
  refine ⟨A, ?_, ?_, ?_⟩
  · intro i j hij
    by_cases hi : n ≤ i
    · simp [A, hi, hi.trans hij]
    · simp [A, hi]
  · intro m
    by_cases hm : n ≤ m
    · simpa only [A, if_pos hm] using h.mono hm
    · simpa only [A, if_neg hm] using Prefix.empty m
  · refine Subset.antisymm (iUnion_subset ?_) ?_
    · intro m
      unfold A
      split <;> simp
    · intro z hz
      exact mem_iUnion.mpr ⟨n, by simpa [A] using hz⟩

theorem univ : Coded Set.univ :=
  of_prefix (n := 0) ⟨MeasurableSet.univ, fun _ _ _ _ => Iff.rfl⟩

theorem bias {A : Set Bias} (h : MeasurableSet A) : Coded (Prod.fst ⁻¹' A) :=
  of_prefix (Prefix.bias h 0)

theorem inter (hU : Coded U) (hV : Coded V) : Coded (U ∩ V) := by
  obtain ⟨A, hmA, hA, rfl⟩ := hU
  obtain ⟨B, hmB, hB, rfl⟩ := hV
  refine ⟨fun n => A n ∩ B n, fun _ _ h => inter_subset_inter (hmA h) (hmB h),
    fun n => (hA n).inter (hB n), Subset.antisymm ?_ ?_⟩
  · exact iUnion_subset fun n => inter_subset_inter (subset_iUnion A n) (subset_iUnion B n)
  · rintro z ⟨hz, hz'⟩
    obtain ⟨n, hn⟩ := mem_iUnion.mp hz
    obtain ⟨m, hm⟩ := mem_iUnion.mp hz'
    exact mem_iUnion.mpr ⟨max n m, hmA (le_max_left _ _) hn, hmB (le_max_right _ _) hm⟩

theorem finset_inter {V : ℕ → Joint} (h : ∀ n, Coded (V n)) (s : Finset ℕ) :
    Coded (⋂ j ∈ s, V j) := by
  induction s using Finset.induction_on with
  | empty => simpa using univ
  | @insert i s hi ih => simpa using (h i).inter ih

theorem iUnion {V : ℕ → Joint} (h : ∀ n, Coded (V n)) : Coded (⋃ n, V n) := by
  unfold Coded at h
  choose A hmA hA hV using h
  let B (n : ℕ) := ⋃ i ∈ Iic n, A i n
  refine ⟨B, ?_, fun n => Prefix.biUnion (fun i _ => hA i n), Subset.antisymm ?_ ?_⟩
  · intro n m hnm z hz
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion₂.mpr ⟨i, le_trans hi hnm, hmA i hnm hzi⟩
  · intro z hz
    obtain ⟨n, hn⟩ := mem_iUnion.mp hz
    obtain ⟨i, _, hzi⟩ := mem_iUnion₂.mp hn
    refine mem_iUnion.mpr ⟨i, ?_⟩
    rw [← hV i]
    exact mem_iUnion.mpr ⟨n, hzi⟩
  · intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    rw [← hV i] at hi
    obtain ⟨n, hn⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨max i n, mem_iUnion₂.mpr
      ⟨i, mem_Iic.mpr (le_max_left i n), hmA i (le_max_right _ _) hn⟩⟩

end Coded
end Prognostics.Borel.SparseParam
