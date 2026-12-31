import Prognostics.Borel.Basic
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Measure.Real

/-!
# A Borel selector bisecting finitely many tests

An involution splits the moving part of the Cantor cube into two measurable
transversals. To balance a list of tests, first split one transversal along all
the tests and their translates. Exchange half of each resulting cell.
-/

open MeasureTheory Set
noncomputable section
namespace Prognostics.Borel.Matching

def Balanced (K L Y : Event) : Prop :=
  ∀ p : Bias, 0 < p.val → p.val < 1 → (bern p).real (Y ∩ K) = (bern p).real (Y ∩ L)

def CanSplit : Prop :=
  ∀ (V : Event), MeasurableSet V → ∀ (tests : List Event), (∀ Y ∈ tests, MeasurableSet Y) →
    ∃ K L : Event, MeasurableSet K ∧ MeasurableSet L ∧ K ⊆ V ∧ L ⊆ V ∧
      Disjoint K L ∧ K ∪ L = V ∧ ∀ Y : Event, Y = univ ∨ Y ∈ tests → Balanced K L Y

def flipIndex (n : ℕ) : ℕ := if n % 2 = 0 then n + 1 else n - 1

theorem flipIndex_involutive : Function.Involutive flipIndex := by
  intro n
  unfold flipIndex
  split_ifs <;> omega

def exchange : Equiv.Perm ℕ := flipIndex_involutive.toPerm

@[simp] theorem exchange_twice (x : Board) : rho exchange (rho exchange x) = x :=
  funext fun n => congrArg x (flipIndex_involutive n)

def turn (E : Event) : Event := rho exchange ⁻¹' E
def moving : Event := {x | rho exchange x ≠ x}

theorem turn_meas {E : Event} (h : MeasurableSet E) : MeasurableSet (turn E) :=
  h.preimage (measurable_rho _)

theorem turn_mono {E F : Event} (h : E ⊆ F) : turn E ⊆ turn F := preimage_mono h

@[simp] theorem turn_twice (E : Event) : turn (turn E) = E := by
  ext x
  simp [turn]

@[simp] theorem turn_union (E F : Event) : turn (E ∪ F) = turn E ∪ turn F := rfl
@[simp] theorem turn_inter (E F : Event) : turn (E ∩ F) = turn E ∩ turn F := rfl
@[simp] theorem turn_univ : turn univ = univ := rfl

theorem moving_omits (b : Bool) : (fun _ => b) ∉ moving := fun h => h rfl

theorem transversal :
    ∃ V : Event, MeasurableSet V ∧ Disjoint V (turn V) ∧ V ∪ turn V = moving := by
  let f := embeddingReal Board
  have hf : Measurable f := measurable_embeddingReal _
  have hi : Function.Injective f := (measurableEmbedding_embeddingReal Board).injective
  let V : Event := {x | f x < f (rho exchange x)}
  have ht (x : Board) : x ∈ turn V ↔ f (rho exchange x) < f x := by
    change f (rho exchange x) < f (rho exchange (rho exchange x)) ↔ _
    rw [exchange_twice]
  refine ⟨V, measurableSet_lt hf (hf.comp (measurable_rho _)), ?_, ?_⟩
  · exact Set.disjoint_left.mpr fun x hx hy => (not_lt_of_ge (le_of_lt hx)) ((ht x).mp hy)
  · ext x
    rw [mem_union, ht]
    change f x < f (rho exchange x) ∨ _ ↔ rho exchange x ≠ x
    rw [← ne_iff_lt_or_gt, hi.ne_iff, ne_comm]

def TurnInvariant : Prop :=
  ∀ p : Bias, ∀ E : Event, MeasurableSet E → (bern p).real (turn E) = (bern p).real E

theorem balanced_exchange (hi : TurnInvariant)
    {K L Y : Event} (hK : MeasurableSet K) (hL : MeasurableSet L) (hY : MeasurableSet Y)
    (hd : Disjoint K (turn L)) (hd' : Disjoint L (turn K))
    (h : Balanced K L Y) (h' : Balanced K L (turn Y)) :
    Balanced (K ∪ turn L) (L ∪ turn K) Y := by
  intro p hp hq
  have h1 := hi p _ ((turn_meas hY).inter hL)
  have h2 := hi p _ ((turn_meas hY).inter hK)
  rw [turn_inter, turn_twice] at h1 h2
  rw [inter_union_distrib_left, inter_union_distrib_left,
    measureReal_union (hd.mono inter_subset_right inter_subset_right) (hY.inter (turn_meas hL)),
    measureReal_union (hd'.mono inter_subset_right inter_subset_right) (hY.inter (turn_meas hK)),
    h1, h2, h p hp hq, h' p hp hq]

/-- Simultaneously balance every event in the list as well as the whole space. -/
theorem symmetric_bisection (hh : CanSplit) (hi : TurnInvariant)
    (tests : List Event) (hm : ∀ Y ∈ tests, MeasurableSet Y) :
    ∃ R : Event, MeasurableSet R ∧ Disjoint R (turn R) ∧ R ∪ turn R = moving ∧
      ∀ Y : Event, Y = univ ∨ Y ∈ tests → Balanced R (turn R) Y := by
  obtain ⟨V, hV, hd, hc⟩ := transversal
  have ht : ∀ Y ∈ tests ++ tests.map turn, MeasurableSet Y := by
    intro Y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hm _ hy
    · obtain ⟨Z, hz, rfl⟩ := List.mem_map.mp hy
      exact turn_meas (hm _ hz)
  obtain ⟨K, L, hK, hL, sk, sl, d, cov, bal⟩ := hh V hV _ ht
  have d1 := hd.mono sk (turn_mono sl)
  have d2 := hd.mono sl (turn_mono sk)
  have d3 : Disjoint (turn L) (turn K) :=
    Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp d hy hx
  refine ⟨K ∪ turn L, hK.union (turn_meas hL), ?_⟩
  rw [turn_union, turn_twice, union_comm (turn K) L]
  refine ⟨disjoint_union_left.mpr ⟨disjoint_union_right.mpr
    ⟨d, hd.mono sk (turn_mono sk)⟩, disjoint_union_right.mpr
    ⟨(hd.mono sl (turn_mono sl)).symm, d3⟩⟩, ?_, ?_⟩
  · rw [union_union_union_comm, union_comm (turn L) (turn K), ← turn_union, cov, hc]
  intro Y hy
  have hY : MeasurableSet Y := hy.elim (fun eq => eq.symm ▸ MeasurableSet.univ) (hm _)
  apply balanced_exchange hi hK hL hY d1 d2
  · exact bal Y (hy.imp_right (List.mem_append_left _))
  · apply bal
    rcases hy with rfl | hy
    · exact Or.inl turn_univ
    · exact Or.inr (List.mem_append_right _ (List.mem_map.mpr ⟨Y, hy, rfl⟩))

end Prognostics.Borel.Matching
