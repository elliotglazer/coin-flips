import Prognostics.Borel.CalcCounts
import Prognostics.Borel.LawHeads

/-!
# Extending finite moment convergence to all prefix events

The induction splits one coordinate into two cases. It operates on
intersections with an arbitrary all-heads event so that the tail case
can be evaluated by subtraction.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace Prognostics.Borel.FiniteSample

theorem ratio_diff (T : Finset Board) {A B : Event} (h : B ⊆ A) :
    ratio T (A \ B) = ratio T A - ratio T B := by
  apply eq_sub_iff_add_eq.mpr
  rw [← ratio_union T disjoint_sdiff_left]
  have e : (A \ B) ∪ B = A := by
    ext x
    simp only [mem_union, mem_diff]
    exact ⟨fun hx => hx.elim And.left (@h x), fun hx => by
      by_cases hb : x ∈ B
      · exact Or.inr hb
      · exact Or.inl ⟨hx, hb⟩⟩
  rw [e]

variable {T : ℕ → Finset Board} {p : Bias} {A B : Event}

private def Converges (T : ℕ → Finset Board) (p : Bias) (E : Event) : Prop :=
  MeasurableSet E ∧ Tendsto (fun m => ratio (T m) E) atTop (𝓝 ((bern p).real E))

private theorem Converges.union (ha : Converges T p A) (hb : Converges T p B)
    (d : Disjoint A B) : Converges T p (A ∪ B) := by
  refine ⟨ha.1.union hb.1, ?_⟩
  simp only [measureReal_union (μ := bern p) d hb.1, ratio_union _ d]
  exact ha.2.add hb.2

private theorem Converges.diff (ha : Converges T p A) (hb : Converges T p B)
    (h : B ⊆ A) : Converges T p (A \ B) := by
  refine ⟨ha.1.diff hb.1, ?_⟩
  simp only [measureReal_diff (μ := bern p) h hb.1, ratio_diff _ h]
  exact ha.2.sub hb.2

private theorem heads_insert {i : ℕ} {s : Finset ℕ} {x : Board} :
    x ∈ headsOn (insert i s) ↔ x i = true ∧ x ∈ headsOn s :=
  mem_bits_insert

private theorem support_step {i : ℕ} {s : Finset ℕ} (b : Bool)
    (h : Supported ((insert i s : Finset ℕ) : Set ℕ) A) :
    Supported (s : Set ℕ) ((fun x : Board => Function.update x i b) ⁻¹' A) := by
  intro x y hxy
  apply h (x := Function.update x i b) (y := Function.update y i b)
  intro j hj
  by_cases he : j = i
  · subst j; rw [Function.update_self, Function.update_self]
  · have hs : j ∈ s := (Finset.mem_insert.mp hj).resolve_left he
    simp [Function.update_of_ne he, hxy hs]

private theorem converges_inter (h : ∀ t, Converges T p (headsOn t))
    (s : Finset ℕ) (hA : Supported (s : Set ℕ) A) (t : Finset ℕ) :
    Converges T p (A ∩ headsOn t) := by
  induction s using Finset.induction_on generalizing A t with
  | empty =>
    by_cases he : A.Nonempty
    · obtain ⟨x, hx⟩ := he
      have e : A = Set.univ := eq_univ_of_forall fun y =>
        (hA (x := x) (y := y) (by simp)).mp hx
      simpa [e] using h t
    · simp [Converges, Set.not_nonempty_iff_eq_empty.mp he, ratio_empty]
  | @insert i s _ ih =>
    let E := fun b => (fun x : Board => Function.update x i b) ⁻¹' A
    have hE (b : Bool) : Supported (s : Set ℕ) (E b) := support_step b hA
    have h₀ := ih (hE false) t
    have h₁ := ih (hE false) (insert i t)
    have h₂ := ih (hE true) (insert i t)
    have hs : E false ∩ headsOn (insert i t) ⊆ E false ∩ headsOn t :=
      fun _ hx => ⟨hx.1, (heads_insert.mp hx.2).2⟩
    have hd : Disjoint ((E false ∩ headsOn t) \ (E false ∩ headsOn (insert i t)))
        (E true ∩ headsOn (insert i t)) :=
      disjoint_left.mpr fun _ hx hy => hx.2 ⟨hx.1.1, hy.2⟩
    have e : A ∩ headsOn t =
        ((E false ∩ headsOn t) \ (E false ∩ headsOn (insert i t))) ∪
        (E true ∩ headsOn (insert i t)) := by
      ext x
      have upd (b : Bool) (hb : x i = b) : Function.update x i b = x := by
        rw [← hb]
        exact Function.update_eq_self _ _
      cases hb : x i <;>
        simp only [E, mem_union, mem_diff, mem_inter_iff, mem_preimage, heads_insert,
          hb, upd _ hb] <;> grind
    rw [e]
    exact (h₀.diff h₁ hs).union h₂ hd

/-- For finite empirical samples, convergence on all-heads events
forces convergence on every event determined by a finite prefix. -/
theorem tendsto_prefix_of_heads
    (h : ∀ s, Tendsto (fun m => ratio (T m) (headsOn s)) atTop (𝓝 (p.val ^ s.card)))
    {E : Event} {k : ℕ} (hE : Supported (Set.Iio k) E) :
    Tendsto (fun m => ratio (T m) E) atTop (𝓝 (bern p E).toReal) := by
  have hh (s : Finset ℕ) : Converges T p (headsOn s) := by
    refine ⟨measurableSet_headsOn s, ?_⟩
    rw [Measure.real, bern_headsOn, ENNReal.toReal_ofReal (pow_nonneg p.property.1 _)]
    exact h s
  have he : Supported (Finset.range k : Set ℕ) E := by simpa using hE
  simpa [Measure.real] using (converges_inter hh _ he ∅).2

end Prognostics.Borel.FiniteSample
