import Prognostics.Borel.CalcSigma
import Prognostics.Borel.NullSupport

/-!
# Comparisons on a proper coordinate support

Even before full selection has been established, every comparison lifts
to a co-infinite copy. For Borel events on a common support with infinite
complement this already gives invariance under injections and countable
closure of nullity. Weak independence also passes to every such copy.
-/

noncomputable section
open Set Function
namespace Prognostics.Borel

/-- A Borel event omitting infinitely many places factors through some
co-infinite coordinate enumeration, even if the given support is finite. -/
theorem Supported.coinfinite_factor {A : Event} {s : Set ℕ}
    (hs : Supported s A) (hc : sᶜ.Infinite) (hA : MeasurableSet A) :
    ∃ j : ℕ → ℕ, Injective j ∧ (range j)ᶜ.Infinite ∧
      ∃ E : Event, MeasurableSet E ∧ A = rho j ⁻¹' E := by
  obtain ⟨t, ht, _, ht'⟩ := NullSupport.room hc
  have hu : (s ∪ range t).Infinite :=
    (infinite_range_of_injective ht).mono subset_union_right
  let j := Nat.nth (fun i => i ∈ s ∪ range t)
  have hj : Injective j := Nat.nth_injective hu
  have he : range j = s ∪ range t := Nat.range_nth_of_infinite hu
  have ha : Supported (range j) A := by
    rw [he]
    exact fun _ _ h => hs (h.mono subset_union_left)
  exact ⟨j, hj, he.symm ▸ ht', ha.factor hj hA⟩

private theorem coinfinite_comp {j t : ℕ → ℕ} (ht : Injective t)
    (hc : (range j)ᶜ.Infinite) : (range (t ∘ j))ᶜ.Infinite := by
  apply (hc.image ht.injOn).mono
  rintro _ ⟨i, hi, rfl⟩ ⟨k, hk⟩
  exact hi ⟨k, ht hk⟩

private theorem splice_preimage {j : ℕ → ℕ} (hj : Injective j) (y : Board) (A : Event) :
    splice j y ⁻¹' (rho j ⁻¹' A) = A := by
  ext x
  have h : rho j (splice j y x) = x := funext (splice_apply hj y x)
  rw [mem_preimage, mem_preimage, h]

namespace SectionOrder
variable {r : Ranking} (hr : SectionOrder r) {A B : Event} {j k t : ℕ → ℕ} {s : Set ℕ}

include hr

/-- Every comparison lifts to any co-infinite copy by taking sections. -/
theorem lift_comparison (hj : Injective j) (hc : (range j)ᶜ.Infinite)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (h : r A B) : copyOrder r j A B := by
  refine hr.sections_coinfinite hj hc (hA.preimage (measurable_rho j))
    (hB.preimage (measurable_rho j)) ?_
  intro y
  rw [splice_preimage hj, splice_preimage hj]
  exact h

/-- Comparisons between lifts do not depend on the co-infinite copy used. -/
theorem copy_iff_copy (hj : Injective j) (hc : (range j)ᶜ.Infinite)
    (hk : Injective k) (hd : (range k)ᶜ.Infinite)
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    copyOrder r j A B ↔ copyOrder r k A B := by
  have ea := hr.tied_lifts hj hc hk hd hA
  have eb := hr.tied_lifts hj hc hk hd hB
  have aj := hA.preimage (measurable_rho j)
  have ak := hA.preimage (measurable_rho k)
  have bj := hB.preimage (measurable_rho j)
  have bk := hB.preimage (measurable_rho k)
  exact ⟨fun h => hr.trans ak aj bk ea.2 (hr.trans aj bj bk h eb.1),
    fun h => hr.trans aj ak bj ea.1 (hr.trans ak bk bj h eb.2)⟩

theorem selection_comparison (hs : Selection r) (ht : Injective t)
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    r A B ↔ r (rho t ⁻¹' A) (rho t ⁻¹' B) := by
  have ha := hA.preimage (measurable_rho t)
  have hb := hB.preimage (measurable_rho t)
  exact ⟨fun h => hr.trans ha hA hb (hs ht hA).2 (hr.trans hA hB hb h (hs ht hB).1),
    fun h => hr.trans hA ha hB (hs ht hA).1 (hr.trans ha hb hB h (hs ht hB).2)⟩

/-- To prove full invariance it suffices to reflect comparisons along a
single injection with co-infinite range. -/
theorem selection_iff_reflect_copy (hj : Injective j) (hc : (range j)ᶜ.Infinite) :
    Selection r ↔ ∀ {E F : Event}, MeasurableSet E → MeasurableSet F →
      copyOrder r j E F → r E F := by
  constructor
  · exact fun hs _ _ hE hF => (hr.selection_comparison hs hj hE hF).mpr
  · intro href t ht A hA
    have h := hr.copy_selection hj hc ht hA
    have ha := hA.preimage (measurable_rho t)
    exact ⟨href hA ha h.1, href ha hA h.2⟩

/-- On a support with infinite complement selection already follows from
coordinate permutations. -/
theorem selection_supported (ht : Injective t) (hc : sᶜ.Infinite)
    (hs : Supported s A) (hA : MeasurableSet A) : Tied r A (rho t ⁻¹' A) := by
  obtain ⟨j, hj, hjc, E, hE, rfl⟩ := hs.coinfinite_factor hc hA
  exact hr.tied_lifts hj hjc (ht.comp hj) (coinfinite_comp ht hjc) hE

/-- Local countable closure before full spreadability: no common support
restriction is imposed on the separate events beyond that on their union. -/
theorem null_iUnion_supported {ι : Type*} [Countable ι] (E : ι → Event)
    (hE : ∀ i, MeasurableSet (E i)) (nE : ∀ i, Null r (E i))
    (hc : sᶜ.Infinite) (hs : Supported s (⋃ i, E i)) : Null r (⋃ i, E i) := by
  let j := fun n : ℕ => 2 * n
  have hj : Injective j := evenCoord_injective
  have hjc : (range j)ᶜ.Infinite := evenCoord_coinfinite
  have he := MeasurableSet.iUnion hE
  have h := (hr.copy hj hjc).null_iUnion_countable (hr.copy_selection hj hjc) E hE
    (fun i => hr.lift_comparison hj hjc (hE i) MeasurableSet.empty (nE i))
  exact hr.trans he (he.preimage (measurable_rho j)) MeasurableSet.empty
    (hr.selection_supported hj hc hs he).1 h

/-- More generally, a null cover of any event by countably many Borel
sets suffices whenever the event itself omits infinitely many coordinates. -/
theorem null_of_countable_cover_supported {ι : Type*} [Countable ι] (E : ι → Event)
    (hE : ∀ i, MeasurableSet (E i)) (nE : ∀ i, Null r (E i))
    (hA : MeasurableSet A) (hsub : A ⊆ ⋃ i, E i)
    (hc : sᶜ.Infinite) (hs : Supported s A) : Null r A := by
  have hu : (⋃ i, A ∩ E i) = A := by
    ext x
    simp only [mem_iUnion, mem_inter_iff]
    exact ⟨fun ⟨_, ha, _⟩ => ha, fun ha => by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hsub ha)
      exact ⟨i, ha, hi⟩⟩
  have h := hr.null_iUnion_supported (fun i => A ∩ E i) (fun i => hA.inter (hE i))
    (fun i => hr.null_mono (hA.inter (hE i)) (hE i) inter_subset_right (nE i))
    hc (by rwa [hu])
  rwa [hu] at h

/-- Weak independence extends from the prescribed halves to any two
disjoint supports with infinite complements. To apply (P6) we move the
first support into the evens and the second into the odds. -/
theorem weakIndependence_supported (hw : WeakIndependence r)
    {u : Set ℕ} (hs : sᶜ.Infinite) (hu : uᶜ.Infinite) (hd : Disjoint s u)
    (sa : Supported s A) (sb : Supported u B)
    (ha : MeasurableSet A) (hb : MeasurableSet B) (hn : Null r (A ∩ B)) :
    Null r A ∨ Null r B := by
  classical
  let q (n : ℕ) := if n ∈ u then 2*n+1 else 2*n
  let q' (n : ℕ) := if n ∈ u then 2*n else 2*n+1
  have hq : Injective q := by
    intro i j h
    unfold q at h
    split_ifs at h <;> omega
  have hq' : Injective q' := by
    intro i j h
    unfold q' at h
    split_ifs at h <;> omega
  have hqc : (range q)ᶜ.Infinite := by
    apply (infinite_range_of_injective hq').mono
    rintro _ ⟨i, rfl⟩ ⟨j, eq⟩
    unfold q q' at eq
    split_ifs at eq <;> first | omega | grind
  have eq : rho q ⁻¹' (A ∩ B) = even ⁻¹' A ∩ odd ⁻¹' B := by
    ext x
    refine and_congr (sa (x := rho q x) (y := even x) ?_)
      (sb (x := rho q x) (y := odd x) ?_)
    · intro i hi
      exact congrArg x (if_neg (disjoint_left.mp hd hi))
    · intro i hi
      exact congrArg x (if_pos hi)
  have n : Null r (rho q ⁻¹' (A ∩ B)) :=
    hr.lift_comparison hq hqc (ha.inter hb) MeasurableSet.empty hn
  rw [eq] at n
  have ho : Injective (fun i : ℕ => 2*i+1) := by
    intro i j h
    dsimp at h
    omega
  rcases hw ha hb n with na | nb
  · exact Or.inl (hr.trans ha (ha.preimage measurable_even) MeasurableSet.empty
      (hr.selection_supported evenCoord_injective hs sa ha).1 na)
  · exact Or.inr (hr.trans hb (hb.preimage measurable_odd) MeasurableSet.empty
      (hr.selection_supported ho hu sb hb).1 nb)

theorem weakIndependence_copy (hw : WeakIndependence r) (hj : Injective j) :
    WeakIndependence (copyOrder r j) := by
  intro E F hE hF hn
  let e (n : ℕ) := j (2*n)
  let o (n : ℕ) := j (2*n+1)
  have he : Injective e := hj.comp evenCoord_injective
  have ho : Injective o := hj.comp NullSupport.od_inj
  have hd : Disjoint (range e) (range o) := by
    apply disjoint_left.mpr
    rintro _ ⟨n, rfl⟩ ⟨m, eq⟩
    have h : 2*m+1 = 2*n := hj eq
    omega
  have hc : (range e)ᶜ.Infinite :=
    (infinite_range_of_injective ho).mono (fun _ hx he' => disjoint_left.mp hd he' hx)
  have hc' : (range o)ᶜ.Infinite :=
    (infinite_range_of_injective he).mono (fun _ hx => disjoint_left.mp hd hx)
  exact hr.weakIndependence_supported hw hc hc' hd (supported_rho e E) (supported_rho o F)
    (hE.preimage (measurable_rho e)) (hF.preimage (measurable_rho o)) hn

end SectionOrder

/-- Passing to a co-infinite copy preserves all six prognostic axioms. -/
theorem Prognostic.copy {r : Ranking} (hr : Prognostic r) {j : ℕ → ℕ}
    (hj : Injective j) (hc : (range j)ᶜ.Infinite) : Prognostic (copyOrder r j) :=
  ⟨hr.toSectionOrder.copy hj hc, hr.nontrivial, hr.toSectionOrder.weakIndependence_copy hr.wi hj⟩

end Prognostics.Borel
