import Prognostics.Borel.CalcTracks

/-!
# Automatic countable closure

We use two tracks, encoding the two natural-number witnesses (row index
and member of the countable union) as one natural number. If both tracks
hit, some track has a witness no later than every witness on the other.
Fixing the other track then gives a finite bound on the free witness.
This dispenses with disjointification and the choice of a Borel rank
function. All witness events below are countable Borel operations.
-/

noncomputable section
open Set Function
namespace Prognostics.Borel
namespace SectionOrder

private def early (U V : ℕ → Event) : Event :=
  ⋃ n, U n ∩ ((⋃ k, V k) \ (⋃ k ∈ Finset.range n, V k))

private theorem measurable_early {U V : ℕ → Event} (hU : ∀ n, MeasurableSet (U n))
    (hV : ∀ n, MeasurableSet (V n)) : MeasurableSet (early U V) :=
  MeasurableSet.iUnion fun n => (hU n).inter ((MeasurableSet.iUnion hV).diff
    ((Finset.range n).measurableSet_biUnion (fun k _ => hV k)))

private theorem early_cover (U V : ℕ → Event) :
    (⋃ k, U k) ∩ (⋃ k, V k) ⊆ early U V ∪ early V U := by
  classical
  rintro x ⟨hu, hv⟩
  have h : ∃ n, x ∈ U n ∨ x ∈ V n := by
    obtain ⟨n, hn⟩ := mem_iUnion.mp hu
    exact ⟨n, Or.inl hn⟩
  rcases Nat.find_spec h with h₀ | h₀
  · left
    refine mem_iUnion.mpr ⟨Nat.find h, h₀, hv, ?_⟩
    intro he
    obtain ⟨k, hk⟩ := mem_iUnion.mp he
    obtain ⟨hlt, hx⟩ := mem_iUnion.mp hk
    exact Nat.find_min h (Finset.mem_range.mp hlt) (Or.inr hx)
  · right
    refine mem_iUnion.mpr ⟨Nat.find h, h₀, hu, ?_⟩
    intro he
    obtain ⟨k, hk⟩ := mem_iUnion.mp he
    obtain ⟨hlt, hx⟩ := mem_iUnion.mp hk
    exact Nat.find_min h (Finset.mem_range.mp hlt) (Or.inl hx)

variable {ι : Type*}

private def witnessAt (enc : (ι × ℕ × ℕ) ↪ ℕ) (A : ℕ → Event) (i : ι) (n : ℕ) : Event :=
  rho (fun k => enc (i, (Nat.unpair n).1, k)) ⁻¹' A (Nat.unpair n).2

private theorem witnessAt_measurable (enc : (ι × ℕ × ℕ) ↪ ℕ) (A : ℕ → Event)
    (hA : ∀ k, MeasurableSet (A k)) (i : ι) (n : ℕ) : MeasurableSet (witnessAt enc A i n) :=
  (hA _).preimage (measurable_rho _)

private theorem trackHit_witnessAt (enc : (ι × ℕ × ℕ) ↪ ℕ) (A : ℕ → Event) (i : ι) :
    trackHit enc i (⋃ k, A k) = ⋃ n, witnessAt enc A i n := by
  ext x
  simp only [trackHit, witnessAt, mem_iUnion, mem_preimage]
  constructor
  · rintro ⟨m, k, h⟩
    exact ⟨Nat.pair m k, by simpa [Nat.unpair_pair] using h⟩
  · rintro ⟨n, h⟩
    exact ⟨(Nat.unpair n).1, (Nat.unpair n).2, h⟩

variable {r : Ranking} (hr : SectionOrder r)

include hr

theorem null_select (hs : Selection r) {t : ℕ → ℕ} (ht : Injective t)
    {A : Event} (hA : MeasurableSet A) (nA : Null r A) : Null r (rho t ⁻¹' A) :=
  hr.trans (hA.preimage (measurable_rho t)) hA MeasurableSet.empty (hs ht hA).2 nA

private theorem early_null (hs : Selection r) (enc : (ι × ℕ × ℕ) ↪ ℕ)
    (A : ℕ → Event) (hA : ∀ n, MeasurableSet (A n)) (nA : ∀ n, Null r (A n))
    {i j : ι} (hne : i ≠ j) :
    Null r (early (witnessAt enc A i) (witnessAt enc A j)) := by
  have hm := measurable_early (witnessAt_measurable enc A hA i)
    (witnessAt_measurable enc A hA j)
  refine hr.sections hs (trackCoord_injective enc i) hm MeasurableSet.empty ?_
  intro y
  have hmy := hm.preimage (measurable_splice (trackCoord enc i) y)
  have fixed (x : Board) (n : ℕ) :
      splice (trackCoord enc i) y x ∈ witnessAt enc A j n ↔ y ∈ witnessAt enc A j n := by
    simp only [witnessAt, mem_preimage, splice_track_other enc hne]
  by_cases hhit : ∃ k, y ∈ witnessAt enc A j k
  · obtain ⟨k, hk⟩ := hhit
    let U := fun n => rho (Nat.pair (Nat.unpair n).1) ⁻¹' A (Nat.unpair n).2
    have hu : ∀ n, MeasurableSet (U n) := fun n => (hA _).preimage (measurable_rho _)
    have nu (n : ℕ) : Null r (U n) := by
      refine hr.null_select hs ?_ (hA _) (nA _)
      intro a b e
      exact congrArg Prod.snd (Nat.pairEquiv.injective
        (show Nat.pairEquiv ((Nat.unpair n).1, a) = Nat.pairEquiv ((Nat.unpair n).1, b) from e))
    refine hr.null_mono hmy ((Finset.range (k+1)).measurableSet_biUnion (fun n _ => hu n)) ?_
      (hr.null_biUnion (Finset.range (k+1)) U (fun n _ => hu n) (fun n _ => nu n))
    intro x hx
    obtain ⟨n, hp⟩ := mem_iUnion.mp hx
    have hn : n ≤ k := by
      by_contra! hlt
      exact hp.2.2 (mem_iUnion.mpr ⟨k, mem_iUnion.mpr
        ⟨Finset.mem_range.mpr hlt, (fixed x k).mpr hk⟩⟩)
    refine mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩⟩
    have hv := hp.1
    simp only [witnessAt, mem_preimage, splice_track_self] at hv
    exact hv
  · refine hr.mono hmy MeasurableSet.empty ?_
    intro x hx
    obtain ⟨n, hp⟩ := mem_iUnion.mp hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hp.2.1
    exact (hhit ⟨k, (fixed x k).mp hk⟩).elim

/-- Automatic σ-closure for a section order with coordinate selection.
No continuity of the comparison relation is assumed. -/
theorem null_iUnion (hs : Selection r) (A : ℕ → Event)
    (hA : ∀ n, MeasurableSet (A n)) (nA : ∀ n, Null r (A n)) :
    Null r (⋃ n, A n) := by
  let enc : (Bool × ℕ × ℕ) ↪ ℕ := ⟨Encodable.encode, Encodable.encode_injective⟩
  have h := MeasurableSet.iUnion hA
  refine hr.trackHit_transfer hs enc h ?_
  have h₀ := witnessAt_measurable enc A hA false
  have h₁ := witnessAt_measurable enc A hA true
  have m₀ := measurable_early h₀ h₁
  have m₁ := measurable_early h₁ h₀
  refine hr.null_mono (MeasurableSet.iInter (fun i => measurableSet_trackHit enc i h))
    (m₀.union m₁) ?_ (hr.null_union m₀ m₁
      (hr.early_null hs enc A hA nA Bool.false_ne_true)
      (hr.early_null hs enc A hA nA Bool.false_ne_true.symm))
  intro x hx
  apply early_cover
  rw [← trackHit_witnessAt, ← trackHit_witnessAt]
  exact ⟨mem_iInter.mp hx false, mem_iInter.mp hx true⟩

/-- Closure under unions indexed by an arbitrary countable type. -/
theorem null_iUnion_countable [Countable ι] (hs : Selection r) (A : ι → Event)
    (hA : ∀ i, MeasurableSet (A i)) (nA : ∀ i, Null r (A i)) :
    Null r (⋃ i, A i) := by
  cases isEmpty_or_nonempty ι with
  | inl h => simpa [Null] using hr.refl (MeasurableSet.empty (α := Board))
  | inr h =>
    obtain ⟨f, hf⟩ := exists_surjective_nat ι
    have hu : (⋃ i, A i) = ⋃ n, A (f n) := by
      ext x
      simp only [mem_iUnion]
      exact ⟨fun ⟨i, hi⟩ => by
        obtain ⟨n, rfl⟩ := hf i
        exact ⟨n, hi⟩, fun ⟨n, hn⟩ => ⟨f n, hn⟩⟩
    rw [hu]
    exact hr.null_iUnion hs _ (fun n => hA (f n)) (fun n => nA (f n))

end SectionOrder
end Prognostics.Borel
