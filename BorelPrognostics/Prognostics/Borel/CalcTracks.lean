import Prognostics.Borel.CalcCopy

/-!
# Row events on arbitrary disjoint tracks

The index embedding need not cover the board. Selection lets us compare
the event of a hit on a single track with a hit anywhere in a finite
nonempty family. The loss on intersecting these events is null by
cancellation and the finite ideal calculus.
-/

noncomputable section
open Set Function
namespace Prognostics.Borel

variable {ι : Type*}

/-- Coordinates of a whole track, flattened by Cantor pairing. -/
def trackCoord (enc : (ι × ℕ × ℕ) ↪ ℕ) (i : ι) (n : ℕ) : ℕ :=
  enc (i, Nat.unpair n)

theorem trackCoord_injective (enc : (ι × ℕ × ℕ) ↪ ℕ) (i : ι) :
    Injective (trackCoord enc i) := by
  intro a b h
  have eq : Nat.unpair a = Nat.unpair b := congrArg Prod.snd (enc.injective h)
  exact Nat.pairEquiv.symm.injective eq

theorem trackCoord_pair (enc : (ι × ℕ × ℕ) ↪ ℕ) (i : ι) (m n : ℕ) :
    trackCoord enc i (Nat.pair m n) = enc (i, m, n) := by
  simp [trackCoord, Nat.unpair_pair]

theorem splice_track_self (enc : (ι × ℕ × ℕ) ↪ ℕ) (i : ι) (x y : Board) (m : ℕ) :
    rho (fun n => enc (i,m,n)) (splice (trackCoord enc i) y x) = rho (Nat.pair m) x := by
  funext n
  change splice (trackCoord enc i) y x (enc (i,m,n)) = x (Nat.pair m n)
  rw [← trackCoord_pair, splice_apply (trackCoord_injective enc i)]

theorem splice_track_other (enc : (ι × ℕ × ℕ) ↪ ℕ) {i j : ι} (hne : i ≠ j)
    (x y : Board) (m : ℕ) :
    rho (fun n => enc (j,m,n)) (splice (trackCoord enc i) y x) =
      rho (fun n => enc (j,m,n)) y := by
  funext n
  apply splice_out
  rintro ⟨k, hk⟩
  exact hne (congrArg Prod.fst (enc.injective hk))

/-- At least one row of track i belongs to A. -/
def trackHit (enc : (ι × ℕ × ℕ) ↪ ℕ) (i : ι) (A : Event) : Event :=
  ⋃ m : ℕ, rho (fun n => enc (i,m,n)) ⁻¹' A

theorem measurableSet_trackHit (enc : (ι × ℕ × ℕ) ↪ ℕ) (i : ι)
    {A : Event} (hA : MeasurableSet A) : MeasurableSet (trackHit enc i A) :=
  MeasurableSet.iUnion fun _ => hA.preimage (measurable_rho _)

/-- A hit in the canonical enumeration of all rows of the board. -/
def rowHit (A : Event) : Event := ⋃ m : ℕ, rho (Nat.pair m) ⁻¹' A

theorem measurableSet_rowHit {A : Event} (hA : MeasurableSet A) : MeasurableSet (rowHit A) :=
  MeasurableSet.iUnion fun _ => hA.preimage (measurable_rho _)

theorem trackHit_eq (enc : (ι × ℕ × ℕ) ↪ ℕ) (i : ι) (A : Event) :
    trackHit enc i A = rho (trackCoord enc i) ⁻¹' rowHit A := by
  ext x
  simp only [trackHit, rowHit, mem_preimage, mem_iUnion]
  apply exists_congr
  intro m
  have h : rho (Nat.pair m) (rho (trackCoord enc i) x) =
      rho (fun n => enc (i, m, n)) x := by
    funext n
    exact congrArg x (trackCoord_pair enc i m n)
  rw [h]

namespace SectionOrder
variable {r : Ranking} (hr : SectionOrder r) {A : Event}

include hr in
theorem null_iUnion_finite [Finite ι] (A : ι → Event) (hA : ∀ i, MeasurableSet (A i))
    (nA : ∀ i, Null r (A i)) : Null r (⋃ i, A i) := by
  letI := Fintype.ofFinite ι
  simpa using hr.null_biUnion Finset.univ A (fun i _ => hA i) (fun i _ => nA i)

variable [Finite ι] [Nonempty ι]

private theorem select_all_tracks (hs : Selection r) (enc : (ι × ℕ × ℕ) ↪ ℕ)
    (hA : MeasurableSet A) : Tied r (rowHit A) (⋃ i, trackHit enc i A) := by
  classical
  letI := Encodable.ofCountable ι
  letI := Denumerable.ofEncodableOfInfinite (ι × ℕ)
  let e : ℕ ≃ (ι × ℕ) := (Denumerable.eqv (ι × ℕ)).symm
  let q (n : ℕ) : ℕ :=
    enc ((e (Nat.unpair n).1).1, (e (Nat.unpair n).1).2, (Nat.unpair n).2)
  have hq : Injective q := by
    intro m n eq
    have hp := enc.injective eq
    have h₁ : e (Nat.unpair m).1 = e (Nat.unpair n).1 :=
      Prod.ext (congrArg (fun z : ι × ℕ × ℕ => z.1) hp) (congrArg (fun a => a.2.1) hp)
    exact Nat.pairEquiv.symm.injective
      (Prod.ext (e.injective h₁) (congrArg (fun a => a.2.2) hp))
  have he (x : Board) (m : ℕ) :
      rho (Nat.pair m) (rho q x) = rho (fun n => enc ((e m).1, (e m).2, n)) x := by
    funext n
    simp [rho, q, Nat.unpair_pair]
  have hh : rho q ⁻¹' rowHit A = ⋃ i, trackHit enc i A := by
    ext x
    simp only [rowHit, trackHit, mem_preimage, mem_iUnion, he]
    constructor
    · rintro ⟨m, hm⟩
      exact ⟨(e m).1, (e m).2, hm⟩
    · rintro ⟨i, m, hm⟩
      exact ⟨e.symm (i,m), by simpa using hm⟩
  rw [← hh]
  exact hs hq (measurableSet_rowHit hA)

include hr

/-- Hitting the union of the tracks while missing a chosen one is null. -/
theorem trackHit_miss (hs : Selection r) (enc : (ι × ℕ × ℕ) ↪ ℕ)
    (hA : MeasurableSet A) (i : ι) :
    Null r ((⋃ j, trackHit enc j A) \ trackHit enc i A) := by
  have hm := MeasurableSet.iUnion fun j => measurableSet_trackHit enc j hA
  have hi := measurableSet_trackHit enc i hA
  refine hr.null_sdiff hm hi (subset_iUnion (fun j => trackHit enc j A) i) ?_
  refine hr.trans hm (measurableSet_rowHit hA) hi (select_all_tracks hs enc hA).2 ?_
  rw [trackHit_eq]
  exact (hs (trackCoord_injective enc i) (measurableSet_rowHit hA)).1

theorem trackHit_sdiff (hs : Selection r) (enc : (ι × ℕ × ℕ) ↪ ℕ)
    (hA : MeasurableSet A) (i j : ι) :
    Null r (trackHit enc i A \ trackHit enc j A) := by
  have hm := MeasurableSet.iUnion fun k => measurableSet_trackHit enc k hA
  have hi := measurableSet_trackHit enc i hA
  have hj := measurableSet_trackHit enc j hA
  exact hr.null_mono (hi.diff hj) (hm.diff hj)
    (fun _ hx => ⟨mem_iUnion.mpr ⟨i, hx.1⟩, hx.2⟩) (hr.trackHit_miss hs enc hA j)

/-- It suffices to prove that hits on every track simultaneously are null. -/
theorem trackHit_transfer (hs : Selection r) (enc : (ι × ℕ × ℕ) ↪ ℕ)
    (hA : MeasurableSet A) (hn : Null r (⋂ i, trackHit enc i A)) : Null r A := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hi := measurableSet_trackHit enc i hA
  have hg := MeasurableSet.iInter fun j => measurableSet_trackHit enc j hA
  have hd := fun j => hi.diff (measurableSet_trackHit enc j hA)
  have nd := hr.null_iUnion_finite _ hd (hr.trackHit_sdiff hs enc hA i)
  have ni : Null r (trackHit enc i A) := by
    refine hr.null_mono hi (hg.union (MeasurableSet.iUnion hd)) ?_
      (hr.null_union hg (MeasurableSet.iUnion hd) hn nd)
    intro x hx
    by_cases hall : ∀ j, x ∈ trackHit enc j A
    · exact Or.inl (mem_iInter.mpr hall)
    · obtain ⟨j, hj⟩ := not_forall.mp hall
      exact Or.inr (mem_iUnion.mpr ⟨j, hx, hj⟩)
  have inj : Injective (fun n : ℕ => enc (i,0,n)) := by
    intro a b h
    exact congrArg (fun z => z.2.2) (enc.injective h)
  have h0 := hA.preimage (measurable_rho (fun n => enc (i,0,n)))
  exact hr.trans hA h0 MeasurableSet.empty (hs inj hA).1
    (hr.null_mono h0 hi (fun _ hx => mem_iUnion.mpr ⟨0, hx⟩) ni)

end SectionOrder
end Prognostics.Borel
