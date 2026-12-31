import Prognostics.Borel.CompressionPartial

/-! ## Borel allocation by increasing levels

The recursive construction works for any method of selecting a
simultaneous matching within each finite class.
-/
open MeasureTheory Set Function Classical
noncomputable section
namespace Prognostics.Borel.OrbitQuota

def LevelMatching : Prop :=
  ∀ (n : ℕ) {S T : Event}, MeasurableSet S → MeasurableSet T →
    (∀ x ∈ S, 2 * ((orbitLevel n x).filter (· ∈ S)).card ≤
      ((orbitLevel n x).filter (· ∈ T)).card) →
    ∃ f : Board × Bool → Board, Measurable f ∧ InjOn f (S ×ˢ univ) ∧
      ∀ x ∈ S, ∀ b, f (x,b) ∈ T ∧ f (x,b) ∈ orbitLevel n x

variable {A : Event}

theorem Partial.extend {q : OrbitQuota A} {n : ℕ} (a : q.Partial n)
    (hM : LevelMatching) (hA : MeasurableSet A) :
    ∃ a' : q.Partial (n+1), EqOn a'.f a.f (demands (q.served n)) := by
  let S := q.served (n+1) \ q.served n
  let T := A \ a.occupied
  have hS : MeasurableSet S :=
    (q.measurable_served hA _).diff (q.measurable_served hA _)
  have hT : MeasurableSet T := hA.diff (a.measurable_occupied hA)
  obtain ⟨g, mg, ig, tg⟩ := hM n hS hT (fun x _ => a.spare x)
  let D := demands (q.served n)
  let f := D.piecewise a.f g
  have mf : Measurable f := a.measurable.piecewise
    (measurable_demands (q.measurable_served hA _)) mg
  have old : EqOn f a.f D := fun z hz => by simp [f, hz]
  have new : ∀ z ∉ D, f z = g z := fun z hz => by simp [f, hz]
  have src : ∀ z ∈ demands (q.served (n+1)), z ∉ D → z ∈ demands S := by
    intro z hz hn
    exact ⟨⟨hz.1, fun h => hn ⟨h, trivial⟩⟩, trivial⟩
  have hi : InjOn f (demands (q.served (n+1))) := by
    intro z hz w hw he
    by_cases h : z ∈ D
    · rw [old h] at he
      by_cases k : w ∈ D
      · rw [old k] at he
        exact a.inj h k he
      · rw [new w k] at he
        exact ((tg w.1 (src w hw k).1 w.2).1.2 ⟨z, h, he⟩).elim
    · rw [new z h] at he
      by_cases k : w ∈ D
      · rw [old k] at he
        exact ((tg z.1 (src z hz h).1 z.2).1.2 ⟨w, k, he.symm⟩).elim
      · rw [new w k] at he
        exact ig (src z hz h) (src w hw k) he
  refine ⟨⟨f, mf, hi, ?_⟩, old⟩
  intro x hx b
  by_cases h : x ∈ q.served n
  · rw [old (show (x,b) ∈ D from ⟨h,trivial⟩)]
    exact ⟨(a.target x h b).1, orbitLevel_mono x (Nat.le_succ n) (a.target x h b).2⟩
  · rw [new (x,b) (fun h' => h h'.1)]
    exact ⟨(tg x ⟨hx,h⟩ b).1.1, orbitLevel_mono x (Nat.le_succ n) (tg x ⟨hx,h⟩ b).2⟩

def start (q : OrbitQuota A) : q.Partial 0 where
  f := Prod.fst
  measurable := measurable_fst
  inj := by simp [demands, q.served_zero]
  target := by simp [q.served_zero]

def chain (q : OrbitQuota A) (hM : LevelMatching) (hA : MeasurableSet A) :
    (n : ℕ) → q.Partial n
  | 0 => q.start
  | n+1 => ((chain q hM hA n).extend hM hA).choose

variable (q : OrbitQuota A) (hM : LevelMatching) (hA : MeasurableSet A)

theorem chain_step (n : ℕ) : EqOn (q.chain hM hA (n+1)).f
    (q.chain hM hA n).f (demands (q.served n)) :=
  ((q.chain hM hA n).extend hM hA).choose_spec

theorem chain_stable {m n : ℕ} (hm : m ≤ n) : EqOn (q.chain hM hA n).f
    (q.chain hM hA m).f (demands (q.served m)) := by
  intro z hz
  induction n, hm using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    have hn : z ∈ demands (q.served n) := ⟨q.served_mono h hz.1,trivial⟩
    exact (q.chain_step hM hA n hn).trans ih

include q hM hA in
theorem doubling :
    ∃ f : Board × Bool → Board, Measurable f ∧ InjOn f (demands A) ∧
      ∀ x ∈ A, ∀ b, f (x,b) ∈ A ∧ ∃ σ : OrbitPerm, f (x,b) = rho σ.val x := by
  let P (n : ℕ) (z : Board × Bool) := z.1 ∈ q.served n ∨ z.1 ∉ A
  have hm : ∀ n, MeasurableSet {z | P n z} := fun n =>
    ((q.measurable_served hA n).union hA.compl).preimage measurable_fst
  have hp : ∀ z, ∃ n, P n z := by
    intro z
    by_cases hz : z.1 ∈ A
    · obtain ⟨n, hn⟩ := q.served_cover hz
      exact ⟨n, Or.inl hn⟩
    · exact ⟨0, Or.inr hz⟩
  let N (z : Board × Bool) := Nat.find (hp z)
  let F (z : Board × Bool) := (q.chain hM hA (N z)).f z
  have hN : ∀ z ∈ demands A, z ∈ demands (q.served (N z)) := by
    intro z hz
    have h : P (N z) z := Nat.find_spec (hp z)
    exact ⟨h.resolve_right (not_not.mpr hz.1),trivial⟩
  have hmF : Measurable F :=
    Measurable.find (f := fun n => (q.chain hM hA n).f)
      (p := P) (fun n => (q.chain hM hA n).measurable) hm hp
  refine ⟨F, hmF, ?_, ?_⟩
  · intro z hz w hw he
    let n := max (N z) (N w)
    have hnz : N z ≤ n := le_max_left _ _
    have hnw : N w ≤ n := le_max_right _ _
    apply (q.chain hM hA n).inj
      (show z ∈ demands (q.served n) from ⟨q.served_mono hnz (hN z hz).1,trivial⟩)
      (show w ∈ demands (q.served n) from ⟨q.served_mono hnw (hN w hw).1,trivial⟩)
    exact (q.chain_stable hM hA hnz (hN z hz)).trans
      (he.trans (q.chain_stable hM hA hnw (hN w hw)).symm)
  · intro x hx b
    have h := (q.chain hM hA (N (x,b))).target x (hN (x,b) ⟨hx,trivial⟩).1 b
    exact ⟨h.1, mem_orbitLevel_orbit h.2⟩

end Prognostics.Borel.OrbitQuota
