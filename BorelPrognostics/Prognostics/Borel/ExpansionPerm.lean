import Mathlib.SetTheory.Cardinal.SchroederBernstein
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Equiv.Sum

/-! # Disjoint sets controlling the largest coordinate in Walsh supports -/
open Function
noncomputable section
namespace Prognostics.Borel.Expansion

def slot (i n : ℕ) : ℕ := 2 * Nat.pair n i + 1

theorem slot_lt (i n : ℕ) : n < slot i n := by
  unfold slot
  have := Nat.left_le_pair n i
  omega

theorem slot_inj {i j m n : ℕ} (h : slot i m = slot j n) :
    m = n ∧ i = j := by
  unfold slot at h
  exact Nat.pair_eq_pair.mp (by omega)

def cone (i : ℕ) : Set ℕ := Set.range (slot i)

theorem cone_unique {i j n : ℕ} (hi : n ∈ cone i) (hj : n ∈ cone j) : i = j := by
  obtain ⟨m, rfl⟩ := hi
  obtain ⟨k, hk⟩ := hj
  exact (slot_inj hk).2.symm

theorem even_outside (i n : ℕ) : 2*n ∉ cone i := by
  rintro ⟨k,hk⟩
  unfold slot at hk
  omega

theorem exists_match (i : ℕ) :
    ∃ e : {n : ℕ // n ∉ cone i} ≃ {n : ℕ // n ∈ cone i}, ∀ n, n.val < (e n).val := by
  classical
  let f : {n : ℕ // n ∉ cone i} → cone i :=
    fun n => ⟨slot i n.val, n.val, rfl⟩
  have hf : Injective f := by
    intro x y h
    exact Subtype.ext (slot_inj (congrArg Subtype.val h)).1
  let g : cone i → {n : ℕ // n ∉ cone i} :=
    fun n => ⟨2 * (Nat.unpair (n.val / 2)).1, even_outside _ _⟩
  have he (m : ℕ) : (g ⟨slot i m, m, rfl⟩).val = 2 * m := by
    have hd : slot i m / 2 = Nat.pair m i := by unfold slot; omega
    simp only [g, hd, Nat.unpair_pair]
  have hg : Injective g := by
    rintro ⟨_, m, rfl⟩ ⟨_, n, rfl⟩ h
    have heq := congrArg Subtype.val h
    rw [he, he] at heq
    have hmn : m = n := by omega
    subst n
    rfl
  have hdown : ∀ b : cone i, (g b).val < b.val := by
    rintro ⟨_, m, rfl⟩
    rw [he]
    change 2*m < slot i m
    unfold slot
    have := Nat.left_le_pair m i
    omega
  obtain ⟨h,hb,hr⟩ := Embedding.schroeder_bernstein_of_rel hf hg
    (fun a b => a.val < b.val) (fun a => slot_lt i a.val) hdown
  exact ⟨Equiv.ofBijective h hb, hr⟩

def Good (i : ℕ) (π : Equiv.Perm ℕ) : Prop :=
  (∀ n, n ∈ cone i → π n < n) ∧
  (∀ n, n ∉ cone i → n < π n ∧ π n ∈ cone i)

theorem exists_perm (i : ℕ) : ∃ π : Equiv.Perm ℕ, Good i π := by
  classical
  obtain ⟨e, he⟩ := exists_match i
  let t (n : ℕ) := if h : n ∈ cone i then (e.symm ⟨n,h⟩).val else (e ⟨n,h⟩).val
  have ht (a : cone i) : t a.val = (e.symm a).val := dif_pos a.property
  have hu (b : {n : ℕ // n ∉ cone i}) : t b.val = (e b).val := dif_neg b.property
  have hinv : Involutive t := by
    intro n
    by_cases hn : n ∈ cone i
    · change t (t (⟨n,hn⟩ : cone i).val) = n
      rw [ht, hu, e.apply_symm_apply]
    · change t (t (⟨n,hn⟩ : {m : ℕ // m ∉ cone i}).val) = n
      rw [hu, ht, e.symm_apply_apply]
  refine ⟨⟨t,t,hinv,hinv⟩, ?_, ?_⟩
  · intro n hn
    change t (⟨n,hn⟩ : cone i).val < n
    rw [ht]
    simpa only [e.apply_symm_apply] using he (e.symm ⟨n,hn⟩)
  · intro n hn
    change n < t n ∧ t n ∈ cone i
    rw [hu ⟨n,hn⟩]
    exact ⟨he ⟨n,hn⟩, (e ⟨n,hn⟩).property⟩

def perm (i : ℕ) : Equiv.Perm ℕ := (exists_perm i).choose

def Hits (i : ℕ) (s : Finset ℕ) : Prop :=
  ∃ n ∈ s, n ∈ cone i ∧ ∀ m ∈ s, m ≤ n

theorem hits_unique {i j : ℕ} {s : Finset ℕ} (hi : Hits i s) (hj : Hits j s) : i = j := by
  obtain ⟨a, ha, hai, ham⟩ := hi
  obtain ⟨b, hb, hbj, hbm⟩ := hj
  have hab := le_antisymm (hbm _ ha) (ham _ hb)
  exact cone_unique hai (hab.symm ▸ hbj)

def moved (i : ℕ) (s : Finset ℕ) := s.map (perm i).toEmbedding

theorem moved_injective (i : ℕ) : Injective (moved i) :=
  Finset.map_injective _

theorem hit_or_moved (i : ℕ) (s : Finset ℕ) (hs : s.Nonempty) :
    Hits i s ∨ Hits i (moved i s) := by
  classical
  let n := s.max' hs
  have hn : n ∈ s := s.max'_mem hs
  have hmax : ∀ m ∈ s, m ≤ n := fun m hm => s.le_max' m hm
  by_cases h : n ∈ cone i
  · exact Or.inl ⟨n,hn,h,hmax⟩
  have H : Good i (perm i) := (exists_perm i).choose_spec
  have ha : perm i n ∈ moved i s := Finset.mem_map.mpr ⟨n,hn,rfl⟩
  let t := moved i s
  have hne : t.Nonempty := ⟨_,ha⟩
  let k := t.max' hne
  have hk : k ∈ t := t.max'_mem hne
  have hklarge : perm i n ≤ k := t.le_max' _ ha
  refine Or.inr ⟨k,hk,?_,fun m hm => t.le_max' m hm⟩
  obtain ⟨m,hm,hk'⟩ := Finset.mem_map.mp hk
  change perm i m = k at hk'
  rw [← hk']
  by_cases hmi : m ∈ cone i
  · exact False.elim ((lt_irrefl n) (lt_of_lt_of_le (H.2 _ h).1
      (hklarge.trans (hk'.symm.le.trans ((H.1 m hmi).le.trans (hmax m hm))))))
  · exact (H.2 m hmi).2

end Prognostics.Borel.Expansion
