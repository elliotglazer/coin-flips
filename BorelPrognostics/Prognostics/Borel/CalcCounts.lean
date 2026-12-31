import Prognostics.Borel.Basic

/-!
# Sampling bits without replacement

For a finite collection of boards closed under swaps below n, all
with the same number of marked positions below n, conditioning on
a finite all-marked sample gives the usual finite-population correction.
The statement includes both possible choices of the marked bit.
-/

noncomputable section
open Set
open scoped Classical
namespace Prognostics.Borel.FiniteSample

def hit (T : Finset Board) (A : Event) : ℝ :=
  ∑ x ∈ T, if x ∈ A then (1 : ℝ) else 0

def ratio (T : Finset Board) (A : Event) : ℝ := hit T A / T.card

theorem hit_eq_card (T : Finset Board) (A : Event) :
    hit T A = ((T.filter (· ∈ A)).card : ℝ) :=
  Finset.sum_boole _ _

theorem ratio_eq_card (T : Finset Board) (A : Event) :
    ratio T A = ((T.filter (· ∈ A)).card : ℝ) / T.card := by
  rw [ratio, hit_eq_card]

theorem ratio_nonneg (T : Finset Board) (A : Event) : 0 ≤ ratio T A := by
  rw [ratio_eq_card]
  positivity

theorem ratio_univ {T : Finset Board} (hT : T.Nonempty) : ratio T Set.univ = 1 := by
  have hc : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hT).ne'
  simp [ratio_eq_card, hc]

theorem ratio_empty (T : Finset Board) : ratio T ∅ = 0 := by
  simp [ratio_eq_card]

theorem ratio_mono (T : Finset Board) {A B : Event} (h : A ⊆ B) :
    ratio T A ≤ ratio T B := by
  rw [ratio_eq_card, ratio_eq_card]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card ?_)) (by positivity)
  intro x hx
  exact Finset.mem_filter.mpr ((Finset.mem_filter.mp hx).imp_right (@h x))

theorem ratio_union_add_inter (T : Finset Board) (A B : Event) :
    ratio T (A ∪ B) + ratio T (A ∩ B) = ratio T A + ratio T B := by
  unfold ratio hit
  rw [← add_div, ← add_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine congrArg (· / (T.card : ℝ)) (Finset.sum_congr rfl ?_)
  intro x _
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [ha, hb]

theorem ratio_union (T : Finset Board) {A B : Event} (d : Disjoint A B) :
    ratio T (A ∪ B) = ratio T A + ratio T B := by
  simpa [Set.disjoint_iff_inter_eq_empty.mp d, ratio_empty] using ratio_union_add_inter T A B

theorem ratio_union_le (T : Finset Board) (A B : Event) :
    ratio T (A ∪ B) ≤ ratio T A + ratio T B := by
  rw [← ratio_union_add_inter]
  exact le_add_of_nonneg_right (ratio_nonneg ..)

theorem ratio_biUnion_le (T : Finset Board) (A : ℕ → Event) (n : ℕ) :
    ratio T (⋃ i ∈ Finset.range n, A i) ≤ ∑ i ∈ Finset.range n, ratio T (A i) := by
  induction n with
  | zero => simp [ratio_empty]
  | succ n ih =>
    have e : (⋃ i ∈ Finset.range (n+1), A i) = (⋃ i ∈ Finset.range n, A i) ∪ A n := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, hx⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
        · exact Or.inl ⟨i, hi, hx⟩
        · exact Or.inr hx
      · rintro (⟨i, hi, hx⟩ | hx)
        · exact ⟨i, by omega, hx⟩
        · exact ⟨n, by omega, hx⟩
    rw [e, Finset.sum_range_succ]
    exact (ratio_union_le ..).trans (add_le_add_left ih _)

def bits (b : Bool) (s : Finset ℕ) : Event := {y | ∀ i ∈ s, y i = b}

@[simp] theorem bits_empty (b : Bool) : bits b ∅ = Set.univ := by
  ext x
  simp [bits]

theorem mem_bits_insert {x : Board} {b : Bool} {i : ℕ} {s : Finset ℕ} :
    x ∈ bits b (insert i s) ↔ x i = b ∧ x ∈ bits b s := by
  simp [bits]

variable {T : Finset Board} {n i j : ℕ} {s : Finset ℕ} {q : ℝ}

private theorem hit_swap (b : Bool)
    (hij : ∀ x ∈ T, rho (Equiv.swap i j) x ∈ T) (hi : i ∉ s) (hj : j ∉ s) :
    hit T (bits b (insert i s)) = hit T (bits b (insert j s)) := by
  have inv (x : Board) : rho (Equiv.swap i j) (rho (Equiv.swap i j) x) = x := by
    funext k
    simp [rho]
  unfold hit
  refine Finset.sum_bij' (fun x _ => rho (Equiv.swap i j) x)
    (fun x _ => rho (Equiv.swap i j) x) hij hij (fun x _ => inv x) (fun x _ => inv x) ?_
  intro x _
  have fix (k : ℕ) (hk : k ∈ s) : rho (Equiv.swap i j) x k = x k := by
    have h₁ : k ≠ i := fun e => hi (e ▸ hk)
    have h₂ : k ≠ j := fun e => hj (e ▸ hk)
    exact congrArg x (Equiv.swap_apply_of_ne_of_ne h₁ h₂)
  have he : rho (Equiv.swap i j) x ∈ bits b s ↔ x ∈ bits b s :=
    forall_congr' fun k => forall_congr' fun hk => by rw [fix k hk]
  have hj' : rho (Equiv.swap i j) x j = x i := congrArg x (Equiv.swap_apply_right _ _)
  simp only [mem_bits_insert, he, hj']

private theorem hit_total (b : Bool) (s : Finset ℕ)
    (hc : ∀ y ∈ T, (∑ j ∈ Finset.range n, if y j = b then (1 : ℝ) else 0) = n * q) :
    ∑ j ∈ Finset.range n, hit T (bits b (insert j s)) = hit T (bits b s) * (n * q) := by
  unfold hit
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro y hy
  by_cases h : y ∈ bits b s
  · simpa only [mem_bits_insert, h, and_true, if_true, one_mul] using hc y hy
  · simp [mem_bits_insert, h]

/-- Sampling formula by double counting the position marked last. -/
theorem ratio_insert (b : Bool) (hT : T.Nonempty)
    (hswap : ∀ a < n, ∀ c < n, ∀ x ∈ T, rho (Equiv.swap a c) x ∈ T)
    (hc : ∀ y ∈ T, (∑ j ∈ Finset.range n, if y j = b then (1 : ℝ) else 0) = n * q)
    (hi : i < n) (hs : s ⊆ Finset.range n) (his : i ∉ s) :
    ratio T (bits b (insert i s)) =
      ((q - (s.card : ℝ) / n) * ratio T (bits b s)) / (1 - (s.card : ℝ) / n) := by
  have hc₁ : s.card < n := by
    rw [← Finset.card_range n]
    exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hs).mpr
      ⟨i, Finset.mem_range.mpr hi, his⟩)
  have he := hit_total b s hc
  rw [← Finset.sum_sdiff hs] at he
  have h₁ : ∑ j ∈ Finset.range n \ s, hit T (bits b (insert j s)) =
      ((n : ℝ) - s.card) * hit T (bits b (insert i s)) := by
    calc
      _ = ∑ _j ∈ Finset.range n \ s, hit T (bits b (insert i s)) := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        obtain ⟨hjn, hjs⟩ := Finset.mem_sdiff.mp hj
        exact hit_swap b (hswap j (Finset.mem_range.mp hjn) i hi) hjs his
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hs,
          Finset.card_range, Nat.cast_sub hc₁.le]
  have h₂ : ∑ j ∈ s, hit T (bits b (insert j s)) =
      (s.card : ℝ) * hit T (bits b s) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun j hj => by rw [Finset.insert_eq_of_mem hj]
  rw [h₁, h₂] at he
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hi)
  have hs' : (s.card : ℝ) < n := Nat.cast_lt.mpr hc₁
  have hp : (0 : ℝ) < T.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hT)
  have hd : 1 - (s.card : ℝ) / n ≠ 0 := (sub_pos.mpr ((div_lt_one hn).mpr hs')).ne'
  rw [eq_div_iff hd]
  unfold ratio
  field_simp
  linarith only [he]

end Prognostics.Borel.FiniteSample
