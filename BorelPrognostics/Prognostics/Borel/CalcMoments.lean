import Prognostics.Borel.CalcFiniteLimit
import Prognostics.Borel.Frequency
import Prognostics.Borel.NullOrbit

/-!
# Empirical moments on finite permutation orbits

Every board in a finite orbit has the same number of ones in the prefix.
The finite-sample recurrence therefore computes all marked-bit moments.
Limits along any subsequence of empirical biases require no hypothesis on
the board and include both endpoint biases.
-/

noncomputable section
open Set Filter
open scoped Topology Classical
namespace Prognostics.Borel.NullOrbit

private theorem ratio_eq_density (n : ℕ) (x : Board) (E : Event) :
    FiniteSample.ratio (orbit n x) E = density n x E :=
  FiniteSample.ratio_eq_card _ _

theorem density_nonneg (n : ℕ) (x : Board) (E : Event) : 0 ≤ density n x E := by
  rw [← ratio_eq_density]
  exact FiniteSample.ratio_nonneg ..

theorem density_mono (n : ℕ) (x : Board) {A B : Event} (h : A ⊆ B) :
    density n x A ≤ density n x B := by
  rw [← ratio_eq_density, ← ratio_eq_density]
  exact FiniteSample.ratio_mono _ h

theorem density_univ (n : ℕ) (x : Board) : density n x Set.univ = 1 := by
  rw [← ratio_eq_density]
  exact FiniteSample.ratio_univ ⟨x, self_mem n x⟩

theorem density_union_add_inter (n : ℕ) (x : Board) (A B : Event) :
    density n x (A ∪ B) + density n x (A ∩ B) = density n x A + density n x B := by
  simp only [← ratio_eq_density]
  exact FiniteSample.ratio_union_add_inter ..

theorem density_union_le (n : ℕ) (x : Board) (A B : Event) :
    density n x (A ∪ B) ≤ density n x A + density n x B := by
  simp only [← ratio_eq_density]
  exact FiniteSample.ratio_union_le ..

theorem density_biUnion_le (n : ℕ) (x : Board) (A : ℕ → Event) (j : ℕ) :
    density n x (⋃ i ∈ Finset.range j, A i) ≤
      ∑ i ∈ Finset.range j, density n x (A i) := by
  simp only [← ratio_eq_density]
  exact FiniteSample.ratio_biUnion_le ..

private theorem bit_total {n : ℕ} (hn : 0 < n) {x y : Board} (hy : y ∈ orbit n x)
    (b : Bool) :
    (∑ i ∈ Finset.range n, if y i = b then (1 : ℝ) else 0) =
      n * (if b then frequency x n else 1 - frequency x n) := by
  obtain ⟨σ, hσ, rfl⟩ := mem_orbit.mp hy
  have h : {i | σ.val i ≠ i} ⊆ (Finset.range n : Set ℕ) := by
    intro i hi
    exact Finset.mem_range.mpr (lt_of_not_ge (fun hn' => hi (hσ i hn')))
  rw [show (∑ i ∈ Finset.range n, if rho σ.val x i = b then (1 : ℝ) else 0) =
    ∑ i ∈ Finset.range n, if x i = b then (1 : ℝ) else 0 from
      σ.val.sum_comp _ (fun i => if x i = b then (1 : ℝ) else 0) h]
  have e : (n : ℝ) * frequency x n = ∑ i ∈ Finset.range n, headValue (x i) := by
    unfold frequency
    field_simp
  cases b with
  | true => simpa [headValue] using e.symm
  | false =>
    have he (i : ℕ) : (if x i = false then (1 : ℝ) else 0) = 1 - headValue (x i) := by
      cases x i <;> simp [headValue]
    simp only [he, Bool.false_eq_true, if_false, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, mul_sub, e]

theorem density_bits_insert {n i : ℕ} {s : Finset ℕ} (x : Board) (b : Bool)
    (hi : i < n) (hs : s ⊆ Finset.range n) (h : i ∉ s) :
    density n x (FiniteSample.bits b (insert i s)) =
      (((if b then frequency x n else 1 - frequency x n) - (s.card : ℝ) / n) *
        density n x (FiniteSample.bits b s)) / (1 - (s.card : ℝ) / n) := by
  rw [← ratio_eq_density, ← ratio_eq_density]
  exact FiniteSample.ratio_insert b ⟨x, self_mem n x⟩
    (fun _ ha _ hc _ hy => swap_mem ha hc hy)
    (fun _ hy => bit_total (Nat.zero_lt_of_lt hi) hy b) hi hs h

theorem density_heads_insert {n i : ℕ} {s : Finset ℕ} (x : Board)
    (hi : i < n) (hs : s ⊆ Finset.range n) (h : i ∉ s) :
    density n x (headsOn (insert i s)) =
      ((frequency x n - (s.card : ℝ) / n) * density n x (headsOn s)) /
        (1 - (s.card : ℝ) / n) :=
  density_bits_insert x true hi hs h

theorem density_bit {n i : ℕ} (x : Board) (b : Bool) (hi : i < n) :
    density n x {z | z i = b} = if b then frequency x n else 1 - frequency x n := by
  have he : FiniteSample.bits b (insert i ∅) = {z | z i = b} := by
    ext z
    simp [FiniteSample.bits]
  rw [← he, density_bits_insert x b hi (Finset.empty_subset _) (by simp)]
  simp [density_univ]

theorem density_two_bits {n i j : ℕ} (x : Board) (b : Bool) (hi : i < n) (hj : j < n)
    (hne : i ≠ j) :
    density n x {z | z i = b ∧ z j = b} =
      ((density n x {z | z i = b} - 1 / n) * density n x {z | z i = b}) / (1 - 1 / n) := by
  have h₀ : FiniteSample.bits b {i} = {z | z i = b} := by
    ext z
    simp [FiniteSample.bits]
  have h₁ : FiniteSample.bits b (insert j {i}) = {z | z i = b ∧ z j = b} := by
    ext z
    simp [FiniteSample.mem_bits_insert, h₀, and_comm]
  rw [← h₁, density_bits_insert x b hj (by simpa using hi) (by simpa using hne.symm), h₀]
  simp [density_bit x b hi]

theorem tendsto_density_heads {x : Board} {p : Bias} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (h : Tendsto (fun m => frequency x (φ m)) atTop (𝓝 p.val))
    (s : Finset ℕ) :
    Tendsto (fun m => density (φ m) x (headsOn s)) atTop (𝓝 (p.val ^ s.card)) := by
  induction s using Finset.induction_on with
  | empty => simp [density_univ]
  | @insert i s hi ih =>
    have hz : Tendsto (fun m => (s.card : ℝ) / φ m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
    have hden : Tendsto (fun m => 1 - (s.card : ℝ) / φ m) atTop (𝓝 (1 - 0 : ℝ)) :=
      tendsto_const_nhds.sub hz
    have ht := ((h.sub hz).mul ih).div hden (by simp)
    rw [Finset.card_insert_of_notMem hi, pow_succ']
    simp only [sub_zero, div_one] at ht
    apply ht.congr'
    obtain ⟨k, hk⟩ := s.exists_nat_subset_range
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop i),
      hφ.tendsto_atTop.eventually (eventually_ge_atTop k)] with m hm hu
    exact (density_heads_insert x hm (hk.trans (Finset.range_mono hu)) hi).symm

/-- Along any subsequence on which the empirical bias converges, the
uniform laws on the corresponding permutation orbits converge on cylinders. -/
theorem tendsto_density {x : Board} {p : Bias} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (h : Tendsto (fun m => frequency x (φ m)) atTop (𝓝 p.val))
    {E : Event} {k : ℕ} (hE : Supported (Set.Iio k) E) :
    Tendsto (fun m => density (φ m) x E) atTop (𝓝 (bern p E).toReal) := by
  simp only [← ratio_eq_density]
  refine FiniteSample.tendsto_prefix_of_heads ?_ hE
  intro s
  simp only [ratio_eq_density]
  exact tendsto_density_heads hφ h s

end Prognostics.Borel.NullOrbit
