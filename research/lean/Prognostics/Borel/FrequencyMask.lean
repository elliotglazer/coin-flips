import Prognostics.Borel.FrequencyAgreement

/-!
# Two sparse exceptional events for agreement of frequencies

For any injection `t`, keep its even values in one injection and its odd
values in a second injection. Fill the gaps with `4n+1` and `4n` respectively.
Subtracting the average of just these fillers recovers the original average
at every length. The same two supports work for every `t`, so a countable
family needs only two exceptional events, regardless of the overlaps.
-/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section
namespace Prognostics.Borel.FrequencyMask

def anchor (n : ℕ) : ℕ := 4 * n

def keepEven (t : ℕ → ℕ) (n : ℕ) : ℕ :=
  if t n % 2 = 0 then t n else 4 * n + 1

def keepOdd (t : ℕ → ℕ) (n : ℕ) : ℕ :=
  if t n % 2 = 0 then 4 * n else t n

def filler (t : ℕ → ℕ) (n : ℕ) : ℕ :=
  if t n % 2 = 0 then 4 * n else 4 * n + 1

theorem anchor_injective : Function.Injective anchor := by
  intro m n h
  unfold anchor at h
  omega

theorem keepEven_injective {t : ℕ → ℕ} (ht : Function.Injective t) :
    Function.Injective (keepEven t) := by
  intro m n h
  unfold keepEven at h
  split_ifs at h <;> first | exact ht h | omega

theorem keepOdd_injective {t : ℕ → ℕ} (ht : Function.Injective t) :
    Function.Injective (keepOdd t) := by
  intro m n h
  unfold keepOdd at h
  split_ifs at h <;> first | exact ht h | omega

theorem filler_injective (t : ℕ → ℕ) : Function.Injective (filler t) := by
  intro m n h
  unfold filler at h
  split_ifs at h <;> omega

theorem frequency_identity (x : Board) (t : ℕ → ℕ) (n : ℕ) :
    frequency (rho t x) n = frequency (rho (keepEven t) x) n +
      frequency (rho (keepOdd t) x) n - frequency (rho (filler t) x) n := by
  unfold frequency
  rw [← add_div, ← sub_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : t i % 2 = 0 <;>
    simp [rho, keepEven, keepOdd, filler, hi, add_comm]

theorem reconstruct {x : Board} {t : ℕ → ℕ} {p : Bias}
    (he : rho (keepEven t) x ∈ frequencySet p)
    (ho : rho (keepOdd t) x ∈ frequencySet p)
    (hf : rho (filler t) x ∈ frequencySet p) : rho t x ∈ frequencySet p := by
  change Tendsto (frequency (rho (keepEven t) x)) atTop (𝓝 p.val) at he
  change Tendsto (frequency (rho (keepOdd t) x)) atTop (𝓝 p.val) at ho
  change Tendsto (frequency (rho (filler t) x)) atTop (𝓝 p.val) at hf
  change Tendsto (frequency (rho t x)) atTop (𝓝 p.val)
  rw [funext (frequency_identity x t)]
  simpa only [add_sub_cancel_right] using (he.add ho).sub hf

variable {ι : Type*}

/-- The fixed sparse support obtained by omitting a residue class. -/
def support (k : ℕ) : Set ℕ := {n | n % 4 ≠ k}

theorem support_coinfinite {k : ℕ} (hk : k < 4) : (support k)ᶜ.Infinite := by
  have hi : Function.Injective (fun n : ℕ => 4 * n + k) := by
    intro n m h
    change 4 * n + k = 4 * m + k at h
    omega
  apply (infinite_range_of_injective hi).mono
  rintro _ ⟨n, rfl⟩
  change ¬ (4 * n + k) % 4 ≠ k
  omega

def bad (u : ι → ℕ → ℕ) : Event :=
  (⋂ i, frequencyAgree (rho anchor) (rho (u i)))ᶜ

theorem supported_bad {k : ℕ} (hk : k ≠ 0) {u : ι → ℕ → ℕ}
    (hu : ∀ i n, u i n % 4 ≠ k) : Supported (support k) (bad u) := by
  intro x y hxy
  apply not_congr
  simp only [Set.mem_iInter]
  apply forall_congr'
  intro i
  apply supported_frequencyAgree anchor (u i)
  refine hxy.mono ?_
  rintro _ (⟨n, rfl⟩ | ⟨n, rfl⟩)
  · change (4*n) % 4 ≠ k
    omega
  · exact hu i n

theorem good_limit {u : ι → ℕ → ℕ} {x : Board} (hx : x ∉ bad u) (i : ι) :
    rho (u i) x ∈ frequencySet (estimate (rho anchor x)) := by
  have h := Set.mem_iInter.mp (Set.notMem_compl_iff.mp hx) i
  rw [frequencyAgree_eq] at h
  exact h.2

theorem measurableSet_bad [Countable ι] (u : ι → ℕ → ℕ) : MeasurableSet (bad u) :=
  (MeasurableSet.iInter fun i =>
    measurableSet_frequencyAgree (measurable_rho anchor) (measurable_rho (u i))).compl

theorem bern_bad [Countable ι] (p : Bias) {u : ι → ℕ → ℕ}
    (hu : ∀ i, Function.Injective (u i)) : bern p (bad u) = 0 := by
  have ha : ∀ᵐ x ∂bern p, ∀ i, x ∈ frequencyAgree (rho anchor) (rho (u i)) :=
    ae_all_iff.mpr fun i => frequencyAgree_ae p anchor_injective (hu i)
  exact ae_iff.mp (ha.mono fun _ hx => Set.mem_iInter.mpr hx)

/-- Include the full board even for the empty family. -/
def withId (t : ι → ℕ → ℕ) : Option ι → ℕ → ℕ
  | none => id
  | some i => t i

def left (t : ι → ℕ → ℕ) (j : Bool × Option ι) : ℕ → ℕ :=
  if j.1 then keepEven (withId t j.2) else filler (withId t j.2)

def right (t : ι → ℕ → ℕ) (j : Option ι) : ℕ → ℕ := keepOdd (withId t j)

theorem withId_injective {t : ι → ℕ → ℕ} (ht : ∀ i, Function.Injective (t i))
    (j : Option ι) : Function.Injective (withId t j) := by
  cases j with
  | none => exact Function.injective_id
  | some i => exact ht i

theorem left_injective {t : ι → ℕ → ℕ} (ht : ∀ i, Function.Injective (t i))
    (j : Bool × Option ι) : Function.Injective (left t j) := by
  unfold left
  split
  · exact keepEven_injective (withId_injective ht j.2)
  · exact filler_injective _

theorem right_injective {t : ι → ℕ → ℕ} (ht : ∀ i, Function.Injective (t i))
    (j : Option ι) : Function.Injective (right t j) :=
  keepOdd_injective (withId_injective ht j)

theorem supported_bad_left (t : ι → ℕ → ℕ) : Supported (support 3) (bad (left t)) := by
  apply supported_bad (by decide)
  rintro ⟨b, i⟩ n
  cases b <;> simp only [left, Bool.false_eq_true, if_false, if_true, keepEven, filler] <;>
    split <;> omega

theorem supported_bad_right (t : ι → ℕ → ℕ) : Supported (support 2) (bad (right t)) := by
  apply supported_bad (by decide)
  intro i n
  unfold right keepOdd
  split <;> omega

theorem failure_subset (t : ι → ℕ → ℕ) :
    (frequencyAgreeAll t)ᶜ ⊆ bad (left t) ∪ bad (right t) := by
  intro x hx
  by_contra h
  have hl : x ∉ bad (left t) := fun h' => h (Or.inl h')
  have hr : x ∉ bad (right t) := fun h' => h (Or.inr h')
  have hgood (i : Option ι) :
      rho (withId t i) x ∈ frequencySet (estimate (rho anchor x)) :=
    reconstruct (good_limit hl (true, i)) (good_limit hr i) (good_limit hl (false, i))
  exact hx ⟨_, hgood none, fun i => hgood (some i)⟩

end Prognostics.Borel.FrequencyMask
