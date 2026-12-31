import Prognostics.Borel.Calculus
import Prognostics.Borel.LawMaps

/-!
# Sections and coordinate copies

A comparison holding after every assignment outside an injection lifts to
the whole board under selection, or under permutation invariance alone if
the injection has co-infinite range. Restriction to any co-infinite copy
is again a section order, now with full selection invariance.
-/

noncomputable section
open Set Function
namespace Prognostics.Borel

/-- Fix the coordinates outside the image of t at y, and insert x along t. -/
def splice (t : ℕ → ℕ) (y x : Board) : Board := Function.extend t x y

theorem splice_apply {t : ℕ → ℕ} (ht : Injective t) (y x : Board) (n : ℕ) :
    splice t y x (t n) = x n :=
  ht.extend_apply x y n

theorem splice_out (t : ℕ → ℕ) (y x : Board) {n : ℕ} (hn : n ∉ range t) :
    splice t y x n = y n :=
  Function.extend_apply' x y n hn

theorem measurable_splice (t : ℕ → ℕ) (y : Board) : Measurable (splice t y) := by
  classical
  apply measurable_pi_lambda
  intro i
  unfold splice Function.extend
  split
  · exact measurable_pi_apply _
  · exact measurable_const

/-- Pull a ranking back along a fixed map of coordinates. -/
def copyOrder (r : Ranking) (j : ℕ → ℕ) : Ranking :=
  fun A B => r (rho j ⁻¹' A) (rho j ⁻¹' B)

theorem evenCoord_injective : Injective (fun n : ℕ => 2 * n) := by
  intro a b h
  dsimp at h
  omega

theorem evenCoord_coinfinite : (range fun n : ℕ => 2 * n)ᶜ.Infinite := by
  have h : Injective (fun n : ℕ => 2 * n + 1) := by
    intro a b e
    dsimp at e
    omega
  apply (infinite_range_of_injective h).mono
  rintro _ ⟨m, rfl⟩ ⟨n, e⟩
  dsimp at e
  omega

/-- Extend the matching j n ↔ k n to a permutation, using a bijection
between the two unused infinite sets of coordinates. -/
theorem perm_of_coinfinite {j k : ℕ → ℕ}
    (hj : Injective j) (hjc : (range j)ᶜ.Infinite)
    (hk : Injective k) (hkc : (range k)ᶜ.Infinite) :
    ∃ σ : Equiv.Perm ℕ, ∀ n, σ (j n) = k n := by
  classical
  letI : Infinite ((range j)ᶜ : Set ℕ) := infinite_coe_iff.mpr hjc
  letI : Infinite ((range k)ᶜ : Set ℕ) := infinite_coe_iff.mpr hkc
  letI := Denumerable.ofEncodableOfInfinite ((range j)ᶜ : Set ℕ)
  letI := Denumerable.ofEncodableOfInfinite ((range k)ᶜ : Set ℕ)
  let e := (Equiv.ofInjective j hj).symm.trans (Equiv.ofInjective k hk)
  let c := (Denumerable.eqv ((range j)ᶜ : Set ℕ)).trans
    (Denumerable.eqv ((range k)ᶜ : Set ℕ)).symm
  refine ⟨(Equiv.Set.sumCompl (range j)).symm.trans
    ((Equiv.sumCongr e c).trans (Equiv.Set.sumCompl (range k))), ?_⟩
  intro n
  simp only [e, Equiv.trans_apply, Equiv.Set.sumCompl_symm_apply_of_mem (mem_range_self n),
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.Set.sumCompl_apply_inl,
    Equiv.ofInjective_symm_apply]
  rfl

private theorem section_embedding {t : ℕ → ℕ} (ht : Injective t) :
    ∃ q : ℕ → ℕ, Injective q ∧ ∀ n, q (t n) = 2 * n := by
  let q := Function.extend t (fun i => 2 * i) (fun i => 2 * i + 1)
  have in_range (n : ℕ) : q (t n) = 2 * n := ht.extend_apply _ _ _
  have out {m : ℕ} (hm : m ∉ range t) : q m = 2 * m + 1 :=
    Function.extend_apply' _ _ _ hm
  refine ⟨q, ?_, in_range⟩
  intro a b h
  by_cases ha : a ∈ range t
  · obtain ⟨i, rfl⟩ := ha
    rw [in_range] at h
    by_cases hb : b ∈ range t
    · obtain ⟨j, rfl⟩ := hb
      rw [in_range] at h
      exact congrArg t (by omega : i = j)
    · rw [out hb] at h
      omega
  · rw [out ha] at h
    by_cases hb : b ∈ range t
    · obtain ⟨j, rfl⟩ := hb
      rw [in_range] at h
      omega
    · rw [out hb] at h
      omega

private theorem sect_eq_splice {t q : ℕ → ℕ} (ht : Injective t)
    (hq : Injective q) (hqt : ∀ n, q (t n) = 2 * n) (A : Event) (y : Board) :
    sect (rho q ⁻¹' A) y = splice t (rho q (interleave y y)) ⁻¹' A := by
  ext x
  change (rho q (interleave x y) ∈ A) ↔ (splice t (rho q (interleave y y)) x ∈ A)
  suffices h : rho q (interleave x y) = splice t (rho q (interleave y y)) x by rw [h]
  funext i
  by_cases hi : i ∈ range t
  · obtain ⟨n, rfl⟩ := hi
    rw [splice_apply ht]
    change interleave x y (q (t n)) = x n
    rw [hqt]
    exact congrFun (even_interleave x y) n
  · rw [splice_out t _ _ hi]
    have hn : q i % 2 ≠ 0 := by
      intro hh
      have eq : q (t (q i / 2)) = q i := by rw [hqt]; omega
      exact hi ⟨_, hq eq⟩
    simp [rho, interleave, hn]

namespace SectionOrder
variable {r : Ranking} (hr : SectionOrder r) {A B : Event} {j k t : ℕ → ℕ}
include hr

private theorem sections_via {q : ℕ → ℕ} (ht : Injective t) (hq : Injective q)
    (hqt : ∀ n, q (t n) = 2 * n) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (eA : Tied r A (rho q ⁻¹' A)) (eB : Tied r B (rho q ⁻¹' B))
    (hsec : ∀ y, r (splice t y ⁻¹' A) (splice t y ⁻¹' B)) : r A B := by
  have hA' := hA.preimage (measurable_rho q)
  have hB' := hB.preimage (measurable_rho q)
  refine hr.trans hA hA' hB eA.1 (hr.trans hA' hB' hB (hr.cong hA' hB' ?_) eB.2)
  intro y
  rw [sect_eq_splice ht hq hqt A y, sect_eq_splice ht hq hqt B y]
  exact hsec _

/-- General coordinate sections under selection (S). -/
theorem sections (hs : Selection r) (ht : Injective t)
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hsec : ∀ y, r (splice t y ⁻¹' A) (splice t y ⁻¹' B)) : r A B := by
  obtain ⟨q, hq, eq⟩ := section_embedding ht
  exact hr.sections_via ht hq eq hA hB (hs hq hA) (hs hq hB) hsec

/-- Sections along any injection with co-infinite range, using (P4). -/
theorem sections_coinfinite (ht : Injective t) (hc : (range t)ᶜ.Infinite)
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hsec : ∀ y, r (splice t y ⁻¹' A) (splice t y ⁻¹' B)) : r A B := by
  obtain ⟨σ, eq⟩ := perm_of_coinfinite ht hc evenCoord_injective evenCoord_coinfinite
  exact hr.sections_via ht σ.injective eq hA hB (hr.perm σ hA) (hr.perm σ hB) hsec

/-- Co-infinite embeddings always give equivalent lifts. -/
theorem tied_lifts (hj : Injective j) (hjc : (range j)ᶜ.Infinite)
    (hk : Injective k) (hkc : (range k)ᶜ.Infinite) (hA : MeasurableSet A) :
    Tied r (rho j ⁻¹' A) (rho k ⁻¹' A) := by
  obtain ⟨σ, eq⟩ := perm_of_coinfinite hj hjc hk hkc
  have h := hr.perm σ (hA.preimage (measurable_rho j))
  have e : rho σ ⁻¹' (rho j ⁻¹' A) = rho k ⁻¹' A := by
    change rho (σ ∘ j) ⁻¹' A = rho k ⁻¹' A
    rw [show (σ ∘ j : ℕ → ℕ) = k from funext eq]
  rwa [e] at h

/-- Every co-infinite copy has selection invariance. -/
theorem copy_selection (hj : Injective j) (hc : (range j)ᶜ.Infinite) :
    Selection (copyOrder r j) := by
  intro t ht A hA
  have hct : (range (j ∘ t))ᶜ.Infinite :=
    hc.mono (by
      rintro x hx ⟨n, rfl⟩
      exact hx ⟨t n, rfl⟩)
  exact hr.tied_lifts hj hc (hj.comp ht) hct hA

end SectionOrder

/-- Move the even coordinates according to j, leaving odd coordinates alone. -/
private def liftEven (j : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n % 2 = 0 then 2 * j (n / 2) else n

private theorem liftEven_injective {j : ℕ → ℕ} (hj : Injective j) :
    Injective (liftEven j) := by
  intro m n h
  unfold liftEven at h
  split_ifs at h with hm hn hn
  · have he : m / 2 = n / 2 := hj (by omega)
    omega
  · omega
  · omega
  · exact h

private theorem liftEven_coinfinite {j : ℕ → ℕ} (hc : (range j)ᶜ.Infinite) :
    (range (liftEven j))ᶜ.Infinite := by
  apply (hc.image evenCoord_injective.injOn).mono
  rintro _ ⟨m, hm, rfl⟩ ⟨n, e⟩
  unfold liftEven at e
  split_ifs at e with hn
  · exact hm ⟨n / 2, evenCoord_injective e⟩
  · dsimp at e
    omega

private theorem sect_liftEven (j : ℕ → ℕ) (A : Event) (y : Board) :
    sect (rho (liftEven j) ⁻¹' A) y = rho j ⁻¹' sect A y := by
  ext x
  change rho (liftEven j) (interleave x y) ∈ A ↔ interleave (rho j x) y ∈ A
  suffices h : rho (liftEven j) (interleave x y) = interleave (rho j x) y by rw [h]
  funext n
  change interleave x y (liftEven j n) = _
  by_cases hn : n % 2 = 0
  · rw [liftEven, if_pos hn]
    exact (congrFun (even_interleave x y) (j (n / 2))).trans
      (by simp [interleave, hn, rho])
  · simp [liftEven, hn, interleave]

/-- A co-infinite copy is a section order. For (P6), the lift via
liftEven j and the lift via j are equivalent since both omit infinitely
many places. Only the first lift has the desired sections literally. -/
theorem SectionOrder.copy {r : Ranking} (hr : SectionOrder r) {j : ℕ → ℕ}
    (hj : Injective j) (hc : (range j)ᶜ.Infinite) : SectionOrder (copyOrder r j) := by
  have mj := measurable_rho j
  refine ⟨fun hA => hr.refl (hA.preimage mj),
    fun hA hB hC => hr.trans (hA.preimage mj) (hB.preimage mj) (hC.preimage mj),
    fun hA => hr.pos (hA.preimage mj), ?_, ?_, ?_⟩
  · intro D A B hD hA hB dA dB
    exact hr.cancel (hD.preimage mj) (hA.preimage mj) (hB.preimage mj)
      (dA.preimage (rho j)) (dB.preimage (rho j))
  · intro σ A hA
    exact hr.copy_selection hj hc σ.injective hA
  · intro A B hA hB hsec
    have mk := measurable_rho (liftEven j)
    have eA := hr.tied_lifts hj hc (liftEven_injective hj) (liftEven_coinfinite hc) hA
    have eB := hr.tied_lifts hj hc (liftEven_injective hj) (liftEven_coinfinite hc) hB
    refine hr.trans (hA.preimage mj) (hA.preimage mk) (hB.preimage mj) eA.1
      (hr.trans (hA.preimage mk) (hB.preimage mk) (hB.preimage mj)
        (hr.cong (hA.preimage mk) (hB.preimage mk) ?_) eB.2)
    intro y
    rw [sect_liftEven, sect_liftEven]
    exact hsec y

end Prognostics.Borel
