import Prognostics.Borel.Sparse
import Prognostics.Borel.LawKernel
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Nat.Pairing

/-!
# A single sparse null superset

The four-piece proof erases all coordinates before a cutoff to produce disjoint
blocks in each residue class. For coordinate sparsity alone we may keep most
early coordinates. Choose the cutoffs sparsely and erase just the cutoffs
themselves. At stage k this costs only the price of erasing k + 1 bits,
regardless of how far apart they are. The resulting bands need not be
independent, as only the first Borel–Cantelli lemma is used.
-/

open MeasureTheory Filter Set
open scoped ENNReal

noncomputable section
namespace Prognostics.Borel.Sparse

/-- Move n designated coordinates to the front, erase them and return to the
original numbering. The designated coordinates are σ 0 through σ (n - 1). -/
def eraseAlong (σ : Equiv.Perm ℕ) (n : ℕ) (E : Event) : Event :=
  rho σ ⁻¹' erasePrefix n (rho σ.symm ⁻¹' E)

theorem subset_eraseAlong (σ : Equiv.Perm ℕ) (n : ℕ) (E : Event) :
    E ⊆ eraseAlong σ n E := by
  intro x hx
  apply subset_erasePrefix n (rho σ.symm ⁻¹' E)
  have he : rho σ.symm (rho σ x) = x := by
    funext i
    simp [rho]
  rwa [mem_preimage, he]

theorem measurableSet_erasePrefix (n : ℕ) {E : Event} (hE : MeasurableSet E) :
    MeasurableSet (erasePrefix n E) :=
  MeasurableSet.iUnion fun w => hE.preimage (measurable_overwrite w)

theorem measurableSet_eraseAlong (σ : Equiv.Perm ℕ) (n : ℕ) {E : Event}
    (hE : MeasurableSet E) : MeasurableSet (eraseAlong σ n E) :=
  (measurableSet_erasePrefix n (hE.preimage (measurable_rho _))).preimage (measurable_rho _)

/-- The same deletion bound works for every n-coordinate set whenever
the measure is invariant under permutations. -/
theorem measure_eraseAlong {μ : Measure Board}
    (hinv : ∀ (τ : Equiv.Perm ℕ) {E : Event}, MeasurableSet E → μ (rho τ ⁻¹' E) = μ E)
    (σ : Equiv.Perm ℕ) {n : ℕ} {c : ℝ≥0∞}
    (hd : ∀ E : Event, MeasurableSet E → c * μ (erasePrefix n E) ≤ μ E)
    {E : Event} (hE : MeasurableSet E) :
    c * μ (eraseAlong σ n E) ≤ μ E := by
  have hm := hE.preimage (measurable_rho σ.symm)
  rw [eraseAlong, hinv σ (measurableSet_erasePrefix n hm)]
  exact (hd _ hm).trans_eq (hinv σ.symm hE)

/-- Only the coordinates of the old support outside the erased list matter. -/
theorem supported_eraseAlong {σ : Equiv.Perm ℕ} {n : ℕ} {E : Event} {S T : Set ℕ}
    (hE : Supported S E) (h : ∀ i ∈ S, n ≤ σ.symm i → i ∈ T) :
    Supported T (eraseAlong σ n E) := by
  intro x y hxy
  simp only [eraseAlong, erasePrefix, mem_preimage, mem_iUnion]
  refine exists_congr fun w => hE ?_
  intro i hi
  by_cases hlt : σ.symm i < n
  · simp [rho, overwrite, hlt]
  · simp only [rho, Function.comp_apply, overwrite, dif_neg hlt, Equiv.apply_symm_apply]
    exact hxy (h i hi (le_of_not_gt hlt))

/-- List all selected positive-stage cutoffs as a single set of coordinates. -/
def cuts (a : ℕ → ℕ) : Set ℕ := range (fun k => a (k + 1))

theorem infinite_cuts {a : ℕ → ℕ} (ha : StrictMono a) : (cuts a).Infinite :=
  Set.infinite_range_of_injective (fun _ _ h => Nat.succ.inj (ha.injective h))

theorem infinite_compl_cuts {a : ℕ → ℕ} (ha : StrictMono a)
    (hstep : ∀ k, a k + 2 ≤ a (k + 1)) : (cuts a)ᶜ.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun m => ⟨a m + 1, ?_, ?_⟩
  · rintro ⟨j, hj⟩
    change a (j + 1) = a m + 1 at hj
    rcases le_or_gt (j + 1) m with h | h
    · have := ha.monotone h
      omega
    · have hle : a (m + 1) ≤ a (j + 1) := ha.monotone (Nat.succ_le_of_lt h)
      have := hstep m
      omega
  · exact Nat.lt_succ_of_le (ha.id_le m)

theorem perm_cuts {a : ℕ → ℕ} (ha : StrictMono a) (k : ℕ) :
    ∃ σ : Equiv.Perm ℕ, ∀ j < k + 1, σ j = a (j + 1) := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (fun i : Fin (k + 1) => i.val) (fun i => a (i.val + 1)) Fin.val_injective
    (fun _ _ h => Fin.ext (Nat.succ.inj (ha.injective h)))
  exact ⟨σ, fun j hj => hσ ⟨j, hj⟩⟩

theorem supported_off_cuts {a : ℕ → ℕ} (ha : StrictMono a) (k : ℕ)
    {σ : Equiv.Perm ℕ} (hσ : ∀ j < k + 1, σ j = a (j + 1))
    {E : Event} (hE : Supported (Iio (a (k + 2))) E) :
    Supported (cuts a)ᶜ (eraseAlong σ (k + 1) E) := by
  refine supported_eraseAlong hE ?_
  intro i hi hge
  rintro ⟨j, rfl⟩
  have hj : j + 1 < k + 2 := ha.lt_iff_lt.mp hi
  change k + 1 ≤ σ.symm (a (j + 1)) at hge
  rw [← hσ j (by omega), Equiv.symm_apply_apply] at hge
  omega

theorem supported_limsup {s : Set ℕ} {B : ℕ → Event} (hB : ∀ k, Supported s (B k)) :
    Supported s (limsup B atTop) := by
  intro x y hxy
  simp only [mem_limsup_iff_frequently_mem, frequently_atTop]
  exact forall_congr' fun _ => exists_congr fun k => and_congr Iff.rfl (hB k hxy)

/-- At each stage the coordinate to omit may be selected from a prescribed
infinite set. This lets us keep other supports available for localization. -/
theorem single_with_cuts {μ : Measure Board} [IsFiniteMeasure μ]
    [Measure.OuterRegular μ] (hd : BoundedDeletion μ)
    (hinv : ∀ (τ : Equiv.Perm ℕ) {E : Event}, MeasurableSet E → μ (rho τ ⁻¹' E) = μ E)
    (allowed : ℕ → Set ℕ) (hall : ∀ k, (allowed k).Infinite)
    {N : Event} (hN : μ N = 0) :
    ∃ (M : Event) (a : ℕ → ℕ), N ⊆ M ∧ IsGδ M ∧ μ M = 0 ∧ StrictMono a ∧
      (∀ k, a (k + 1) ∈ allowed k) ∧ (cuts a)ᶜ.Infinite ∧ Supported (cuts a)ᶜ M := by
  obtain ⟨F, hF, hμ, hcov⟩ := summable_prefix_cover hN
  unfold BoundedDeletion at hd
  choose c hc hdel using hd
  obtain ⟨a, hstep, hal, hsum⟩ := exists_small_bands hF hμ allowed hall
    (fun k _ => c (k + 1)) (fun k _ => hc (k + 1))
  have ha : StrictMono a := strictMono_nat_of_lt_succ fun k => by
    have := hstep k
    omega
  choose σ hσ using perm_cuts ha
  let D (k : ℕ) := band F (a (k + 1)) (a (k + 2))
  let B (k : ℕ) := eraseAlong (σ k) (k + 1) (D k)
  have hD (k : ℕ) : MeasurableSet (D k) :=
    (isOpen_of_prefix (supported_band hF _ _)).measurableSet
  have hB (k : ℕ) : IsOpen (B k) :=
    isOpen_of_prefix (n := a (k + 2)) (supported_eraseAlong
      (supported_band hF _ _) (fun _ hi _ => hi))
  have hg : IsGδ (limsup B atTop) := by
    simp only [limsup_eq_iInf_iSup_of_nat, iInf_eq_iInter, iSup_eq_iUnion]
    exact IsGδ.iInter_of_isOpen fun _ =>
      isOpen_iUnion fun i => isOpen_iUnion fun _ => hB i
  have hmass : (∑' k, μ (B k)) ≠ ∞ :=
    hsum B (fun k => measure_eraseAlong hinv (σ k) (hdel (k + 1)) (hD k))
  refine ⟨limsup B atTop, a, hcov.trans (limsup_subset_bands ha ?_),
    hg, measure_limsup_atTop_eq_zero hmass, ha, hal, infinite_compl_cuts ha hstep,
    supported_limsup ?_⟩
  · exact fun k => subset_eraseAlong (σ k) (k + 1) (D k)
  · exact fun k => supported_off_cuts ha k (hσ k) (supported_band hF _ _)

/-- A single sparse null superset suffices under permutation invariance and
bounded prefix deletion. -/
theorem single_of_boundedDeletion {μ : Measure Board} [IsFiniteMeasure μ]
    [Measure.OuterRegular μ] (hd : BoundedDeletion μ)
    (hinv : ∀ (τ : Equiv.Perm ℕ) {E : Event}, MeasurableSet E → μ (rho τ ⁻¹' E) = μ E)
    {N : Event} (hN : μ N = 0) :
    ∃ (M : Event) (s : Set ℕ), N ⊆ M ∧ IsGδ M ∧ μ M = 0 ∧
      s.Infinite ∧ sᶜ.Infinite ∧ Supported s M := by
  obtain ⟨M, a, hsub, hG, h0, ha, _, hi, hs⟩ :=
    single_with_cuts hd hinv (fun _ => univ) (fun _ => infinite_univ) hN
  exact ⟨M, (cuts a)ᶜ, hsub, hG, h0, hi, by rw [compl_compl]; exact infinite_cuts ha, hs⟩

end Prognostics.Borel.Sparse

namespace Prognostics.Borel

/-- Any prescribed co-infinite coordinate set may be retained. For example, a
bias estimator on the even coordinates can be kept in the support of M. -/
theorem sparse_single_extending {p : Bias} (hp : 0 < p.val) (hp' : p.val < 1)
    {N : Event} (hN : bern p N = 0) {S : Set ℕ} (hS : Sᶜ.Infinite) :
    ∃ (M : Event) (s : Set ℕ), N ⊆ M ∧ IsGδ M ∧ bern p M = 0 ∧ S ⊆ s ∧
      s.Infinite ∧ sᶜ.Infinite ∧ Supported s M := by
  obtain ⟨M, a, hsub, hG, h0, ha, hal, hi, hs⟩ :=
    Sparse.single_with_cuts (bern_boundedDeletion hp hp')
      (fun τ _ hE => bern_preimage p τ.injective hE) (fun _ => Sᶜ) (fun _ => hS) hN
  refine ⟨M, (Sparse.cuts a)ᶜ, hsub, hG, h0, ?_, hi, ?_, hs⟩
  · intro i hmem h
    obtain ⟨k, hk⟩ := h
    change a (k + 1) = i at hk
    exact hal k (hk.symm ▸ hmem)
  · rw [compl_compl]
    exact Sparse.infinite_cuts ha

/-- One can keep the support co-infinite even after adjoining any one of
countably many prescribed co-infinite coordinate sets. -/
theorem sparse_single_compatible {p : Bias} (hp : 0 < p.val) (hp' : p.val < 1)
    {N : Event} (hN : bern p N = 0) {S : ℕ → Set ℕ} (hS : ∀ j, (S j)ᶜ.Infinite) :
    ∃ (M : Event) (s : Set ℕ), N ⊆ M ∧ IsGδ M ∧ bern p M = 0 ∧
      s.Infinite ∧ (∀ j, (s ∪ S j)ᶜ.Infinite) ∧ Supported s M := by
  let allowed (k : ℕ) := (S (Nat.unpair k).1)ᶜ
  obtain ⟨M, a, hsub, hG, h0, ha, hal, hi, hs⟩ :=
    Sparse.single_with_cuts (bern_boundedDeletion hp hp')
      (fun τ _ hE => bern_preimage p τ.injective hE) allowed (fun _ => hS _) hN
  refine ⟨M, (Sparse.cuts a)ᶜ, hsub, hG, h0, hi, fun j => ?_, hs⟩
  refine Set.infinite_of_forall_exists_gt fun m => ⟨a (Nat.pair j m + 1), ?_, ?_⟩
  · rintro (h | h)
    · exact h ⟨Nat.pair j m, rfl⟩
    · have havoid := hal (Nat.pair j m)
      simp only [allowed, Nat.unpair_pair] at havoid
      exact havoid h
  · exact (Nat.lt_succ_of_le (Nat.right_le_pair j m)).trans_le (ha.id_le _)

/-- The one-piece sparse superset may be chosen to be a countable
intersection of open sets. -/
theorem sparse_single_gdelta {p : Bias} (hp : 0 < p.val) (hp' : p.val < 1)
    {N : Event} (hN : bern p N = 0) :
    ∃ (M : Event) (s : Set ℕ), N ⊆ M ∧ IsGδ M ∧ bern p M = 0 ∧
      s.Infinite ∧ sᶜ.Infinite ∧ Supported s M :=
  Sparse.single_of_boundedDeletion (bern_boundedDeletion hp hp')
    (fun τ _ hE => bern_preimage p τ.injective hE) hN

/-- Every null set at a fixed interior Bernoulli bias has a single Borel null
superset determined by infinitely many coordinates and omitting infinitely many. -/
theorem sparse_single {p : Bias} (hp : 0 < p.val) (hp' : p.val < 1)
    {N : Event} (hN : bern p N = 0) :
    ∃ (M : Event) (s : Set ℕ), N ⊆ M ∧ MeasurableSet M ∧ bern p M = 0 ∧
      s.Infinite ∧ sᶜ.Infinite ∧ Supported s M := by
  obtain ⟨M, s, hsub, hg, hM⟩ := sparse_single_gdelta hp hp' hN
  exact ⟨M, s, hsub, hg.measurableSet, hM⟩

/-- A null superset of the complement of a Dirac atom must use all coordinates. -/
theorem dirac_compl_full_support {c : Board} {M : Event} {s : Set ℕ}
    (hsub : ({c} : Event)ᶜ ⊆ M) (h0 : Measure.dirac c M = 0)
    (hs : Supported s M) : s = univ := by
  refine eq_univ_of_forall fun i => ?_
  by_contra hi
  let x : Board := Function.update c i (!(c i))
  have hne : x ≠ c := by
    intro h
    have he := congrFun h i
    cases hci : c i <;> simp [x, hci] at he
  have heq : EqOn x c s := by
    intro j hj
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    exact Function.update_of_ne hji _ _
  have hmem : c ∈ M := (hs heq).mp (hsub hne)
  rw [Measure.dirac_apply_of_mem hmem] at h0
  exact one_ne_zero h0

/-- Characterization of the Bernoulli laws admitting a single sparse Borel
null superset of every null set. -/
theorem sparse_single_iff (p : Bias) :
    (∀ N : Event, bern p N = 0 →
      ∃ (M : Event) (s : Set ℕ), N ⊆ M ∧ MeasurableSet M ∧ bern p M = 0 ∧
        s.Infinite ∧ sᶜ.Infinite ∧ Supported s M) ↔ 0 < p.val ∧ p.val < 1 := by
  refine ⟨?_, fun h _ hN => sparse_single h.1 h.2 hN⟩
  intro h
  have hnd (c : Board) (hc : bern p = Measure.dirac c) : False := by
    have hnull : bern p ({c} : Event)ᶜ = 0 := by
      rw [hc, Measure.dirac_apply' c (measurableSet_singleton _).compl]
      simp
    obtain ⟨M, s, hsub, _, h0, _, hsc, hs⟩ := h _ hnull
    rw [hc] at h0
    rw [dirac_compl_full_support hsub h0 hs, compl_univ] at hsc
    exact hsc finite_empty
  constructor
  · exact lt_of_le_of_ne p.property.1 fun he =>
      hnd (fun _ => false) (by rw [show p = 0 from Subtype.ext he.symm, bern_zero])
  · exact lt_of_le_of_ne p.property.2 fun he =>
      hnd (fun _ => true) (by rw [show p = 1 from Subtype.ext he, bern_one])

end Prognostics.Borel
