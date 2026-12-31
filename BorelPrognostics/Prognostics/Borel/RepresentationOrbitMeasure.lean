import Prognostics.Borel.RepresentationOrbit

/-!
# Uniform probabilities on finite prefix orbits

These empirical laws are supported on every invariant event containing
the chosen board. For each fixed finite permutation they are eventually
invariant, with no dependence on the board.
-/

open MeasureTheory Set Filter Classical
open scoped ENNReal

noncomputable section
namespace Prognostics.Borel

/-- Uniform probability on the finite prefix orbit, with one atom per
board, regardless of the size of the stabilizer. -/
def orbitMeasure (n : ℕ) (x : Board) : Measure Board :=
  ((orbitLevel n x).card : ℝ≥0∞)⁻¹ • ∑ y ∈ orbitLevel n x, Measure.dirac y

theorem orbitMeasure_apply (n : ℕ) (x : Board) {A : Event} (hA : MeasurableSet A) :
    orbitMeasure n x A =
      (((orbitLevel n x).filter (· ∈ A)).card : ℝ≥0∞) / ((orbitLevel n x).card : ℝ≥0∞) := by
  rw [orbitMeasure, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul,
    div_eq_mul_inv, mul_comm]
  simp only [Measure.dirac_apply' _ hA, Set.indicator, Pi.one_apply, Finset.sum_boole]

theorem orbitMeasure_real (n : ℕ) (x : Board) {A : Event} (hA : MeasurableSet A) :
    (orbitMeasure n x).real A =
      (((orbitLevel n x).filter (· ∈ A)).card : ℝ) / ((orbitLevel n x).card : ℝ) := by
  rw [Measure.real, orbitMeasure_apply n x hA, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]

theorem orbitMeasure_full (n : ℕ) (x : Board) {A : Event} (hA : MeasurableSet A)
    (h : ∀ y ∈ orbitLevel n x, y ∈ A) : orbitMeasure n x A = 1 := by
  rw [orbitMeasure_apply n x hA, Finset.filter_true_of_mem h]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr (orbitLevel_card_pos n x).ne')
    (ENNReal.natCast_ne_top _)

instance orbitMeasure_isProbabilityMeasure (n : ℕ) (x : Board) :
    IsProbabilityMeasure (orbitMeasure n x) :=
  ⟨orbitMeasure_full n x MeasurableSet.univ (fun _ _ => trivial)⟩

theorem orbitMeasure_invariant {A : Event} (hA : MeasurableSet A)
    (hinv : ∀ σ : OrbitPerm, rho σ.val ⁻¹' A = A) (x : Board) (hx : x ∈ A) (n : ℕ) :
    orbitMeasure n x A = 1 := by
  refine orbitMeasure_full n x hA ?_
  intro y hy
  obtain ⟨σ, rfl⟩ := mem_orbitLevel_orbit hy
  change x ∈ rho σ.val ⁻¹' A
  rwa [hinv]

private theorem inverse_apply (σ : OrbitPerm) (y : Board) :
    rho σ.inv.val (rho σ.val y) = y :=
  funext fun i => congrArg y (σ.val.apply_symm_apply i)

private theorem apply_inverse (σ : OrbitPerm) (y : Board) :
    rho σ.val (rho σ.inv.val y) = y :=
  funext fun i => congrArg y (σ.val.symm_apply_apply i)

theorem orbitLevel_filter_card (n : ℕ) (x : Board) (σ : OrbitPerm)
    (h : ∀ y : Board, rho σ.val y ∈ orbitLevel n y)
    (hi : ∀ y : Board, rho σ.inv.val y ∈ orbitLevel n y) (A : Event) :
    ((orbitLevel n x).filter (· ∈ rho σ.val ⁻¹' A)).card =
      ((orbitLevel n x).filter (· ∈ A)).card := by
  refine Finset.card_bij' (fun y _ => rho σ.val y) (fun y _ => rho σ.inv.val y) ?_ ?_
    (fun y _ => inverse_apply σ y) (fun y _ => apply_inverse σ y)
  · intro y hy
    obtain ⟨hy, hA⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨mem_orbitLevel_trans hy (h y), hA⟩
  · intro y hy
    obtain ⟨hy, hA⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨mem_orbitLevel_trans hy (hi y), ?_⟩
    change rho σ.val (rho σ.inv.val y) ∈ A
    rwa [apply_inverse]

theorem orbitMeasure_eventually_all (σ : OrbitPerm) :
    ∀ᶠ n in atTop, ∀ x : Board, (orbitMeasure n x).map (rho σ.val) = orbitMeasure n x := by
  obtain ⟨N, hN⟩ := eventually_mem_orbitLevel σ
  obtain ⟨M, hM⟩ := eventually_mem_orbitLevel σ.inv
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop M] with n hn hm x
  ext A hA
  rw [Measure.map_apply (measurable_rho _) hA,
    orbitMeasure_apply n x (measurable_rho _ hA), orbitMeasure_apply n x hA,
    orbitLevel_filter_card n x σ (hN n hn) (hM n hm)]

theorem orbitMeasure_eventually (x : Board) (σ : OrbitPerm) :
    ∀ᶠ n in atTop, (orbitMeasure n x).map (rho σ.val) = orbitMeasure n x :=
  (orbitMeasure_eventually_all σ).mono fun _ h => h x

theorem orbitMeasure_eq {n : ℕ} {x y : Board} (h : y ∈ orbitLevel n x) :
    orbitMeasure n x = orbitMeasure n y := by
  unfold orbitMeasure
  rw [orbitLevel_eq h]

/-- The number of distinct outputs passing a Borel test is measurable.
This allows the test itself to depend on the input and accounts explicitly
for collisions of the finitely many maps. -/
theorem measurable_card_filter_image {ι Ω : Type*} [MeasurableSpace Ω]
    (s : Finset ι) (f : ι → Ω → Board) (hf : ∀ i, Measurable (f i))
    (P : Ω → Board → Prop) (hP : ∀ i, MeasurableSet {x | P x (f i x)}) :
    Measurable (fun x => ((s.image (fun i => f i x)).filter (P x)).card) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    let g (x : Ω) := ((s.image (fun i => f i x)).filter (P x)).card
    have hdup : MeasurableSet {x | f a x ∈ s.image (fun i => f i x)} := by
      have he : {x | f a x ∈ s.image (fun i => f i x)} =
          ⋃ i ∈ s, {x | f i x = f a x} := by
        ext x
        simp
      rw [he]
      exact s.measurableSet_biUnion (fun i _ => measurableSet_eq_fun (hf i) (hf a))
    let S := {x | P x (f a x)} ∩ {x | f a x ∈ s.image (fun i => f i x)}ᶜ
    have hS : MeasurableSet S := (hP a).inter hdup.compl
    have hinc : Measurable (fun x => g x + 1) :=
      (measurable_of_countable (fun n : ℕ => n+1)).comp ih
    have he : (fun x => (((insert a s).image (fun i => f i x)).filter (P x)).card) =
        S.piecewise (fun x => g x + 1) g := by
      funext x
      by_cases hd : f a x ∈ s.image (fun i => f i x)
      · simp [S, g, Set.piecewise, Finset.insert_eq_of_mem hd]
        exact fun _ => Finset.mem_image.mp hd
      · by_cases hp : P x (f a x)
        · have hn : f a x ∉ (s.image (fun i => f i x)).filter (P x) :=
            fun h => hd (Finset.mem_filter.mp h).1
          simp [S, g, Set.piecewise, hp, Finset.filter_insert,
            Finset.card_insert_of_notMem hn]
          exact fun i hi he => hd (Finset.mem_image.mpr ⟨i, hi, he⟩)
        · simp [S, g, Set.piecewise, hp, Finset.filter_insert]
    rw [he]
    exact hinc.piecewise hS ih

theorem measurable_orbitLevel_count {A : Event} (hA : MeasurableSet A) (n : ℕ) :
    Measurable (fun x => ((orbitLevel n x).filter (· ∈ A)).card) := by
  obtain ⟨s, hs⟩ := orbitLevel_image n
  simp only [hs]
  exact measurable_card_filter_image s (fun σ => rho σ.val) (fun _ => measurable_rho _)
    (fun _ y => y ∈ A) (fun σ => measurable_rho σ.val hA)

theorem measurable_orbitLevel_card (n : ℕ) :
    Measurable (fun x => (orbitLevel n x).card) := by
  simpa using measurable_orbitLevel_count (MeasurableSet.univ (α := Board)) n

theorem measurable_orbitMeasure_real (n : ℕ) {A : Event} (hA : MeasurableSet A) :
    Measurable (fun x : Board => (orbitMeasure n x).real A) := by
  simp only [orbitMeasure_real n _ hA]
  exact ((measurable_of_countable (fun i : ℕ => (i : ℝ))).comp
      (measurable_orbitLevel_count hA n)).div
    ((measurable_of_countable (fun i : ℕ => (i : ℝ))).comp (measurable_orbitLevel_card n))

theorem measurable_orbitMeasure (n : ℕ) : Measurable (orbitMeasure n) := by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  simp only [orbitMeasure_apply n _ hA]
  exact ((measurable_of_countable (fun i : ℕ => (i : ℝ≥0∞))).comp
      (measurable_orbitLevel_count hA n)).div
    ((measurable_of_countable (fun i : ℕ => (i : ℝ≥0∞))).comp (measurable_orbitLevel_card n))

end Prognostics.Borel
