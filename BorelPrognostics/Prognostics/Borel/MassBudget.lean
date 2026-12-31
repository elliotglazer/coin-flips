import Prognostics.Borel.MassQuota
import Prognostics.Borel.CompressionQuota
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Geometric budgets for finite orbit compression -/

open MeasureTheory Set Classical
noncomputable section
namespace Prognostics.Borel

/-- Quotas obtained by assigning share 1/2, 1/4, 1/8, ... to successive
groups. The factor of two in the demand is already included. -/
def geometricOrbitQuota {A : Event} {p : Board → ℕ} (hp : Measurable p)
    (h : ∀ x ∈ A, ∃ n, 2 ^ (p x + 2) *
      ((orbitLevel n x).filter (fun y => y ∈ A ∧ p y = p x)).card ≤
      ((orbitLevel n x).filter (· ∈ A)).card) : OrbitQuota A where
  label := p
  share j _ := (1 : ℝ) / 2 / 2 ^ j
  measurable_label := hp
  measurable_share _ := measurable_const
  share_nonneg _ _ := by positivity
  invariant _ _ _ := rfl
  budget _ s := ((summable_geometric_two' 1).sum_le_tsum s
    (fun _ _ => by positivity)).trans_eq (tsum_geometric_two' 1)
  available x hx := by
    obtain ⟨n, hn⟩ := h x hx
    refine ⟨n, ?_⟩
    let b := ((orbitLevel n x).filter (fun y => y ∈ A ∧ p y = p x)).card
    let a := ((orbitLevel n x).filter (· ∈ A)).card
    have h' : (2 : ℝ) ^ (p x + 2) * (b : ℝ) ≤ (a : ℝ) := by
      change 2 ^ (p x + 2) * b ≤ a at hn
      exact_mod_cast hn
    change (2 : ℝ) * b ≤ 1 / 2 / 2 ^ (p x) * a
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (p x))]
    rw [pow_add] at h'
    linarith only [h']

/-- Quota data for each member of a countable family meeting every
finite-permutation orbit in X. -/
theorem mass_orbit_quota_cover (X : Event) (hX : MeasurableSet X)
    (hinv : ∀ σ : OrbitPerm, rho σ.val ⁻¹' X = X)
    (hno : ¬ ∃ μ : Measure Board, IsProbabilityMeasure μ ∧ Exchangeable μ ∧ μ X = 1) :
    ∃ A : ℕ → Event, (∀ i, MeasurableSet (A i)) ∧ (∀ i, A i ⊆ X) ∧
      X ⊆ ⋃ i, saturation (A i) ∧ ∀ i, Nonempty (OrbitQuota (A i)) := by
  obtain ⟨A, p, hA, hp, hsub, hcov, h⟩ := mass_quota_cover X hX hinv hno
  exact ⟨A, hA, hsub, hcov, fun i => ⟨geometricOrbitQuota (hp i) (h i)⟩⟩

end Prognostics.Borel
