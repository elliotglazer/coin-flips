import Prognostics.Borel.Frequency

/-!
# Agreement of empirical biases

The members of a countable family of injective selections can overlap arbitrarily.
Each selected board and the full board converge to one common bias outside a
single universally Bernoulli-null Borel set.
-/

open Filter MeasureTheory
open scoped Topology

noncomputable section
namespace Prognostics.Borel

/-- The two boards converge to a common limiting frequency. -/
def frequencyAgree (f g : Board → Board) : Event :=
  {x | ∃ p : Bias, f x ∈ frequencySet p ∧ g x ∈ frequencySet p}

theorem frequencyAgree_eq (f g : Board → Board) :
    frequencyAgree f g =
      (f ⁻¹' frequencyDomain) ∩ {x | g x ∈ frequencySet (estimate (f x))} := by
  ext x
  constructor
  · rintro ⟨p, hp, hq⟩
    refine ⟨mem_frequencyDomain_iff.mpr ⟨p, hp⟩, ?_⟩
    change g x ∈ frequencySet (estimate (f x))
    rwa [estimate_of_mem_frequencySet hp]
  · rintro ⟨hx, hg⟩
    exact ⟨_, mem_frequencySet_estimate hx, hg⟩

theorem measurableSet_frequencyAgree {f g : Board → Board}
    (hf : Measurable f) (hg : Measurable g) : MeasurableSet (frequencyAgree f g) := by
  rw [frequencyAgree_eq]
  refine (measurableSet_frequencyDomain.preimage hf).inter ?_
  exact measurableSet_tendsto_fun (l := atTop) (f := fun n x => frequency (g x) n)
    (fun n => (measurable_frequency n).comp hg)
    (measurable_subtype_coe.comp (measurable_estimate.comp hf))

theorem frequencyAgree_symm {f g : Board → Board} {x : Board}
    (h : x ∈ frequencyAgree f g) : x ∈ frequencyAgree g f := by
  obtain ⟨p, hf, hg⟩ := h
  exact ⟨p, hg, hf⟩

theorem frequencyAgree_trans {f g k : Board → Board} {x : Board}
    (hfg : x ∈ frequencyAgree f g) (hgk : x ∈ frequencyAgree g k) :
    x ∈ frequencyAgree f k := by
  obtain ⟨p, hf, hg⟩ := hfg
  obtain ⟨q, hg', hk⟩ := hgk
  have hpq : p = q :=
    (estimate_of_mem_frequencySet hg).symm.trans (estimate_of_mem_frequencySet hg')
  subst q
  exact ⟨p, hf, hk⟩

theorem frequencySet_ae_rho (p : Bias) {t : ℕ → ℕ} (ht : Function.Injective t) :
    ∀ᵐ x ∂bern p, rho t x ∈ frequencySet p := by
  have h : (bern p).map (rho t) = bern p :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ => coin p) ht
  apply ae_of_ae_map (p := fun x => x ∈ frequencySet p) (measurable_rho t).aemeasurable
  rw [h]
  exact frequencySet_ae p

theorem frequencyAgree_ae (p : Bias) {s t : ℕ → ℕ}
    (hs : Function.Injective s) (ht : Function.Injective t) :
    ∀ᵐ x ∂bern p, x ∈ frequencyAgree (rho s) (rho t) := by
  filter_upwards [frequencySet_ae_rho p hs, frequencySet_ae_rho p ht] with x hxs hxt
  exact ⟨p, hxs, hxt⟩

theorem supported_frequencyAgree (s t : ℕ → ℕ) :
    Supported (Set.range s ∪ Set.range t) (frequencyAgree (rho s) (rho t)) := by
  intro x y h
  have hs : rho s x = rho s y := funext fun n => h (Or.inl (Set.mem_range_self n))
  have ht : rho t x = rho t y := funext fun n => h (Or.inr (Set.mem_range_self n))
  simp only [frequencyAgree, Set.mem_setOf_eq, hs, ht]

variable {ι : Type*}

/-- Full convergence and agreement with every selected subsequence. -/
def frequencyAgreeAll (t : ι → ℕ → ℕ) : Event :=
  {x | ∃ p : Bias, x ∈ frequencySet p ∧ ∀ i, rho (t i) x ∈ frequencySet p}

theorem frequencyAgreeAll_eq (t : ι → ℕ → ℕ) :
    frequencyAgreeAll t = frequencyDomain ∩ ⋂ i, frequencyAgree id (rho (t i)) := by
  ext x
  constructor
  · rintro ⟨p, hp, hi⟩
    exact ⟨mem_frequencyDomain_iff.mpr ⟨p, hp⟩, Set.mem_iInter.mpr fun i => ⟨p, hp, hi i⟩⟩
  · rintro ⟨hx, hi⟩
    refine ⟨estimate x, mem_frequencySet_estimate hx, fun i => ?_⟩
    have h := Set.mem_iInter.mp hi i
    rw [frequencyAgree_eq] at h
    exact h.2

variable [Countable ι]

theorem measurableSet_frequencyAgreeAll (t : ι → ℕ → ℕ) :
    MeasurableSet (frequencyAgreeAll t) := by
  rw [frequencyAgreeAll_eq]
  exact measurableSet_frequencyDomain.inter (MeasurableSet.iInter fun i =>
    measurableSet_frequencyAgree measurable_id (measurable_rho (t i)))

theorem frequencyAgreeAll_ae (p : Bias) {t : ι → ℕ → ℕ}
    (ht : ∀ i, Function.Injective (t i)) :
    ∀ᵐ x ∂bern p, x ∈ frequencyAgreeAll t := by
  have hi : ∀ᵐ x ∂bern p, ∀ i, rho (t i) x ∈ frequencySet p :=
    ae_all_iff.mpr fun i => frequencySet_ae_rho p (ht i)
  filter_upwards [frequencySet_ae p, hi] with x hx hxi
  exact ⟨p, hx, hxi⟩

theorem UniversalNullity.null_nonconvergence {r : Ranking} (hr : UniversalNullity r) :
    Null r frequencyDomainᶜ :=
  hr measurableSet_frequencyDomain.compl fun p => ae_iff.mp (frequencyDomain_ae p)

theorem UniversalNullity.null_disagreement {r : Ranking} (hr : UniversalNullity r)
    {s t : ℕ → ℕ} (hs : Function.Injective s) (ht : Function.Injective t) :
    Null r (frequencyAgree (rho s) (rho t))ᶜ :=
  hr (measurableSet_frequencyAgree (measurable_rho s) (measurable_rho t)).compl
    fun p => ae_iff.mp (frequencyAgree_ae p hs ht)

/-- The exceptional set for the whole countable family is null in one application
of universal nullity. This does not assume countable closure of the ranking's null events. -/
theorem UniversalNullity.null_disagreementAll {r : Ranking} (hr : UniversalNullity r)
    {t : ι → ℕ → ℕ} (ht : ∀ i, Function.Injective (t i)) :
    Null r (frequencyAgreeAll t)ᶜ :=
  hr (measurableSet_frequencyAgreeAll t).compl fun p => ae_iff.mp (frequencyAgreeAll_ae p ht)

end Prognostics.Borel
