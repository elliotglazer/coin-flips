import Prognostics.Borel.Compression
import Prognostics.Borel.CompressionChain
import Prognostics.Borel.LawOrbit

/-! ## A quota system yields a complete compression

The first output for each point gives an injection. The second outputs
witness that the defect meets every orbit in the source. This also works
when the source is a proper part of its saturation.
-/
open MeasureTheory Set Function
noncomputable section
namespace Prognostics.Borel

variable {A : Event}

/-- The full Borel allocation, with two disjoint outputs per point. -/
theorem OrbitQuota.allocate (q : OrbitQuota A) (hA : MeasurableSet A) :
    ∃ f : Board × Bool → Board, Measurable f ∧ InjOn f (A ×ˢ univ) ∧
      ∀ x ∈ A, ∀ b, f (x,b) ∈ A ∧ ∃ σ : OrbitPerm, f (x,b) = rho σ.val x :=
  q.doubling finite_orbit_match hA

theorem OrbitQuota.compress (q : OrbitQuota A) (hA : MeasurableSet A) :
    ∃ f : Board → Board, Measurable f ∧ MapsTo f A A ∧ InjOn f A ∧
      (∀ x ∈ A, ∃ σ : OrbitPerm, f x = rho σ.val x) ∧
      A ⊆ saturation (A \ (f '' A)) := by
  obtain ⟨g,hg,hi,ht⟩ := q.allocate hA
  let f : Board → Board := fun x => g (x,false)
  have hm : Measurable f := hg.comp (measurable_id.prodMk measurable_const)
  refine ⟨f, hm, fun x hx => (ht x hx false).1, ?_, fun x hx => (ht x hx false).2, ?_⟩
  · intro x hx y hy he
    have h : (x,false) = (y,false) := hi ⟨hx,trivial⟩ ⟨hy,trivial⟩ he
    exact congrArg Prod.fst h
  · intro x hx
    obtain ⟨hmem,σ,hσ⟩ := ht x hx true
    refine mem_saturation.mpr ⟨σ, ?_⟩
    rw [← hσ]
    refine ⟨hmem, ?_⟩
    rintro ⟨y,hy,he⟩
    have h : (y,false) = (x,true) := hi ⟨hy,trivial⟩ ⟨hx,trivial⟩ he
    exact Bool.false_ne_true (congrArg Prod.snd h)

/-- Quotas imply nullity in every section order with coordinate selection. -/
theorem SectionOrder.quota_null {r : Ranking} (hr : SectionOrder r) (hs : Selection r)
    (hA : MeasurableSet A) (q : OrbitQuota A) : Null r A := by
  obtain ⟨f, hf, hmap, hi, ha, hmiss⟩ := q.compress hA
  obtain ⟨g, hg⟩ := OrbitInjection.extend hA hf hmap hi ha
  rw [← hg] at hmiss
  exact hr.null_mono hA (measurableSet_saturation g.measurableSet_defect) hmiss
    (hr.null_saturation hs g.measurableSet_defect (hr.compression_defect hs g))

end Prognostics.Borel
