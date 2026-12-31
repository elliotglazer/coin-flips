import Prognostics.Borel.LawOrbitTables

/-! # Finite-orbit injections with finitely many copies

Injecting the sources into the targets of a finite orbit is a finite
cardinality question. The least table accomplishing this on the entire
class gives a single Borel function on the space of boards.
-/

open Set Function Classical
noncomputable section
namespace Prognostics.Borel

namespace OrbitTables

variable {ι : Type} [Fintype ι]

theorem exists_valid (n : ℕ) (x : Board) (S T : Event)
    (hcap : Fintype.card ι * ((orbitLevel n x).filter (· ∈ S)).card ≤
      ((orbitLevel n x).filter (· ∈ T)).card) :
    ∃ t : Table n ι, Valid n S T (run t) x := by
  let L := (orbitLevel n x).filter (· ∈ S)
  let R := (orbitLevel n x).filter (· ∈ T)
  have hc : Fintype.card (↥L × ι) ≤ Fintype.card ↥R := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, mul_comm]
    exact hcap
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  have hL (y : ↥L) : y.val ∈ orbitLevel n x := (Finset.mem_filter.mp y.property).1
  have hR (z : ↥L × ι) : (e z).val ∈ orbitLevel n z.1.val := by
    rw [← orbitLevel_eq (hL z.1)]
    exact (Finset.mem_filter.mp (e z).property).1
  choose σ hσ using fun z => mem_orbitLevel_orbit (hR z)
  let key : ↥L × ι → (Fin n → Bool) × ι := fun z => (fun i => z.1.val i, z.2)
  have hk : Injective key := by
    intro a b h
    refine Prod.ext (Subtype.ext (orbitLevel_prefix_inj (hL a.1) (hL b.1) ?_))
      (congrArg (fun w : (Fin n → Bool) × ι => w.2) h)
    intro i hi
    exact congrFun (congrArg (fun w : (Fin n → Bool) × ι => w.1) h) ⟨i,hi⟩
  let t := Function.extend key σ (fun _ => OrbitPerm.ident)
  have ht (y : ↥L) (b : ι) : run t (y.val, b) = (e (y,b)).val := by
    change rho (t (key (y,b))).val y.val = _
    rw [show t (key (y,b)) = σ (y,b) from hk.extend_apply σ _ _, hσ (y,b)]
  refine ⟨t, ?_⟩
  intro y hy hys b
  let a : ↥L := ⟨y, Finset.mem_filter.mpr ⟨hy, hys⟩⟩
  have ha : run t (y,b) = (e (a,b)).val := ht a b
  refine ⟨ha.symm ▸ (Finset.mem_filter.mp (e (a,b)).property).2,
    ha.symm ▸ hR (a,b), ?_⟩
  intro z hz hzs c he
  let d : ↥L := ⟨z, Finset.mem_filter.mpr ⟨mem_orbitLevel_trans hy hz, hzs⟩⟩
  have had : (a,b) = (d,c) :=
    e.injective (Subtype.ext (ha.symm.trans (he.trans (ht d c))))
  exact congrArg (fun w : ↥L × ι => (w.1.val,w.2)) had

theorem match_copies [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (n : ℕ) {S T : Event} (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hcap : ∀ x ∈ S, Fintype.card ι * ((orbitLevel n x).filter (· ∈ S)).card ≤
      ((orbitLevel n x).filter (· ∈ T)).card) :
    ∃ f : Board × ι → Board, Measurable f ∧ InjOn f (S ×ˢ univ) ∧
      ∀ x ∈ S, ∀ b, f (x,b) ∈ T ∧ f (x,b) ∈ orbitLevel n x := by
  obtain ⟨t, ht⟩ := exists_surjective_nat (Table n ι)
  have hex (x : Board) : ∃ k, Valid n S T (run (t k)) x := by
    by_cases hw : ∃ y ∈ orbitLevel n x, y ∈ S
    · obtain ⟨y, hy, hyS⟩ := hw
      obtain ⟨a, ha⟩ := exists_valid (ι := ι) n y S T (hcap y hyS)
      obtain ⟨k, rfl⟩ := ht a
      exact ⟨k, (valid_iff S T _ hy).mpr ha⟩
    · exact ⟨0, fun y hy hyS => (hw ⟨y, hy, hyS⟩).elim⟩
  let index (x : Board) := Nat.find (hex x)
  let f (w : Board × ι) := run (t (index w.1)) w
  have hf : Measurable f := by
    have hi : Measurable index :=
      measurable_find hex fun k => measurable_valid n hS hT (measurable_run (t k))
    have hg : Measurable (fun w : ℕ × (Board × ι) => run (t w.1) w.2) :=
      measurable_from_prod_countable_right fun k => measurable_run (t k)
    exact hg.comp ((hi.comp measurable_fst).prodMk measurable_id)
  have hg (x : Board) (hx : x ∈ S) : GoodPoint n S T (run (t (index x))) x :=
    (Nat.find_spec (hex x)) x (mem_orbitLevel_self n x) hx
  refine ⟨f, hf, ?_, fun x hx b => ⟨(hg x hx b).1, (hg x hx b).2.1⟩⟩
  rintro ⟨x,b⟩ hx ⟨y,c⟩ hy he
  have hfx : f (x,b) ∈ orbitLevel n x := (hg x hx.1 b).2.1
  have hfy : f (y,c) ∈ orbitLevel n y := (hg y hy.1 c).2.1
  rw [he] at hfx
  have hxy := mem_orbitLevel_trans hfx (mem_orbitLevel_symm hfy)
  have hidx : index x = index y := Nat.find_congr' (fun {_} => valid_iff S T _ hxy)
  apply (hg x hx.1 b).2.2 y hxy hy.1 c
  change run (t (index x)) (x,b) = run (t (index y)) (y,c) at he
  rwa [← hidx] at he

end OrbitTables

/-- Inject two copies of the source into the target, independently in each class. -/
theorem finite_orbit_match (n : ℕ) {S T : Event} (hS : MeasurableSet S)
    (hT : MeasurableSet T)
    (hcap : ∀ x ∈ S, 2 * ((orbitLevel n x).filter (· ∈ S)).card ≤
      ((orbitLevel n x).filter (· ∈ T)).card) :
    ∃ f : Board × Bool → Board, Measurable f ∧ InjOn f (S ×ˢ univ) ∧
      ∀ x ∈ S, ∀ b, f (x,b) ∈ T ∧ f (x,b) ∈ orbitLevel n x := by
  apply OrbitTables.match_copies n hS hT
  simpa only [Fintype.card_bool] using hcap

/-- Single-copy version of the finite level injection. -/
theorem finite_orbit_match_single (n : ℕ) {S T : Event} (hS : MeasurableSet S)
    (hT : MeasurableSet T)
    (hcap : ∀ x ∈ S, ((orbitLevel n x).filter (· ∈ S)).card ≤
      ((orbitLevel n x).filter (· ∈ T)).card) :
    ∃ f : Board → Board, Measurable f ∧ InjOn f S ∧
      ∀ x ∈ S, f x ∈ T ∧ f x ∈ orbitLevel n x := by
  obtain ⟨f,hf,hinj,hgood⟩ := OrbitTables.match_copies (ι := Unit) n hS hT
    (by simpa using hcap)
  refine ⟨fun x => f (x,()), hf.comp (measurable_id.prodMk measurable_const), ?_,
    fun x hx => hgood x hx ()⟩
  intro x hx y hy he
  have hxy : (x,()) = (y,()) := hinj ⟨hx, trivial⟩ ⟨hy, trivial⟩ he
  exact congrArg Prod.fst hxy

end Prognostics.Borel
