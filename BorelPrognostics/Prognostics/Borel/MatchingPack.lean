import Prognostics.Borel.MatchingGreedy
import Prognostics.Borel.MatchingReach

/-!
# Packing vertex-disjoint augmenting paths

Work backwards from a Borel set of terminals in a single search layer. At
each step take a greedy matching from the fresh left vertices. Follow the
old matching one layer backwards and recurse. The recursion may discard
some paths, so the last pair of edges is restricted to the surviving paths.
Distinct layers make all the unions disjoint.

The fields record the two collections of edges to be exchanged. The loss
at each greedy step is at most a factor d+1, where d is the number of labels.
No measurable or simultaneous choice of individual paths is required.
-/

open MeasureTheory Set
noncomputable section
namespace Prognostics.Borel.Matching.Partial

variable {W : Finset Move} {A B : Event} (M : Partial W A B)

structure Pack (n : ℕ) (Y : Event) where
  old : Partial W A B
  new : Partial W A B
  finish : Event
  finish_meas : MeasurableSet finish
  finish_sub : finish ⊆ Y
  sub : old.IsPart M
  retained : old.source ⊆ new.source
  start : new.source ⊆ old.source ∪ (A \ M.source)
  reached : new.source ⊆ M.reach n
  earlier : old.target ⊆ M.before n
  ends : new.target = old.target ∪ finish
  cost : ∀ p : Bias, (bern p).real new.source ≤ (n + 1) * (bern p).real finish
  gain : ∀ p : Bias, (bern p).real Y ≤
    ((W.card : ℝ) + 1) ^ (n + 1) * (bern p).real finish

theorem greedy_layer (hA : MeasurableSet A) (n : ℕ) {Y : Event}
    (hY : MeasurableSet Y) (hy : Y ⊆ M.layer n) (hb : Y ⊆ B) :
    ∃ P : Partial W A B, P.source ⊆ M.fresh n ∧ P.target ⊆ Y ∧
      ∀ p : Bias, (bern p).real Y ≤ (W.card + 1) * (bern p).real P.target := by
  obtain ⟨P, hs, ht, hm⟩ := greedy W (M.fresh_meas hA n) hY
    ((M.fresh_subset n).trans (M.reach_subset n)) hb
  rw [inter_eq_self_of_subset_right (hy.trans (M.layer_subset_neighbors n))] at hm
  exact ⟨P, hs, ht, hm⟩

theorem pack_zero (hA : MeasurableSet A) {Y : Event}
    (hY : MeasurableSet Y) (hy : Y ⊆ M.layer 0) (hb : Y ⊆ B) :
    Nonempty (M.Pack 0 Y) := by
  obtain ⟨P, hs, ht, hm⟩ := M.greedy_layer hA _ hY hy hb
  refine ⟨⟨empty _ _ _, P, P.target, P.target_meas, ht, M.empty_part,
    by simp, ?_, hs.trans (M.fresh_subset 0), by simp, by simp, ?_, ?_⟩⟩
  · rw [empty_source, empty_union]
    exact hs
  · intro p
    simp [P.equal_mass p]
  · simpa using hm

variable {M}

theorem Pack.extend {n : ℕ} {Y : Event} (hy : Y ⊆ M.layer (n+1))
    (P : Partial W A B) (hs : P.source ⊆ M.fresh (n+1)) (ht : P.target ⊆ Y)
    (hm : ∀ p : Bias, (bern p).real Y ≤ (W.card + 1) * (bern p).real P.target)
    (q : M.Pack n (M.keep P.source P.source_meas).target) :
    Nonempty (M.Pack (n+1) Y) := by
  let D := M.keep P.source P.source_meas
  have hD : D.IsPart M := M.keep_part _
  have de : D.source = P.source := by
    rw [show D = M.keep P.source P.source_meas from rfl, keep_source,
      inter_eq_self_of_subset_right (hs.trans (M.fresh_succ_matched n))]
  have dl : D.target ⊆ M.layer n := M.target_of_fresh n _ hs
  let R := D.keepRight q.finish q.finish_meas
  have hr : R.IsPart D := D.keepRight_part _
  have rs : R.source ⊆ P.source := hr.source.trans de.subset
  have rt : R.target = q.finish := by
    rw [show R = D.keepRight q.finish q.finish_meas from rfl, keepRight_target,
      inter_eq_self_of_subset_right q.finish_sub]
  let S := P.keep R.source R.source_meas
  have hS : S.IsPart P := P.keep_part _
  have ss : S.source = R.source := by
    rw [show S = P.keep R.source R.source_meas from rfl, keep_source,
      inter_eq_self_of_subset_right rs]
  have st : S.target ⊆ Y := hS.target.trans ht
  have dt : Disjoint q.old.target R.target :=
    disjoint_sdiff_right.mono q.earlier (hr.target.trans dl)
  have ds : Disjoint q.new.source R.source :=
    disjoint_sdiff_right.mono q.reached (rs.trans hs)
  have qt : q.new.target ⊆ M.before (n+1) := by
    rw [q.ends]
    exact union_subset (q.earlier.trans (M.before_mono (by omega)))
      ((q.finish_sub.trans dl).trans diff_subset)
  have dt' : Disjoint q.new.target S.target :=
    disjoint_sdiff_right.mono qt (st.trans hy)
  have ds' : Disjoint q.new.source S.source := by rw [ss]; exact ds
  have mass (p : Bias) : (bern p).real q.finish = (bern p).real S.target := by
    rw [← S.equal_mass p, ss, R.equal_mass p, rt]
  refine ⟨⟨q.old.glue R (ds.mono_left q.retained) dt,
    q.new.glue S ds' dt', S.target, S.target_meas, st, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro π hπ
    exact union_subset (q.sub π hπ) ((hr.trans hD) π hπ)
  · rw [glue_source, glue_source, ss]
    exact union_subset_union q.retained (Subset.refl _)
  · rw [glue_source, glue_source, ss]
    refine union_subset (q.start.trans ?_) (show R.source ⊆ (q.old.source ∪ R.source) ∪ (A \ M.source) from ?_)
    · exact union_subset_union subset_union_left (Subset.refl _)
    · exact fun _ hx => Or.inl (Or.inr hx)
  · rw [glue_source, ss]
    exact union_subset (q.reached.trans (M.reach_mono (by omega)))
      ((rs.trans hs).trans (M.fresh_subset (n+1)))
  · rw [glue_target]
    exact union_subset (q.earlier.trans (M.before_mono (by omega)))
      ((hr.target.trans dl).trans diff_subset)
  · rw [glue_target, glue_target, q.ends, rt]
  · intro p
    rw [glue_source, measureReal_union ds' S.source_meas, S.equal_mass p, ← mass p,
      Nat.cast_succ, add_mul, one_mul]
    exact add_le_add (q.cost p) le_rfl
  · intro p
    have h1 : (bern p).real P.target = (bern p).real D.target := by
      rw [← P.equal_mass p, ← D.equal_mass p, de]
    have h2 : (bern p).real D.target ≤
        ((W.card : ℝ) + 1) ^ (n + 1) * (bern p).real q.finish := q.gain p
    rw [pow_succ' _ (n+1), mul_assoc, ← mass p]
    refine (hm p).trans ?_
    rw [h1]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)

theorem exists_pack (M : Partial W A B) (hA : MeasurableSet A) (n : ℕ) {Y : Event}
    (hY : MeasurableSet Y) (hy : Y ⊆ M.layer n) (hb : Y ⊆ B) :
    Nonempty (M.Pack n Y) := by
  induction n generalizing Y with
  | zero => exact M.pack_zero hA hY hy hb
  | succ n ih =>
    obtain ⟨P, hs, ht, hm⟩ := M.greedy_layer hA (n+1) hY hy hb
    let D := M.keep P.source P.source_meas
    obtain ⟨q⟩ := ih D.target_meas (M.target_of_fresh n _ hs) D.target_subset
    exact q.extend hy P hs ht hm

end Prognostics.Borel.Matching.Partial
