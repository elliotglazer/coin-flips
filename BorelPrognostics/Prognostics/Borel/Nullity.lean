import Prognostics.Borel.NullGlobal
import Prognostics.Borel.Sparse

/-! # Universal nullity from the compression theorem on copies -/

namespace Prognostics.Borel

theorem interiorSparseCover : InteriorSparseCover := by
  intro p hp hp' E hE
  obtain ⟨M, s, hsub, hpiece⟩ := sparse_cover hp hp' hE
  refine ⟨M, hsub, fun i => ?_⟩
  obtain ⟨hm, hn, _, hc, hs⟩ := hpiece i
  exact ⟨hm, hn, s i, hc, hs⟩

variable {r : Ranking}

/-- Universal Bernoulli nullity can be checked on the induced rankings on
proper coordinate copies. -/
theorem SectionOrder.universalNullity_of_aux (hr : SectionOrder r)
    (haux : CopyNullity r) : UniversalNullity r :=
  hr.universal_of_copies haux interiorSparseCover

theorem SectionOrder.universalNullity_iff_copies (hr : SectionOrder r) :
    UniversalNullity r ↔ CopyNullity r :=
  ⟨UniversalNullity.copies, hr.universalNullity_of_aux⟩

end Prognostics.Borel
