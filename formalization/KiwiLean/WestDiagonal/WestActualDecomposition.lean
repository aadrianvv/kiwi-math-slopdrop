import KiwiLean.WestDiagonal.WestActualTopEncoded
import KiwiLean.WestDiagonal.WestActualBlocks

namespace KiwiLean.Wave56_7

theorem westAllGapAccept (s : List Nat) :
    List.Forall₂ westGapAccept (List.replicate s.length none) s := by
  induction s with
  | nil => exact List.Forall₂.nil
  | cons a s ih => exact List.Forall₂.cons trivial ih

theorem westActual_decomposition {n : Nat} (hn : 8≤n) {w : List Nat}
    (hw : w∈westWordsFinset ((List.range' 1 n).toFinset)) {o : List Nat}
    (ho : o∈markerWords)
    (hO : (w.filter fun a => a ∈ westActualMarkers n) = o.map (westMarkDecode n)) :
    let ms := o.map (westMarkDecode n)
    let gs := westGapBlocks ms w
    gs.length=9 ∧ westAssemble ms gs=w ∧ ∀ g∈gs, ∀ a∈g, a∈westOrdinaryAlphabet n := by
  let ms := o.map (westMarkDecode n)
  have hP : ms.Perm (westActualMarkers n) := westMarkerWords_decoded hn ho
  have hnD := hP.nodup_iff.mpr (westActualMarkers_nodup n hn)
  have hD (a : Nat) (ha : a∈ms) : a∉westOrdinaryAlphabet n :=
    westActualMarkers_disj hn (hP.mem_iff.mp ha)
  have msAlpha : ms.toFinset = (westActualMarkers n).toFinset := by
    ext a
    simp [hP.mem_iff]
  have hw' : w∈westWordsFinset (westOrdinaryAlphabet n∪ms.toFinset) := by
    rwa [msAlpha,westActualMarkers_cover n hn]
  have hm : (w.filter fun a => a ∈ ms) = ms := by
    have H : (w.filter fun a => a ∈ ms) = (w.filter fun a => a∈westActualMarkers n) := by
      apply List.filter_congr
      intro a ha
      simp [hP.mem_iff]
    exact H.trans hO
  have HC := westAllGapAccept (westGapSizes ms w)
  have HK := westGappedWords_complete hnD hD hw' hm HC
  obtain ⟨hb,hG⟩ := westGappedWords_blocks hD HK
  have hL : ms.length=8 := by simpa [westActualMarkers] using hP.length_eq
  refine ⟨?_,hb,hG⟩
  change (westGapBlocks ms w).length=9
  rw [westGapBlocks_length,hL]

#print axioms westActual_decomposition
end KiwiLean.Wave56_7
