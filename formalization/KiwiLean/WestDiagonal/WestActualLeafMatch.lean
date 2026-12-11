import KiwiLean.WestDiagonal.WestProfileLeaves
import KiwiLean.WestDiagonal.WestGappedComplete

namespace KiwiLean.Wave56_7

def westCompleteGapState (L : List Nat) : Array (Option Nat) :=
  Array.ofFn (fun j : Fin 9 => some (min (L[j.val]?.getD 0) 3))

theorem westCompleteGapState_get (L : List Nat) {j : Nat} (h : j<9) :
    (westCompleteGapState L)[j]?.join = some (min (L[j]?.getD 0) 3) := by
  simp [westCompleteGapState,h]

theorem westCompleteGapState_match {p : Array (Option Nat)} {L : List Nat}
    (hp : p.size=9) (hL : L.length=9) :
    ProfileRefines p (westCompleteGapState L) ↔ List.Forall₂ westGapAccept p.toList L := by
  rw [List.forall₂_iff_get]
  refine ⟨fun h => ⟨by simp [hp,hL],?_⟩,?_⟩
  · intro j hj hj'
    have hJ : j<9 := by simpa [hL] using hj'
    have hJ' : j<p.size := by simpa [hp] using hJ
    change westGapAccept p[j] L[j]
    cases E : p[j] with
    | none => exact trivial
    | some c =>
      have H : p[j]?.join=some c := by simp [Array.getElem?_eq_getElem hJ',E]
      have S := h _ _ H
      rw [westCompleteGapState_get _ hJ,List.getElem?_eq_getElem hj'] at S
      exact Option.some.inj S
  · intro ⟨_,h⟩ j v hv
    have hJ' : j<p.size := by
      by_contra! h
      have E : p[j]?=none := by simp [h]
      simp [E] at hv
    have hJ : j<9 := by simpa [hp] using hJ'
    have hj : j<L.length := by simpa [hL] using hJ
    have H := h j (by simpa using hJ') hj
    change westGapAccept p[j] L[j] at H
    have hv' : p[j]=some v := by
      simpa [Array.getElem?_eq_getElem hJ'] using hv
    rw [hv'] at H
    rw [westCompleteGapState_get _ hJ,List.getElem?_eq_getElem hj]
    exact congrArg some H

#print axioms westCompleteGapState_match
end KiwiLean.Wave56_7
