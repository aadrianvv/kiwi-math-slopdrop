import KiwiLean.WestDiagonal.WestProfileMonomial

namespace KiwiLean.Wave56_7

open Polynomial
local notation "R" => Polynomial ℝ
local notation "P" => PowerSeries R

def westGapLeft (p : Option Nat) (o : List Nat) (j : Nat) : Option Nat :=
  match j with
  | 0 => p
  | j+1 => o[j]?

theorem westGapFunctions_indexed (p : Option Nat) (o : List Nat) (cs : List (Option Nat))
    (hL : cs.length=o.length+1) :
    westGapFunctions p o cs =
      (List.range cs.length).map (fun j => westWeightGap (westGapLeft p o j) o[j]? cs[j]?.join) := by
  induction o generalizing p cs with
  | nil =>
    obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp hL
    rfl
  | cons a o ih =>
    cases cs with
    | nil => simp at hL
    | cons c cs =>
      have h := ih (some a) cs (by
        simp only [List.length_cons] at hL
        omega)
      rw [westGapFunctions,h]
      have E : List.range (c::cs).length = 0 :: (List.range cs.length).map (·+1) := by
        exact List.range_succ_eq_map
      rw [E,List.map_cons,List.map_map]
      congr 1
      apply List.map_congr_left
      intro j _
      cases j <;> rfl

theorem westEncodedProfileSeries_indexed {o : List Nat} {p : Array (Option Nat)}
    (ho : o.length=8) (hp : p.size=9) :
    westEncodedProfileSeries (o,p) =
      ((List.range 9).map (fun j => westWeightEGF (westWeightGap
        (if j>0 then o[j-1]? else none) o[j]? p[j]?.join))).prod := by
  have H : p.toList.length=o.length+1 := by simp [hp,ho]
  unfold westEncodedProfileSeries
  rw [westGapFunctions_indexed _ _ _ H,List.map_map]
  have E : p.toList.length = 9 := by simpa using hp
  rw [E]
  apply congrArg List.prod
  apply List.map_congr_left
  intro j hj
  change westWeightEGF (westWeightGap (westGapLeft none o j) o[j]? p.toList[j]?.join) =
    westWeightEGF (westWeightGap (if j>0 then o[j-1]? else none) o[j]? p[j]?.join)
  have hLeft : westGapLeft none o j = (if j>0 then o[j-1]? else none) := by
    cases j <;> simp [westGapLeft]
  have hGet : p.toList[j]? = p[j]? := Array.getElem?_toList
  simp only [hLeft,hGet]

#print axioms westEncodedProfileSeries_indexed
end KiwiLean.Wave56_7
