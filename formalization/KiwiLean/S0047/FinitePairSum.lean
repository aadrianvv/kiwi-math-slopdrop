import KiwiLean.S0047.FiniteScanCharacter
import KiwiLean.S0047.FiniteDirectPieces

/-! A class sum for both signs at once. The pair-valued form shares
character evaluations and can be verified one block at a time. -/
namespace KiwiLean.S0047.FiniteCore.Pieces
open OAI.Saxl
noncomputable section

def scanShort (v c : List ℕ) :=
  if readRow v 0 < v.length then
    (-1:ℤ)^((rowCutType c).sum+(rowCutType c).card) * scanEndpoint (turnedRows v) c
  else scanEndpoint v c

theorem scanShort_eq : scanShort = shorterEndpoint := by
  unfold scanShort shorterEndpoint
  rw [scan_endpoint_eq]

def twoSigns (n : ℕ) (u v c : List ℕ) : ℤ × ℤ :=
  let z := rowCutType c
  let x := scanShort u c
  let y := scanShort u (quickFullRows n (z.bind (reducedPowerPiece 2)))
  let w := (classSize n z : ℤ)
  let t := scanShort v c
  (w * (x^2 + 1*y) * t, w * (x^2 + -1*y) * t)

private theorem component (A : List (ℤ × ℤ)) (q : Bool) :
    (if q then A.sum.1 else A.sum.2) = (A.map (fun p => if q then p.1 else p.2)).sum := by
  induction A with
  | nil => cases q <;>rfl
  | cons p A ih =>
    rw [List.sum_cons,List.map_cons,List.sum_cons,←ih]
    cases q <;>rfl

theorem pair_suffices {n : ℕ} {u v : List ℕ} {a b : ℤ}
    (terms : ((quickPartitionRows n n).map (twoSigns n u v)).sum = (a,b))
    (p : 0 < a) (q : 0 < b) : ∀ r : Bool, 0 < shortNumerator n u v r := by
  intro r
  have H := component ((quickPartitionRows n n).map (twoSigns n u v)) r
  rw [terms,List.map_map] at H
  unfold twoSigns at H
  rw [scanShort_eq] at H
  cases r
  · exact lt_of_lt_of_eq q H
  · exact lt_of_lt_of_eq p H

#print axioms pair_suffices
end
end KiwiLean.S0047.FiniteCore.Pieces
