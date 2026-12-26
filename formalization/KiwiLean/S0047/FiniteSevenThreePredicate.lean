import KiwiLean.S0047.FiniteSevenScan
import KiwiLean.S0047.FiniteTwistTable34

/-! Three extra arm cells. Besides the direct rank inequality and
one marked column, allow two marked columns, a two-row packet,
a three-column shift, and a short list of ordinary pieces. -/
namespace KiwiLean.S0047.FiniteCore.Seven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram ColumnLR ShortTail Twist Shape
set_option maxHeartbeats 300000

def Paired (rows : List ℕ) (d h : ℕ) (L : List (ℕ×ℕ)) : Prop :=
  let a := L.map Prod.fst
  let b := L.map Prod.snd
  let c := total L
  d ≤ 2 ∧ 0 < d ∧ Peak c rows.length ∧ profile c rows.length = rows ∧
  Peak a h ∧ 0 < see a 2 ∧ 2 ≤ see a 0 ∧ (2 ≤ see a 1 ∨ see a 0 ≠ 5) ∧
  profile a h ∉ BaseCert.Five.exceptions ∧
  b = (d+4)::(d+2)::b.tail.tail ∧ d+(d+b.tail.tail.sum) = 13 ∧ ∀ i ∈ b.tail.tail, i ≤ d

instance (rows : List ℕ) (d h : ℕ) (L : List (ℕ×ℕ)) :
    Decidable (Paired rows d h L) := by unfold Paired;dsimp only;infer_instance

def closeColumns : List (List ℕ) := [
  [8,8,8,8,2],
  [8,8,8,7,3],
  [8,8,8,6,4],
  [8,8,7,7,4],
  [8,8,8,5,5],
  [8,8,7,6,5],
  [8,7,7,7,5],
  [8,8,6,6,6],
  [8,7,7,6,6],
  [7,7,7,7,6],
  [8,8,8,8,1,1],
  [8,8,8,7,2,1],
  [8,8,8,6,3,1],
  [8,8,7,7,3,1],
  [8,8,8,5,4,1],
  [8,8,7,6,4,1],
  [8,7,7,7,4,1],
  [8,8,7,5,5,1],
  [8,8,6,6,5,1],
  [8,7,7,6,5,1],
  [7,7,7,7,5,1],
  [8,7,6,6,6,1],
  [7,7,7,6,6,1],
  [8,8,8,6,2,2],
  [8,8,7,7,2,2],
  [8,8,8,5,3,2],
  [8,8,7,6,3,2],
  [8,7,7,7,3,2],
  [8,8,8,4,4,2],
  [8,8,7,5,4,2],
  [8,8,6,6,4,2],
  [8,7,7,6,4,2],
  [7,7,7,7,4,2],
  [8,8,6,5,5,2],
  [8,7,7,5,5,2],
  [8,7,6,6,5,2],
  [7,7,7,6,5,2],
  [8,6,6,6,6,2],
  [7,7,6,6,6,2],
  [8,8,7,4,4,3],
  [8,8,6,5,4,3],
  [8,7,7,5,4,3],
  [8,7,6,6,4,3],
  [7,7,7,6,4,3],
  [8,8,5,5,5,3],
  [8,7,6,5,5,3],
  [7,7,7,5,5,3],
  [8,6,6,6,5,3],
  [7,7,6,6,5,3],
  [7,6,6,6,6,3],
  [8,8,6,4,4,4],
  [8,7,7,4,4,4],
  [8,8,5,5,4,4],
  [8,7,6,5,4,4],
  [7,7,7,5,4,4],
  [8,6,6,6,4,4],
  [7,7,6,6,4,4],
  [8,7,5,5,5,4],
  [8,6,6,5,5,4],
  [7,7,6,5,5,4],
  [7,6,6,6,5,4],
  [8,6,5,5,5,5],
  [7,7,5,5,5,5],
  [7,6,6,5,5,5],
  [8,8,8,7,1,1,1],
  [8,8,8,6,2,1,1],
  [8,8,7,7,2,1,1],
  [8,8,8,5,3,1,1],
  [8,8,7,6,3,1,1],
  [8,7,7,7,3,1,1],
  [8,8,8,4,4,1,1],
  [8,8,7,5,4,1,1],
  [8,8,6,6,4,1,1],
  [8,7,7,6,4,1,1],
  [7,7,7,7,4,1,1],
  [8,8,6,5,5,1,1],
  [8,7,7,5,5,1,1],
  [8,7,6,6,5,1,1],
  [7,7,7,6,5,1,1],
  [8,6,6,6,6,1,1],
  [7,7,6,6,6,1,1]]


def rank3 (x y : ℕ) (l : List ℕ) : Bool :=
  match l with
  | z::u::v::zs => (List.range x).all fun t => decide (exactCutBound table34.split.ds t ≤
      min t (x-3)+min t y+min t (z-1)+min t (u-1)+min t (v-1)+(zs.map (min t)).sum)
  | _ => false

def Listed (r : List ℕ) (k : ℕ) : Prop :=
  k < closeColumns.length ∧ Peak (closeColumns[k]!) r.length ∧ profile (closeColumns[k]!) r.length = r

instance (r : List ℕ) (k : ℕ) : Decidable (Listed r k) := by unfold Listed;infer_instance

def pass3 (x y : ℕ) (l : List ℕ) (q : Hint) : Bool :=
  if q.1 = 0 then rank3 x y l else
  if q.1 ≤ 3 then decide (Check 3 (x::y::l) q.1 q.2.1 q.2.2) else
  if q.1 = 4 then decide (Paired (x::y::l) 2 q.2.1 q.2.2) else
  if q.1 = 5 then decide (2 ≤ y ∧ l.length ≤ 7 ∧ readRow (x::y::l) 2 = 1) else
  if q.1 = 6 then decide (readRow (x::y::l) 3+2 ≤ readRow (x::y::l) 2) else
  decide (Listed (x::y::l) q.2.1)

def checked3 (x y : ℕ) (hs : List Hint) := scan (pass3 x y) (suffixes 34 x y) hs

end
end KiwiLean.S0047.FiniteCore.Seven
