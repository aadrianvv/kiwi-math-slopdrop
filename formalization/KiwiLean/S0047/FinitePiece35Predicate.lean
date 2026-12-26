import KiwiLean.S0047.FiniteTripleSlots
import KiwiLean.S0047.FiniteSevenScan
import KiwiLean.S0047.FiniteTwistTable34
import KiwiLean.S0047.FiniteRoutes35

namespace KiwiLean.S0047.FiniteCore.ThirtyFive
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

open Seven Twist ColumnLR ShortTail

def clipped (t : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | r,z::l => min t (z - (if 0 < r then 1 else 0)) + clipped t (r-1) l

def test (ds : List ℕ) (a b r x y : ℕ) (l : List ℕ) : Bool :=
  (List.range x).all fun t => decide (exactCutBound ds t ≤
      min t (x-a)+min t (y-b)+clipped t r l)

def small (x y : ℕ) (l : List ℕ) :=
  test (table35.useAt x).ds (slimA x) (slimB x) 4 x y l

def rotate (x y : ℕ) (l : List ℕ) :=
  match l with
  | [] => false
  | z::zs => small x z (y::zs)

def supplies : List (ℕ × List ℕ) := [
  (4,[2,2,2,1,1,1]),
  (4,[2,2,2,2,1]),
  (4,[3,3,2,1]),
  (4,[4,2,2,1]),
  (6,[3,3,1]),
  (6,[4,2,1]),
  (6,[6,1])]

def Triple (r : List ℕ) (k : ℕ) : Prop :=
  k < supplies.length ∧ TripleCap.Slots [10,7,5] ((supplies[k]!).1::(supplies[k]!).2) r

instance (r : List ℕ) (k : ℕ) : Decidable (Triple r k) := by unfold Triple;infer_instance

def closeColumns : List (List ℕ) := [
  [9,9,7,7,3],
  [8,8,8,8,3],
  [9,9,7,6,4],
  [10,7,7,7,4],
  [8,8,8,7,4],
  [9,9,7,5,5],
  [10,7,7,6,5],
  [8,8,8,6,5],
  [9,7,7,7,5],
  [8,8,7,7,5],
  [8,7,7,7,6],
  [7,7,7,7,7],
  [8,8,8,8,2,1],
  [8,8,8,7,3,1],
  [8,8,8,6,4,1],
  [8,8,7,7,4,1],
  [8,8,8,5,5,1],
  [8,7,7,7,5,1],
  [7,7,7,7,6,1],
  [9,7,7,7,3,2],
  [8,8,8,5,4,2],
  [13,5,5,5,5,2],
  [12,6,5,5,5,2],
  [11,7,5,5,5,2],
  [10,8,5,5,5,2],
  [9,9,5,5,5,2],
  [10,7,6,5,5,2],
  [9,7,7,5,5,2],
  [7,7,7,7,5,2],
  [8,8,8,4,4,3],
  [8,8,7,5,4,3],
  [7,7,7,7,4,3],
  [12,5,5,5,5,3],
  [10,7,5,5,5,3],
  [8,7,7,5,5,3],
  [8,8,7,4,4,4],
  [8,7,7,5,4,4],
  [11,5,5,5,5,4],
  [9,7,5,5,5,4],
  [8,8,5,5,5,4],
  [7,7,7,5,5,4],
  [10,5,5,5,5,5],
  [9,6,5,5,5,5],
  [8,7,5,5,5,5],
  [7,7,6,5,5,5],
  [8,8,8,6,2,2,1],
  [12,5,5,5,5,2,1],
  [10,7,5,5,5,2,1],
  [9,5,5,5,5,5,1],
  [7,7,5,5,5,5,1],
  [9,9,9,2,2,2,2],
  [8,8,8,4,3,2,2],
  [8,5,5,5,5,5,2],
  [7,6,5,5,5,5,2],
  [7,5,5,5,5,5,3],
  [7,5,5,5,5,5,2,1],
  [9,9,7,2,2,2,2,2],
  [8,8,8,2,2,2,2,2,1],
  [9,9,5,2,2,2,2,2,2],
  [18,2,2,2,2,2,2,2,2,1],
  [16,4,2,2,2,2,2,2,2,1],
  [13,7,2,2,2,2,2,2,2,1],
  [12,8,2,2,2,2,2,2,2,1],
  [11,9,2,2,2,2,2,2,2,1],
  [10,10,2,2,2,2,2,2,2,1],
  [17,2,2,2,2,2,2,2,2,2],
  [16,3,2,2,2,2,2,2,2,2],
  [15,4,2,2,2,2,2,2,2,2],
  [14,5,2,2,2,2,2,2,2,2],
  [12,7,2,2,2,2,2,2,2,2],
  [11,8,2,2,2,2,2,2,2,2],
  [10,9,2,2,2,2,2,2,2,2],
  [14,4,3,2,2,2,2,2,2,2],
  [9,9,3,2,2,2,2,2,2,2],
  [16,2,2,2,2,2,2,2,2,2,1],
  [14,4,2,2,2,2,2,2,2,2,1],
  [11,7,2,2,2,2,2,2,2,2,1],
  [10,8,2,2,2,2,2,2,2,2,1],
  [9,9,2,2,2,2,2,2,2,2,1],
  [15,2,2,2,2,2,2,2,2,2,2],
  [14,3,2,2,2,2,2,2,2,2,2],
  [13,4,2,2,2,2,2,2,2,2,2],
  [12,5,2,2,2,2,2,2,2,2,2],
  [10,7,2,2,2,2,2,2,2,2,2],
  [12,4,3,2,2,2,2,2,2,2,2],
  [14,2,2,2,2,2,2,2,2,2,2,1],
  [12,4,2,2,2,2,2,2,2,2,2,1],
  [8,8,2,2,2,2,2,2,2,2,2,1],
  [13,2,2,2,2,2,2,2,2,2,2,2],
  [12,3,2,2,2,2,2,2,2,2,2,2],
  [11,4,2,2,2,2,2,2,2,2,2,2],
  [10,5,2,2,2,2,2,2,2,2,2,2],
  [10,4,3,2,2,2,2,2,2,2,2,2],
  [12,2,2,2,2,2,2,2,2,2,2,2,1],
  [10,4,2,2,2,2,2,2,2,2,2,2,1],
  [11,2,2,2,2,2,2,2,2,2,2,2,2],
  [10,3,2,2,2,2,2,2,2,2,2,2,2],
  [10,2,2,2,2,2,2,2,2,2,2,2,2,1],
  [9,2,2,2,2,2,2,2,2,2,2,2,2,2],
  [8,2,2,2,2,2,2,2,2,2,2,2,2,2,1],
  [7,2,2,2,2,2,2,2,2,2,2,2,2,2,2]]

def Listed (r : List ℕ) (k : ℕ) : Prop :=
  k < closeColumns.length ∧ Peak (closeColumns[k]!) r.length ∧ profile (closeColumns[k]!) r.length = r

instance (r : List ℕ) (k : ℕ) : Decidable (Listed r k) := by unfold Listed;infer_instance


def Route (r : List ℕ) (k : ℕ) : Prop :=
  k < routeTable35.length ∧ ((routeTable35[k]!).sum = 6 ∨ 11 ≤ (routeTable35[k]!).sum) ∧ patternFits (routeTable35[k]!) r

instance (r : List ℕ) (k : ℕ) : Decidable (Route r k) := by unfold Route;infer_instance


def pass (x y : ℕ) (l : List ℕ) (q : Hint) : Bool :=
  if q.1 = 0 then small x y l else
  if q.1 = 1 then rotate x y l else
  if q.1 = 2 then decide (Triple (x::y::l) q.2.1) else
  if q.1 = 4 then decide (Route (x::y::l) q.2.1) else
  decide (Listed (x::y::l) q.2.1)

def checked (x y : ℕ) (hs : List Hint) := scan (pass x y) (suffixes 35 x y) hs

end
end KiwiLean.S0047.FiniteCore.ThirtyFive
