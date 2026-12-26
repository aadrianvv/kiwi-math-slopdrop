import KiwiLean.S0047.FiniteTripleSlots
import KiwiLean.S0047.FiniteSevenScan
import KiwiLean.S0047.FiniteTwistTable26
import KiwiLean.S0047.FiniteRoutes33

namespace KiwiLean.S0047.FiniteCore.ThirtyThree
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
  test (table33.useAt x).ds (slimA x) (slimB x) 3 x y l

def rotate (x y : ℕ) (l : List ℕ) :=
  match l with
  | [] => false
  | z::zs => small x z (y::zs)

def supplies : List (ℕ × List ℕ) := [
  (4,[2,2,2,1,1]),
  (4,[2,2,2,2]),
  (4,[3,2,2,1]),
  (4,[3,3,2]),
  (4,[4,2,2]),
  (5,[3,3,1]),
  (6,[3,3]),
  (6,[4,2]),
  (6,[6])]

def Triple (r : List ℕ) (k : ℕ) : Prop :=
  k < supplies.length ∧ TripleCap.Slots [9,7,5] ((supplies[k]!).1::(supplies[k]!).2) r

instance (r : List ℕ) (k : ℕ) : Decidable (Triple r k) := by unfold Triple;infer_instance

def closeColumns : List (List ℕ) := [
  [9,7,7,7,3],
  [9,7,7,6,4],
  [8,7,7,7,4],
  [9,7,7,5,5],
  [10,6,6,6,5],
  [9,7,6,6,5],
  [8,7,7,6,5],
  [7,7,7,7,5],
  [9,6,6,6,6],
  [8,7,6,6,6],
  [7,7,7,6,6],
  [7,7,7,7,4,1],
  [9,6,6,6,5,1],
  [7,7,7,6,5,1],
  [8,6,6,6,6,1],
  [7,7,6,6,6,1],
  [7,7,7,7,3,2],
  [7,7,7,6,4,2],
  [11,5,5,5,5,2],
  [10,6,5,5,5,2],
  [9,7,5,5,5,2],
  [7,7,7,5,5,2],
  [7,7,7,6,3,3],
  [7,7,7,5,4,3],
  [7,7,6,6,4,3],
  [10,5,5,5,5,3],
  [7,7,7,4,4,4],
  [9,5,5,5,5,4],
  [8,6,5,5,5,4],
  [7,7,5,5,5,4],
  [7,6,6,5,5,4],
  [8,5,5,5,5,5],
  [7,6,5,5,5,5],
  [10,5,5,5,5,2,1],
  [7,5,5,5,5,5,1],
  [10,5,5,5,5,1,1,1]]

def Listed (r : List ℕ) (k : ℕ) : Prop :=
  k < closeColumns.length ∧ Peak (closeColumns[k]!) r.length ∧ profile (closeColumns[k]!) r.length = r

instance (r : List ℕ) (k : ℕ) : Decidable (Listed r k) := by unfold Listed;infer_instance


def Route (r : List ℕ) (k : ℕ) : Prop :=
  k < routeTable33.length ∧ 9 ≤ (routeTable33[k]!).sum ∧ patternFits (routeTable33[k]!) r

instance (r : List ℕ) (k : ℕ) : Decidable (Route r k) := by unfold Route;infer_instance


def pass (x y : ℕ) (l : List ℕ) (q : Hint) : Bool :=
  if q.1 = 0 then small x y l else
  if q.1 = 1 then rotate x y l else
  if q.1 = 2 then decide (Triple (x::y::l) q.2.1) else
  if q.1 = 4 then decide (Route (x::y::l) q.2.1) else
  decide (Listed (x::y::l) q.2.1)

def checked (x y : ℕ) (hs : List Hint) := scan (pass x y) (suffixes 33 x y) hs

end
end KiwiLean.S0047.FiniteCore.ThirtyThree
