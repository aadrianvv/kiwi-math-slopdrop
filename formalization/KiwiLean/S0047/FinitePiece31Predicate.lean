import KiwiLean.S0047.FiniteSevenScan
import KiwiLean.S0047.FiniteTwistTable26
import KiwiLean.S0047.FiniteRoutes31

namespace KiwiLean.S0047.FiniteCore.ThirtyOne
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
  test (table31.useAt x).ds (slimA x) (slimB x) 2 x y l

def rotate (x y : ℕ) (l : List ℕ) :=
  match l with
  | [] => false
  | z::zs => small x z (y::zs)

def reserve (ds : List ℕ) (a b r x y : ℕ) (l : List ℕ) :=
  decide (a ≤ x ∧ b ≤ y ∧ r ≤ l.length) && test ds a b r x y l

def closeColumns : List (List ℕ) := [
  [8,8,8,7],
  [8,8,8,6,1],
  [8,8,7,7,1],
  [8,8,8,5,2],
  [8,8,7,6,2],
  [8,7,7,7,2],
  [9,9,7,3,3],
  [9,8,8,3,3],
  [9,9,6,4,3],
  [9,8,7,4,3],
  [8,8,8,4,3],
  [9,9,5,5,3],
  [9,7,7,5,3],
  [8,8,7,5,3],
  [8,7,7,6,3],
  [7,7,7,7,3],
  [9,9,5,4,4],
  [9,7,7,4,4],
  [8,8,7,4,4],
  [8,7,7,5,4],
  [9,6,6,6,4],
  [8,7,6,6,4],
  [7,7,7,6,4],
  [11,5,5,5,5],
  [10,6,5,5,5],
  [9,7,5,5,5],
  [8,8,5,5,5],
  [9,6,6,5,5],
  [8,7,6,5,5],
  [7,7,7,5,5],
  [8,6,6,6,5],
  [7,7,6,6,5],
  [7,6,6,6,6],
  [8,8,8,4,2,1],
  [7,7,7,7,2,1],
  [8,8,8,3,3,1],
  [8,7,7,5,3,1],
  [7,7,7,6,3,1],
  [8,7,7,4,4,1],
  [7,7,7,5,4,1],
  [8,6,6,6,4,1],
  [7,7,6,6,4,1],
  [9,6,5,5,5,1],
  [8,7,5,5,5,1],
  [8,6,6,5,5,1],
  [7,7,6,5,5,1],
  [7,6,6,6,5,1],
  [9,9,7,2,2,2],
  [9,8,8,2,2,2],
  [9,9,6,3,2,2],
  [9,8,7,3,2,2],
  [8,8,8,3,2,2],
  [9,9,5,4,2,2],
  [9,7,7,4,2,2],
  [8,8,7,4,2,2],
  [7,7,7,6,2,2],
  [9,9,5,3,3,2],
  [9,7,7,3,3,2],
  [8,8,7,3,3,2],
  [9,9,4,4,3,2],
  [7,7,7,5,3,2],
  [7,7,7,4,4,2],
  [9,5,5,5,5,2],
  [8,6,5,5,5,2],
  [7,7,5,5,5,2],
  [9,9,4,3,3,3],
  [8,7,7,3,3,3],
  [7,7,7,4,3,3],
  [8,5,5,5,5,3],
  [7,7,5,4,4,4],
  [8,8,8,2,2,2,1],
  [7,7,7,3,3,3,1],
  [7,7,7,4,2,2,2],
  [7,7,7,3,3,2,2]]

def Listed (r : List ℕ) (k : ℕ) : Prop :=
  k < closeColumns.length ∧ Peak (closeColumns[k]!) r.length ∧ profile (closeColumns[k]!) r.length = r

instance (r : List ℕ) (k : ℕ) : Decidable (Listed r k) := by unfold Listed;infer_instance


def Route (r : List ℕ) (k : ℕ) : Prop :=
  k < routeTable31.length ∧ 7 ≤ (routeTable31[k]!).sum ∧ patternFits (routeTable31[k]!) r

instance (r : List ℕ) (k : ℕ) : Decidable (Route r k) := by unfold Route;infer_instance


def pass (x y : ℕ) (l : List ℕ) (q : Hint) : Bool :=
  if q.1 = 0 then small x y l else
  if q.1 = 1 then rotate x y l else
  if q.1 = 2 then reserve [9,3,3,3,2] 6 1 4 x y l else
  if q.1 = 3 then reserve [9,3,3,3,2] 6 2 3 x y l else
  if q.1 = 4 then decide (Route (x::y::l) q.2.1) else
  if q.1 = 5 then decide (Listed (x::y::l) q.2.1) else
  reserve [9,4,4,3] 5 1 5 x y l

def checked (x y : ℕ) (hs : List Hint) := scan (pass x y) (suffixes 31 x y) hs

end
end KiwiLean.S0047.FiniteCore.ThirtyOne
