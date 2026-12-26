import KiwiLean.S0047.FinitePiece43Plans
import KiwiLean.S0047.FiniteTripleListSlots
import KiwiLean.S0047.FiniteSevenScan
import KiwiLean.S0047.FiniteTwistTable43
import KiwiLean.S0047.FiniteRoutes43

namespace KiwiLean.S0047.FiniteCore.FortyThree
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
  test (table43.useAt x).ds (slimA x) (slimB x) 3 x y l

def rotate (x y : ℕ) (l : List ℕ) :=
  match l with
  | [] => false
  | z::zs => small x z (y::zs)

def supplies : List (List ℕ × ℕ × List ℕ) := [
  ([10,3,3,2,6,10],6,[2,1]),
  ([10,4,4,6,10],5,[1,1,1,1]),
  ([10,4,4,6,10],5,[2,1,1]),
  ([10,8,6,10],4,[2,2,1])]

def Triple (r : List ℕ) (k : ℕ) : Prop :=
  k < supplies.length ∧ TripleCap.listSlots (supplies[k]!).1 ((supplies[k]!).2.1::(supplies[k]!).2.2) r = true

instance (r : List ℕ) (k : ℕ) : Decidable (Triple r k) := by unfold Triple;infer_instance

def selected (x k : ℕ) : Pieces.Recipe :=
  (((plans[x]?).getD [])[k]?).getD (.leaf 0)

def Route (r : List ℕ) (k : ℕ) : Prop :=
  k < routeTable43.length ∧ ((routeTable43[k]!).sum = 13 ∨ (routeTable43[k]!).sum = 15 ∨ 18 ≤ (routeTable43[k]!).sum) ∧ patternFits (routeTable43[k]!) r

instance (r : List ℕ) (k : ℕ) : Decidable (Route r k) := by unfold Route;infer_instance


def pass (x y : ℕ) (l : List ℕ) (q : Hint) : Bool :=
  if q.1 = 0 then small x y l else
  if q.1 = 1 then rotate x y l else
  if q.1 = 2 then decide (Triple (x::y::l) q.2.1) else
  if q.1 = 4 then decide (Route (x::y::l) q.2.1) else
  (selected x q.2.1).verify tiles (finiteSourceRows 33) (x::y::l)

def checked (x y : ℕ) (hs : List Hint) := scan (pass x y) (suffixes 43 x y) hs

end
end KiwiLean.S0047.FiniteCore.FortyThree
