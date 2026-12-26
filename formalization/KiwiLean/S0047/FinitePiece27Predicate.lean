import KiwiLean.S0047.FiniteSevenScan
import KiwiLean.S0047.FiniteTwistTable26
import KiwiLean.S0047.FiniteRoutes27

namespace KiwiLean.S0047.FiniteCore.TwentySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive YoungDiagram Shape Seven Twist ColumnLR ShortTail
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def closeColumns : List (List ℕ) := [
  [7,7,7,6],
  [7,7,7,5,1],
  [7,7,7,4,2],
  [7,7,6,5,2],
  [7,7,7,3,3],
  [7,7,6,4,3],
  [7,7,5,5,3],
  [7,7,5,4,4],
  [8,5,5,5,4],
  [7,6,5,5,4],
  [7,5,5,5,5],
  [7,7,7,4,1,1],
  [7,7,7,3,2,1],
  [7,7,5,5,2,1],
  [7,7,5,4,3,1],
  [8,5,5,5,3,1],
  [10,4,4,4,4,1],
  [9,5,4,4,4,1],
  [8,6,4,4,4,1],
  [7,7,4,4,4,1],
  [8,5,5,4,4,1],
  [7,5,5,5,4,1],
  [7,7,7,2,2,2],
  [7,7,6,3,2,2],
  [7,7,5,4,2,2],
  [8,5,5,5,2,2],
  [7,6,5,5,2,2],
  [7,7,5,3,3,2],
  [8,5,5,4,3,2],
  [7,5,5,5,3,2],
  [9,4,4,4,4,2],
  [8,5,4,4,4,2],
  [7,5,5,4,4,2],
  [8,5,5,3,3,3],
  [7,4,4,4,4,4],
  [7,7,7,3,1,1,1],
  [7,7,7,2,2,1,1],
  [7,5,5,5,2,2,1],
  [7,5,5,4,2,2,2]]

def rank3 (x y : ℕ) (l : List ℕ) : Bool :=
  match l with
  | z::u::v::zs => (List.range x).all fun t => decide (exactCutBound (table27.useAt x).ds t ≤
      min t (x-slimA x)+min t (y-slimB x)+min t (z-1)+min t (u-1)+min t (v-1)+(zs.map (min t)).sum)
  | _ => false

def Listed (r : List ℕ) (k : ℕ) : Prop :=
  k < closeColumns.length ∧ Peak (closeColumns[k]!) r.length ∧ profile (closeColumns[k]!) r.length = r

instance (r : List ℕ) (k : ℕ) : Decidable (Listed r k) := by unfold Listed;infer_instance


def Route (r : List ℕ) (k : ℕ) : Prop :=
  k < routeTable27.length ∧ patternFits (routeTable27[k]!) r

instance (r : List ℕ) (k : ℕ) : Decidable (Route r k) := by unfold Route;infer_instance

def edge : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,1]

def pass (x y : ℕ) (l : List ℕ) (q : Hint) : Bool :=
  if q.1 = 0 then rank3 x y l else
  if q.1 = 1 then decide (Route (x::y::l) q.2.1) else
  if q.1 = 2 then decide (Listed (x::y::l) q.2.1) else
  decide (x::y::l = edge)

def checked (x y : ℕ) (hs : List Hint) := scan (pass x y) (suffixes 27 x y) hs

end
end KiwiLean.S0047.FiniteCore.TwentySeven
