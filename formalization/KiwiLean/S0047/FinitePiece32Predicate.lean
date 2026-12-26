import KiwiLean.S0047.FiniteSevenScan
import KiwiLean.S0047.FiniteTwistTable26
import KiwiLean.S0047.FiniteRoutes32

namespace KiwiLean.S0047.FiniteCore.ThirtyTwo
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive YoungDiagram Shape Seven Twist ColumnLR ShortTail
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def closeColumns : List (List ℕ) := [
  [8,8,8,8],
  [8,8,8,6,2],
  [8,8,8,5,3],
  [8,7,7,7,3],
  [8,8,8,4,4],
  [8,8,6,6,4],
  [8,7,7,6,4],
  [7,7,7,7,4],
  [8,7,6,6,5],
  [7,7,7,6,5],
  [8,6,6,6,6],
  [7,7,6,6,6],
  [7,7,7,7,3,1],
  [8,7,6,6,4,1],
  [7,7,7,6,4,1],
  [8,6,6,6,5,1],
  [7,7,6,6,5,1],
  [7,6,6,6,6,1],
  [8,8,8,4,2,2],
  [8,8,6,6,2,2],
  [7,7,7,7,2,2],
  [8,8,8,3,3,2],
  [7,7,7,6,3,2],
  [7,7,7,5,4,2],
  [8,6,6,6,4,2],
  [7,7,6,6,4,2],
  [7,6,6,6,5,2],
  [8,7,7,4,3,3],
  [7,7,7,5,3,3],
  [7,7,7,4,4,3],
  [8,6,6,4,4,4],
  [7,7,6,4,4,4],
  [7,7,7,4,3,3,1],
  [7,7,7,5,2,2,2],
  [8,6,6,6,2,2,2],
  [7,7,7,4,3,2,2],
  [7,7,7,3,3,3,2]]

def rank2 (x y : ℕ) (l : List ℕ) : Bool :=
  match l with
  | z::u::zs => (List.range x).all fun t => decide (exactCutBound (table32.useAt x).ds t ≤
      min t (x-slimA x)+min t (y-slimB x)+min t (z-1)+min t (u-1)+(zs.map (min t)).sum)
  | _ => false

def Listed (r : List ℕ) (k : ℕ) : Prop :=
  k < closeColumns.length ∧ Peak (closeColumns[k]!) r.length ∧ profile (closeColumns[k]!) r.length = r

instance (r : List ℕ) (k : ℕ) : Decidable (Listed r k) := by unfold Listed;infer_instance


def Route (r : List ℕ) (k : ℕ) : Prop :=
  k < routeTable32.length ∧ 8 ≤ (routeTable32[k]!).sum ∧ patternFits (routeTable32[k]!) r

instance (r : List ℕ) (k : ℕ) : Decidable (Route r k) := by unfold Route;infer_instance

def pass (x y : ℕ) (l : List ℕ) (q : Hint) : Bool :=
  if q.1 = 0 then rank2 x y l else
  if q.1 = 1 then decide (Route (x::y::l) q.2.1) else
  decide (Listed (x::y::l) q.2.1)

def checked (x y : ℕ) (hs : List Hint) := scan (pass x y) (suffixes 32 x y) hs

end
end KiwiLean.S0047.FiniteCore.ThirtyTwo
