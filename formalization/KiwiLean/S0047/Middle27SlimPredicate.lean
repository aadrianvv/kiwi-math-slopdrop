import KiwiLean.S0047.Middle27SlimScan
import KiwiLean.S0047.Middle27SlimCut
import KiwiLean.S0047.Middle27SlimTableData
import KiwiLean.S0047.Middle27SlimRouteData
import KiwiLean.S0047.Middle27SlimColumns

namespace KiwiLean.S0047.FiniteCore.Slim27.TwentySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Seven Twist
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def cutA (K:ℕ):ℕ:=if K=2 then 2 else 3
def cutB (K:ℕ):ℕ:=if K=2 then 1 else 0
def rank3 (x y : ℕ) (l : List ℕ) : Bool :=
  match l with
  | z::u::v::zs => (List.range x).all fun t => decide (exactCutBound (table27.useAt x).ds t ≤
      min t (x-cutA x)+min t (y-cutB x)+min t (z-1)+min t (u-1)+min t (v-1)+(zs.map (min t)).sum)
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

def Covered : Prop := ∀ x y : ℕ, 2 ≤ x → x ≤ 12 → y ≤ x → 0 < y → x ≤ max 2 y+3 →
    ∃ hs, checked x y hs = true


end
end KiwiLean.S0047.FiniteCore.Slim27.TwentySeven
