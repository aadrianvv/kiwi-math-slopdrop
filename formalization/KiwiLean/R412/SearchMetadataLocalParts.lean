import KiwiLean.R412.SearchMetadataHostBoard
import Mathlib.Data.List.FinRange
/-! All optional local routes, including geometrically inconsistent ones,
have real, ordered occurrence lists. The table keys involve only host
palette and peg names and two literal source placeholders. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 320000
namespace KiwiLean.R412.Routing.Diagram.Search.Shape
open Adaptive ForestMeter
variable {h:ℕ} (b:Shape h) {X:Type}
abbrev LocalKey := b.Palette×b.Points (X:=Bool)×b.Points (X:=Bool)×Option b.RawRays
noncomputable def localTemplate (k:b.LocalKey) : ChartWord (b.Points (X:=Bool)) b.Cells :=
  b.chartTemplate k.1 k.2.1 k.2.2.1 (localRoute k.2.2.2)
noncomputable def localBook := Finset.univ.toList.map (fun k:b.LocalKey=>(k,b.localTemplate k))
def localRead (o:X) (tab:List (b.LocalKey×ChartWord (b.Points (X:=Bool)) b.Cells))
    (tag:b.Points (X:=X)→b.Palette×ℕ) (k:ℕ) (x y:b.Points (X:=X)) (l:Option b.RawRays) :=
  let t:=tag x;let z:=pegRead [] (t.1,b.token false x,b.token true y,l) tab
  let a:=b.spliceWords o x y z.1 k
  (a.1,t.2+z.2*(k+1)+a.2+6)
theorem localRead_val (o:X) (tag:b.Points (X:=X)→b.Palette×ℕ) (k:ℕ) (x y:b.Points (X:=X)) (l:Option b.RawRays) :
    (b.localRead o b.localBook tag k x y l).1=b.standardWords.localWord (fun z=>(tag z).1) x y l := by
  let a:b.LocalKey:=((tag x).1,b.token false x,b.token true y,l)
  have E:(pegRead [] a b.localBook).1=b.localTemplate a:=
    pegRead_on [] _ _ a (Finset.mem_toList.mpr (Finset.mem_univ _))
  change (b.spliceWords o x y (pegRead [] a b.localBook).1 k).1=_
  rw [E];apply (b.spliceWords_actual o x y (fun z=>(tag z).1) (localRoute l) k).trans
  cases l <;>rfl
noncomputable def localShelf (h:ℕ):=Finset.univ.sup
  (fun b:Shape h=>b.localBook.length+Finset.univ.sup (fun k:b.LocalKey=>(b.localTemplate k).length))
theorem localRead_work (o:X) (tag:b.Points (X:=X)→b.Palette×ℕ) (k u:ℕ) (T:∀z,(tag z).2≤u)
    (x y:b.Points (X:=X)) (l:Option b.RawRays) :
    (b.localRead o b.localBook tag k x y l).2≤u+(3*localShelf h+1)*(k+1)+(4*localShelf h+1)*(k+1)+4+6 := by
  let a:b.LocalKey:=((tag x).1,b.token false x,b.token true y,l)
  have E:(pegRead [] a b.localBook).1=b.localTemplate a:=
    pegRead_on [] _ _ a (Finset.mem_toList.mpr (Finset.mem_univ _))
  have B:b.localBook.length+Finset.univ.sup (fun k:b.LocalKey=>(b.localTemplate k).length)≤localShelf h :=
    Finset.le_sup (f:=fun q:Shape h=>q.localBook.length+Finset.univ.sup (fun t:q.LocalKey=>(q.localTemplate t).length))
      (Finset.mem_univ b)
  have H:(b.localTemplate a).length≤Finset.univ.sup (fun k:b.LocalKey=>(b.localTemplate k).length):=Finset.le_sup (f:=fun k:b.LocalKey=>(b.localTemplate k).length) (Finset.mem_univ a)
  have A:=(pegRead_work [] a b.localBook).trans (show 3*b.localBook.length+1≤3*localShelf h+1 by omega)
  dsimp only [localRead]
  change (tag x).2+(pegRead [] a b.localBook).2*(k+1)+(b.spliceWords o x y (pegRead [] a b.localBook).1 k).2+6≤_
  rw [E,b.spliceWords_work]
  have C:4*(b.localTemplate a).length+1≤4*localShelf h+1:=by omega
  have P:=Nat.mul_le_mul_right (k+1) C;have Q:=Nat.mul_le_mul_right (k+1) A;have V:=T x;omega
def localRouteRead (tag:b.Points (X:=X)→b.Palette×ℕ) (k:ℕ) (x y:b.Points (X:=X)) (l:Option b.RawRays) :=
  let u:=tag x;let v:=tag y
  let bit:=match l with | none=>decide (u.1=v.1) | some a=>decide (b.ends.src a=u.1∧b.ends.dst a=v.1)
  (bit,u.2+v.2+2*k+6)
theorem localRouteRead_val (tag:b.Points (X:=X)→b.Palette×ℕ) (k:ℕ) (x y:b.Points (X:=X)) (l:Option b.RawRays) :
    (b.localRouteRead tag k x y l).1=b.routeRead (fun z=>(tag z).1) x y l := by cases l <;>rfl
theorem part_order_exact (tag:b.Points (X:=X)→b.Palette) (x y:b.Points (X:=X)) (l:Option b.RawRays) :
    let p:=b.standardWords.parts tag x y l
    b.standardWords.localWord tag x y l=(List.finRange p.n).map (fun i=>(p.edge i,p.src i,p.dst i)) := by
  let w:=b.standardWords.localWord tag x y l
  change w=(List.finRange w.length).map w.get
  rw [←List.ofFn_eq_map,List.ofFn_get]
#print axioms localRead_val
#print axioms part_order_exact
#print axioms localRead_work
end KiwiLean.R412.Routing.Diagram.Search.Shape
