import KiwiLean.R412.SearchMetadataAccessorCore
import KiwiLean.R412.SearchMetadataHostBoard
import Mathlib.Data.List.FinRange
import KiwiLean.R412.SearchStaticTollAlgebra
section
/-! ## SearchMetadataSparseCost -/
/-! Full finite price of the before/tie/pair tests; applies even when the
test returns false. Host-only loop bounds need no winning-route condition. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.Shape
open Adaptive StaticMeter ForestMeter
variable {h:ℕ} (b:Shape h) {X:Type}
def strictBill (d w c:ℕ):=c+c+(2*d+5)+(8*(w+d)+8)+5
def rigidBill (e d k w c u:ℕ):=u+(e*(strictBill d w c+strictBill d w c+3+7*k+9+3)+2)+2*k+5
theorem rigidRead_cost (es:List b.Cells) (r:b.Cells→b.Points (X:=X)→Half×ℕ) (tag:b.Points (X:=X)→b.Palette×ℕ)
    (d k w c u:ℕ) (R:∀e z,(r e z).1.cap≤w) (C:∀e z,(r e z).2≤c) (T:∀z,(tag z).2≤u)
    (e:b.Cells) (x:b.Points (X:=X)) (v:b.Nodes) :
    (b.rigidRead es r tag d k e x v).2≤rigidBill es.length d k w c u := by
  let col:=(tag x).1
  have P (f:b.Cells):(b.edgeRigid r d k e col x v f).2≤strictBill d w c+strictBill d w c+3+7*k+9 := by
    let y:b.Points (X:=X):=.inr (b.ownedEnd col f)
    have A:=(lessOffset_work d w c (r f x) (r f y) (R ..) (R ..) (C ..) (C ..))
    have Z:=(lessOffset_work d w c (r f y) (r f x) (R ..) (R ..) (C ..) (C ..))
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add A Z) _) _) 9
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (T x)
    (anyQ_work _ _ P es)) _) 5
theorem tiedRead_cost (vs:List b.Nodes) (es:List b.Cells) (r:b.Cells→b.Points (X:=X)→Half×ℕ)
    (tag:b.Points (X:=X)→b.Palette×ℕ) (d k w c u:ℕ) (R:∀e z,(r e z).1.cap≤w)
    (C:∀e z,(r e z).2≤c) (T:∀z,(tag z).2≤u)
    (e:b.Cells) (x y:b.Points (X:=X)) :
    (b.tiedRead vs es r tag d k e x y).2≤vs.length*(rigidBill es.length d k w c u+
      rigidBill es.length d k w c u+3+3)+2 :=
  anyQ_work _ _ (fun v=>Nat.add_le_add_right (Nat.add_le_add (b.rigidRead_cost es r tag d k w c u R C T e x v)
    (b.rigidRead_cost es r tag d k w c u R C T e y v)) 3) vs
theorem orderRead_cost [DecidableEq X] (r:b.Cells→b.Points (X:=X)→Half×ℕ)
    (d k w c:ℕ) (R:∀e z,(r e z).1.cap≤w) (C:∀e z,(r e z).2≤c)
    (e:b.Cells) (x y:b.Points (X:=X)) :
    (b.orderRead r d k e x y).2≤strictBill d w c+2*k+5 :=
  Nat.add_le_add_right (Nat.add_le_add_right (lessOffset_work d w c _ _ (R ..) (R ..) (C ..) (C ..)) _) 5
theorem pairRead_cost (g:b.Points (X:=X)→b.Points (X:=X)→Bool×ℕ) (tag:b.Points (X:=X)→b.Palette×ℕ)
    (k u v:ℕ) (T:∀z,(tag z).2≤u) (G:∀x y,(g x y).2≤v) (e:b.Cells) (x y:b.Points (X:=X)):
    (b.pairRead g tag k e x y).2≤v+u+u+4*k+7 :=
  Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (G x y) (T x)) (T y)) _) 7
#print axioms tiedRead_cost
#print axioms orderRead_cost
end KiwiLean.R412.Routing.Diagram.Search.Shape
end

section
/-! ## SearchMetadataLocalParts -/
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
  rw [E,b.spliceWords_ticks]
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
end

section
/-! ## SearchMetadataSparseGrowth -/
/-! Uniform fixed-host polynomial clocks for before, tied, pair, support,
and the forbidden mask observer. In particular no exponent depends on a
candidate's return value, graph, LP point or random bit tape. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Shape
variable {A:Type} {s:A→ℕ}
theorem sparse_query_growth (d k w c u v:A→ℕ) (es ns rays:ℕ)
    (D:VisitGrowth s d) (K:VisitGrowth s k) (W:VisitGrowth s w)
    (C:VisitGrowth s c) (U:VisitGrowth s u) (V:VisitGrowth s v) :
    VisitGrowth s (fun a=>strictBill (d a) (w a) (c a)+2*k a+5) ∧
    VisitGrowth s (fun a=>v a+u a+u a+4*k a+7) ∧
    VisitGrowth s (fun a=>ns*(rigidBill es (d a) (k a) (w a) (c a) (u a)+
      rigidBill es (d a) (k a) (w a) (c a) (u a)+3+3)+2) ∧
    VisitGrowth s (fun a=>u a+(u a+2*k a+5)+(rays*((farBill (d a) (w a) (c a)+2*k a+5)+3)+2)+6) := by
  let dd:Growing s:=⟨d,D⟩;let kk:Growing s:=⟨k,K⟩;let ww:Growing s:=⟨w,W⟩
  let cc:Growing s:=⟨c,C⟩;let uu:Growing s:=⟨u,U⟩;let vv:Growing s:=⟨v,V⟩
  let ex:Growing s:=⟨fun _=>es,VisitGrowth.const _⟩
  let nx:Growing s:=⟨fun _=>ns,VisitGrowth.const _⟩
  let rx:Growing s:=⟨fun _=>rays,VisitGrowth.const _⟩
  let p:=cc+cc+(2*dd+5)+(8*(ww+dd)+8)+5
  let q:=uu+(ex*(p+p+3+7*kk+9+3)+2)+2*kk+5
  let r:=cc+cc+(2*dd+5)+(2*dd+5)+(8*(ww+dd)+8)+(8*(ww+dd)+8)+7
  exact ⟨(p+2*kk+5).bound,(vv+uu+uu+4*kk+7).bound,(nx*(q+q+3+3)+2).bound,
    (uu+(uu+2*kk+5)+(rx*((r+2*kk+5)+3)+2)+6).bound⟩
#print axioms sparse_query_growth
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
end
