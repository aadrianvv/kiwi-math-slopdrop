import KiwiLean.R412.SearchStaticTermLists
/-! Raw physical observations shared by the sparse LP compiler and the
printed geometry. This interface is only input to the generic evaluator:
the fixed-host instantiation must provide the actual observers. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.SparseMeter
open Adaptive
variable {X I E L:Type} {n:E→ℕ} {m N:ℕ}
structure Ports (X I E L:Type) (n:E→ℕ) where
  graph : X→X→Bool×ℕ
  paired : E→X→X→Bool×ℕ
  tied : E→X→X→Bool×ℕ
  ordered : E→X→X→Bool×ℕ
  live : Option E→I×X×X→Bool×ℕ
  site : (e:E)→Fin (n e+1)→X×ℕ
  route : X→X→Option L→Bool×ℕ
  pieces : X→X→Option L→List (E×X×X)×ℕ
  labels : List I
  anchor : I→X×ℕ
def partsList (p:Parts X E) := (List.finRange p.n).map (fun i=>(p.edge i,p.src i,p.dst i))
structure Truth [DecidableEq X] [DecidableEq I] (p:Ports X I E L n) (T:RawMatrix X I L E n) : Prop where
  graph : ∀x y,(p.graph x y).1=T.graph x y
  paired : ∀e x y,(p.paired e x y).1=T.paired e x y
  tied : ∀e x y,(p.tied e x y).1=T.tied e x y
  ordered : ∀e x y,(p.ordered e x y).1=T.ordered e x y
  live : ∀t,(p.live none t).1=T.active T.points t
  swing : ∀e t,(p.live (some e) t).1=T.active (fun i=>T.points i∩T.support e) t
  site : ∀e j,(p.site e j).1=T.site e j
  route : ∀x y l,(p.route x y l).1=T.route x y l
  pieces : ∀x y l,T.route x y l=true→(p.pieces x y l).1=partsList (T.parts x y l)
  labels : p.labels=T.labels
  anchor : ∀i,(p.anchor i).1=T.z i
structure Caps (p:Ports X I E L n) (w:ℕ) : Prop where
  graph : ∀x y,(p.graph x y).2≤w
  paired : ∀e x y,(p.paired e x y).2≤w
  tied : ∀e x y,(p.tied e x y).2≤w
  ordered : ∀e x y,(p.ordered e x y).2≤w
  live : ∀e t,(p.live e t).2≤w
  site : ∀e j,(p.site e j).2≤w
  route : ∀x y l,(p.route x y l).2≤w
  pieces : ∀x y l,(p.route x y l).1=true→(p.pieces x y l).1.length≤w ∧ (p.pieces x y l).2≤w
  labels : p.labels.length≤w
  anchor : ∀i,(p.anchor i).2≤w
def bare (j:Fin m) : Ref m:=(j,m+3)
def baseRef (f:RawMatrix.Columns X I n N→Ref m) (j:Fin (N+1)) (x y:X) := f (.inl (.inl (.inl (j,x,y))))
def extraRef (f:RawMatrix.Columns X I n N→Ref m) (j i:Fin (N+1)) (z x y:X) := f (.inl (.inl (.inr (j,i,z,x,y))))
def keyRef (f:RawMatrix.Columns X I n N→Ref m) (j:Fin (N+1)) (s:Option (Fin (N+1)×X)) (a:I) := f (.inl (.inr (j,s,a)))
def edgeRef (f:RawMatrix.Columns X I n N→Ref m) (j:Fin (N+1)) (e:E) (x y:X) := f (.inr (j,⟨e,.inl (x,y)⟩))
def scalarRef (f:RawMatrix.Columns X I n N→Ref m) (j:Fin (N+1)) (e:E) (i:Fin (n e+1)) (x:X) := f (.inr (j,⟨e,.inr (i,.inl x)⟩))
def oscRef (f:RawMatrix.Columns X I n N→Ref m) (j:Fin (N+1)) (e:E) (i:Fin (n e+1)) (a:I) := f (.inr (j,⟨e,.inr (i,.inr a)⟩))
theorem edgeRef_val (f:RawMatrix.Columns X I n N→Ref m) (J:RawMatrix.Columns X I n N ↪ Fin m)
    (ok:∀i,(f i).1=J i) (j:Fin (N+1)) (e:E) (x y:X) :
    (edgeRef f j e x y).1=Ruler.dis (RawMatrix.axes J j e) x y := ok _
#print axioms edgeRef_val
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.SparseMeter

