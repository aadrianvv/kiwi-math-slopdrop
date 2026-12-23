import KiwiLean.R412.SearchTapeStripRows
import KiwiLean.R412.SearchTapeSignalFields

/-! Join the two *actual* selected ruler nets to the original normalized
edge metric, pulse and terminal board vector. The caller supplies only
the static row data (labels/addresses/rail samples), never a strip score. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Adaptive Bump.Exact
variable {X I E L : Type} {N m M : ℕ} {n:E→ℕ}

def lambdaWord (M:ℕ) (b:QRead):=bookOp .divide
  (bookOp .divide (bookNat 1) (bookOp .times (bookNat 100) (textNat M)))
  (bookOp .times (bookNat 100000) b)

def stepWord (M:ℕ) (b:QRead) (large:Bool):QRead:=
  if large then bookOp .times (bookNat 1000) (lambdaWord M b)
  else bookOp .divide (lambdaWord M b) (bookOp .times (bookNat 10) b)

theorem lambdaWord_read (T:Tables X I L E N m n) (M:ℕ) (b:QRead) (B:GoodRead b T.b) :
    GoodRead (lambdaWord M b) (T.lambda M) :=
  goodOp .divide (goodOp .divide (goodLit 1) (goodOp .times (goodLit 100)
    ⟨(textNat_read M).1,(textNat_read M).2.1⟩)) (goodOp .times (goodLit 100000) B)

theorem stepWord_read (T:Tables X I L E N m n) (M:ℕ) (b:QRead) (B:GoodRead b T.b) (u:Bool) :
    GoodRead (stepWord M b u) (T.spacing M u) := by
  cases u with
  | false=>exact goodOp .divide (lambdaWord_read T M b B) (goodOp .times (goodLit 10) B)
  | true=>exact goodOp .times (goodLit 1000) (lambdaWord_read T M b B)

structure FacePage (X I E:Type) (N m:ℕ) (n:E→ℕ) where
  face : Fin (N+1)→∀e,RailFace X I (n e) m
  weights : I→QRead
  marked : E→I→X→Bool×ℕ
  source : List X
  labels : E→List I
  scale : Fin (N+1)→QRead
  bound : QRead
  base : QRead

def FacePage.atSpacing (p:FacePage X I E N m n) (M:ℕ) (y:TapeRow m) (j:Fin (N+1)) (e:E)
    (u:Bool) (x z:X) :=
  let v:=stepWord M p.bound u;let s:=p.scale j
  let d:=(p.face j e).direction y p.weights (p.marked e) p.source (p.labels e) s.1 v.1 p.base.1 x z
  (d.1,d.2+v.2+s.2+p.base.2+5)

def FacePage.part (p:FacePage X I E N m n) (M:ℕ) (y:TapeRow m) (j:Fin (N+1)) (e:E)
    (u:Bool) (x:X) :=
  let v:=stepWord M p.bound u;let s:=p.scale j
  let a:=(p.face j e).directTotal y p.weights (p.marked e) p.source (p.labels e) s.1 v.1 p.base.1 x
  (a.1,a.2+v.2+s.2+p.base.2+5)

def FacePage.normalized (p:FacePage X I E N m n) (M:ℕ) (y:TapeRow m) (j:Fin (N+1)) (e:E)
    (x z:X) :=bookOp .max (p.atSpacing M y j e false x z) (p.atSpacing M y j e true x z)

structure FacePage.Reads [DecidableEq X] (p:FacePage X I E N m n) (T:Tables X I L E N m n) (y:TapeRow m) : Prop where
  face : ∀j e,(p.face j e).Reads y (T.strip y.point j e)
  source : ∀x,x∈p.source
  nodup : ∀e,(p.labels e).Nodup
  labels : ∀e i,i∈p.labels e ↔ i∈(T.labels.onEdge (T.support e)).labels
  weights : ∀e i,i∈p.labels e→GoodRead (p.weights i) ((T.labels.onEdge (T.support e)).mass i)
  member : ∀e i,i∈p.labels e→∀x,(p.marked e i x).1=true ↔ x∈(T.labels.onEdge (T.support e)).points i
  scale : ∀j,GoodRead (p.scale j) (T.scale j)
  bound : GoodRead p.bound T.b
  base : GoodRead p.base T.K

theorem FacePage.netValues [DecidableEq X] (p:FacePage X I E N m n) (T:Tables X I L E N m n) (M:ℕ) (y:TapeRow m)
    (ok:y.ok) (H:p.Reads T y) (j:Fin (N+1)) (e:E) (u:Bool) (x z:X) :
    GoodRead (p.atSpacing M y j e u x z) ((T.strip y.point j e).peak (T.labels.onEdge (T.support e))
      (T.scale j) (T.spacing M u) T.K x z) ∧ GoodRead (p.part M y j e u x) (T.part M y.point e j u x) := by
  let ε:=stepWord M p.bound u
  have V:=stepWord_read T M p.bound H.bound u
  have K:=(p.face j e).numerics_read y (T.strip y.point j e) (H.face j e) ok
    (T.labels.onEdge (T.support e)) p.weights (p.marked e) p.source (p.labels e) (p.scale j).1 ε.1
    p.base.1 V.1 H.base.1 (H.nodup e) (H.labels e) H.source (H.weights e) (H.member e) x z
  change (_ ∧ _=_) ∧ (_ ∧ _=_) at K
  rw [(H.scale j).2,V.2,H.base.2] at K
  exact K

theorem FacePage.normalized_read [DecidableEq X] (p:FacePage X I E N m n) (T:Tables X I L E N m n)
    (M:ℕ) (y:TapeRow m) (ok:y.ok) (H:p.Reads T y) (j:Fin (N+1)) (e:E) (x z:X) :
    GoodRead (p.normalized M y j e x z) (T.normalized M y.point j e x z) :=
  goodOp .max (p.netValues T M y ok H j e false x z).1 (p.netValues T M y ok H j e true x z).1

def vectorWord (rad:E→X→QRead) (normalized:Fin (N+1)→E→X→X→QRead) :
    Option (Fin (N+1))→E→X→X→QRead
  | none,e,x,z=>absoluteGap (rad e x) (rad e z)
  | some j,e,x,z=>normalized j e x z

theorem vectorWord_read [DecidableEq X] (T:Tables X I L E N m n) (M:ℕ) (y:TapeRow m)
    (p:FacePage X I E N m n) (ok:y.ok) (H:p.Reads T y) (D:ℚ) (raw:E→X→ℚ)
    (rad:E→X→QRead) (R:∀e x,GoodRead (rad e x) (T.radius D raw e x)) (i:Option (Fin (N+1))) (e:E) (x z:X) :
    GoodRead (vectorWord rad (p.normalized M y) i e x z) (T.vector M D raw y.point i e x z) := by
  cases i with
  | some j=>exact p.normalized_read T M y ok H j e x z
  | none=>
    have F:=absoluteGap_spec (rad e x) (rad e z) (R e x).1 (R e z).1
    exact ⟨F.1,F.2.trans (by rw [(R e x).2,(R e z).2];rfl)⟩

#print axioms FacePage.netValues
#print axioms FacePage.normalized_read
#print axioms vectorWord_read
end KiwiLean.R412.BitWork
