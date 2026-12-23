import KiwiLean.R412.SearchMetadataChartScan
import KiwiLean.R412.SearchForestActualDeck

/-! Eager stored Boolean rows of support and forbidden flags. Both true and
false branches pay for their radius, endpoint and half-coordinate scans.
The source chart and the private-vertex flag are queried literally. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 260000
namespace KiwiLean.R412.Routing.Diagram.Search.Shape
open Adaptive StaticMeter ForestMeter
variable {h:ℕ} (b:Shape h) {X:Type} [Fintype X] [DecidableEq X]
def supportRead (t:b.Points (X:=X)→b.Palette×ℕ) (e:b.Cells) (x:b.Points (X:=X)) (kt:ℕ) :=
  let v:=t x
  (decide (b.pegTag (b.pieceSources e)=v.1 ∨ b.pegTag (b.pieceTargets e)=v.1),v.2+2*kt+5)
theorem supportRead_true (t:b.Points (X:=X)→b.Palette×ℕ) (e:b.Cells) (x:b.Points (X:=X)) (kt:ℕ) :
    (b.supportRead t e x kt).1=true ↔ x∈b.maskFrom (fun z=>(t z).1) e :=
  (decide_eq_true_iff).trans (b.maskFrom_iff (fun z=>(t z).1) e x).symm
def rayAlarm (r:b.Cells→b.Points (X:=X)→Half×ℕ) (d k:ℕ) (a:b.Cells)
    (c:b.Palette) (x:b.Points (X:=X)) (v:b.RawRays) :=
  let p:=farFlag d (r v.1.val x) (r v.1.val (b.here v))
  (decide (b.ends.src v=c ∧ a≠v.1.val)&&p.1,p.2+2*k+5)
omit [Fintype X] [DecidableEq X] in
theorem rayAlarm_true (r:b.Cells→b.Points (X:=X)→Half×ℕ) (d k:ℕ) (a:b.Cells)
    (c:b.Palette) (x:b.Points (X:=X)) (v:b.RawRays) :
    (b.rayAlarm r d k a c x v).1=true ↔ b.ends.src v=c ∧ a≠v.1.val ∧
       (d:ℚ)/2≤|(r v.1.val x).1.read-(r v.1.val (b.here v)).1.read| := by
  simp only [rayAlarm,Bool.and_eq_true,decide_eq_true_iff,farFlag_true,and_assoc]
def frozenRead (r:b.Cells→b.Points (X:=X)→Half×ℕ) (t:b.Points (X:=X)→b.Palette×ℕ)
    (rays:List b.RawRays) (d k:ℕ) (a:b.Cells) (x:b.Points (X:=X)) :=
  let q:=t x
  let m:=b.supportRead t a x k
  let p:=anyQ (b.rayAlarm r d k a q.1 x) rays
  (x.isRight || !m.1 || p.1,q.2+m.2+p.2+6)
omit [Fintype X] [DecidableEq X] in
theorem frozenRead_work (r:b.Cells→b.Points (X:=X)→Half×ℕ) (t:b.Points (X:=X)→b.Palette×ℕ)
    (rays:List b.RawRays) (d k w c u:ℕ) (a:b.Cells) (x:b.Points (X:=X))
    (W:∀e z,(r e z).1.cap≤w) (C:∀e z,(r e z).2≤c) (U:∀z,(t z).2≤u) :
    (b.frozenRead r t rays d k a x).2 ≤ u+(u+2*k+5)+
      (rays.length*((farBill d w c+2*k+5)+3)+2)+6 := by
  let col:=(t x).1
  have K (v:b.RawRays) : (b.rayAlarm r d k a col x v).2≤farBill d w c+2*k+5 :=
    Nat.add_le_add_right (Nat.add_le_add_right (farFlag_work d w c _ _ (W ..) (W ..) (C ..) (C ..)) _) 5
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (U _) (Nat.add_le_add_right (Nat.add_le_add_right (U _) _) 5))
    (anyQ_work _ _ K rays)) 6
namespace PreparedRow
open Markers Stretch.Cone.Run Spread
variable {b} {g:Adj X} {xs:List X} {c:b.Clues X} {D:ℕ} (w:b.PreparedRow g xs c D)
theorem frozenRead_actual (r:b.Cells→b.Points (X:=X)→Half×ℕ) (t:b.Points (X:=X)→b.Palette×ℕ)
    (R:∀e z,(r e z).1.read=w.feed e z) (T:∀z,(t z).1=w.tag z) (rays:List b.RawRays) (hr:∀v,v∈rays)
    (hx:∀x,x∈xs) (k:ℕ) (a:b.Cells) (x:b.Points (X:=X)) :
    (b.frozenRead r t rays (20000*stepD (b:=b) (D:=D)) k a x).1=true ↔ x∈w.frozenSites a := by
  have htEq : (fun z=>(t z).1)=w.tag:=funext T
  have sv : (b.supportRead t a x k).1=true ↔ x∈b.maskFrom w.tag a := by rw [b.supportRead_true,htEq]
  have fv : (b.supportRead t a x k).1=false ↔ x∉b.maskFrom w.tag a := by
    rw [←sv];cases (b.supportRead t a x k).1 <;>decide
  have E : extra x=x.isRight := by cases x <;>rfl
  have hm : x∈(b.points xs).toFinset:=List.mem_toFinset.mpr (b.points_complete hx x)
  simp only [frozenRead,Bool.or_eq_true,Bool.not_eq_true',fv,anyQ_iff,b.rayAlarm_true,T,R,hr,true_and,
    frozenSites,Finset.mem_filter,hm,Nat.cast_mul,Nat.cast_ofNat,E]
  ring_nf
  exact or_assoc
#print axioms frozenRead_actual
end PreparedRow
end KiwiLean.R412.Routing.Diagram.Search.Shape
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open ForestMeter
variable {A X:Type}
def flagBoard (as:List A) (xs:List X) (p:A→X→Bool×ℕ) :=
  wholeList (fun a=>wholeList (p a) xs) as
theorem flagBoard_val (as:List A) (xs:List X) (p:A→X→Bool×ℕ) :
    (flagBoard as xs p).1=as.map (fun a=>(a,xs.map (fun x=>(x,(p a x).1)))) := by
  simp only [flagBoard,wholeList_val]
theorem flagBoard_cost (as:List A) (xs:List X) (p:A→X→Bool×ℕ) (c:ℕ) (H:∀a x,(p a x).2≤c) :
    (flagBoard as xs p).2 ≤ 1+as.length*((1+xs.length*(c+4))+4) :=
  wholeList_work _ as _ (fun a _=>wholeList_work _ xs _ (fun x _=>H a x))
#print axioms flagBoard_cost
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
