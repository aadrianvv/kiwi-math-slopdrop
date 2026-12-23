import KiwiLean.R412.SearchForestBank
import KiwiLean.R412.SearchStaticRulerCap
import KiwiLean.R412.SearchStaticNatural
import KiwiLean.R412.SearchForestProbes
import KiwiLean.R412.SearchMetadataChartScan
import KiwiLean.R412.SearchForestActualDeck
import KiwiLean.R412.SearchRawOutput
/-! Shared physical-lookup verification: BFS incidence tests, masks, and the
before/paired/tied parts of every prepared row. These are compiled together
because they are the single observation interface of the sparse interpreter. -/

/-! Addressed BFS-bank reads and descendant-label membership, with actual
comparison, addition and traversal charges. Bounds apply to an arbitrary
printed tree record, independently of any geometric correctness of the guess. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 260000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Stretch.Cone.Run ForestMeter
variable {X:Type} [DecidableEq X]
def distCell (bank:ForestRead.Store X) (keyWidth : ℕ) (x y:X) :=
  let v:=ForestRead.fetch (y,x) bank
  (v.1,v.2*(2*keyWidth+5)+v.1+3)
theorem distCell_val (bank:ForestRead.Store X) (keyWidth:ℕ) (x y:X) :
    (distCell bank keyWidth x y).1=ForestRead.read bank x y := rfl
theorem distCell_work (bank:ForestRead.Store X) (k w:ℕ) (H:∀x y,ForestRead.read bank x y≤w) (x y:X) :
    (distCell bank k x y).2≤bank.length*(2*k+5)+w+3 :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ (ForestRead.fetch_cost _ _)) (H x y)) 3
theorem BFSCell_bound [Fintype X] (g:Adj X) (xs:List X) (hx:∀x,x∈xs) (x y:X) :
    ForestRead.read (BFSWork.allPairs g xs).1 x y≤Fintype.card X := by
  rw [ForestRead.read,BFSWork.allPairs,BFSWork.table_value g xs hx,ForestRead.fetch_list _ _
    (List.mem_product.mpr ⟨hx y,hx x⟩)]
  exact rank_cap .. 
theorem BFSStore_size [Fintype X] (g:Adj X) (xs:List X) (hx:∀x,x∈xs) :
    (BFSWork.allPairs g xs).1.length=xs.length*xs.length := by
  rw [BFSWork.allPairs,BFSWork.table_value g xs hx,List.length_map,List.length_product]

def sumEq (a b c:ℕ×ℕ) :=
  let m:=unaryAdd a.1 b.1
  let l:=unaryLE m.1 c.1
  let r:=unaryLE c.1 m.1
  (l.1&&r.1,a.2+b.2+c.2+m.2+l.2+r.2+6)
theorem sumEq_true (a b c:ℕ×ℕ) : (sumEq a b c).1=true↔a.1+b.1=c.1 := by
  simp only [sumEq,(unaryAdd_val ..).1,(unaryLE_val ..).1,Bool.and_eq_true,decide_eq_true_iff]
  exact ⟨fun h=>le_antisymm h.1 h.2,fun e=>⟨e.le,e.ge⟩⟩
def equalBill (m k:ℕ):=k+k+k+(2*m+1)+(2*(m+m)+1)+(2*m+1)+6
theorem sumEq_cost (a b c:ℕ×ℕ) (m k:ℕ) (a1:a.1≤m) (b1:b.1≤m) (c1:c.1≤m)
    (a2:a.2≤k) (b2:b.2≤k) (c2:c.2≤k) : (sumEq a b c).2≤equalBill m k := by
  have P:=(unaryLE_val (unaryAdd a.1 b.1).1 c.1).2
  rw [(unaryAdd_val ..).1] at P
  have Q:=(unaryLE_val c.1 (unaryAdd a.1 b.1).1).2
  rw [(unaryAdd_val ..).1] at Q
  simp only [sumEq,equalBill,(unaryAdd_val ..).2,(unaryAdd_val ..).1];omega

variable (d dt:X→X→ℕ×ℕ)
def passSite (a x w:X) (R:ℕ) (z:X) :=
  let q:=sumEq (dt x z) (dt z w) (dt x w)
  let v:=d a z;let l:=unaryLE v.1 R
  (!q.1||l.1,q.2+v.2+l.2+4)
omit [DecidableEq X] in
theorem passSite_true (a x w:X) (R:ℕ) (z:X) :
    (passSite d dt a x w R z).1=true↔
      ForestRead.between (fun u v=>(dt u v).1) x z w → (d a z).1≤R := by
  have E (u v:Bool) : (!u||v)=true ↔ (u=true→v=true) := by cases u <;>cases v <;>decide
  simp only [passSite,E,sumEq_true,(unaryLE_val ..).1,decide_eq_true_iff,ForestRead.between]
def labelTicket (xs:List X) (a x w:X) (R:ℕ) :=
  let one:=sumEq (dt x w) (dt w a) (dt x a)
  let all:=allQ (passSite d dt a x w R) xs
  (one.1&&all.1,one.2+all.2+3)
omit [DecidableEq X] in
theorem labelTicket_spec (xs:List X) (a x w:X) (R:ℕ) :
    (labelTicket d dt xs a x w R).1 =
      (ForestRead.ticket (fun u v=>(d u v).1) (fun u v=>(dt u v).1) xs a x w R).1 := by
  apply Bool.eq_iff_iff.mpr
  simp only [labelTicket,Bool.and_eq_true,sumEq_true,allQ_iff,passSite_true,ForestRead.ticket]
  split
  next h=>simp only [h,true_and,ForestRead.within_ok]
  next h=>simp only [h,false_and,Bool.false_eq_true]
omit [DecidableEq X] in
theorem labelTicket_work (xs:List X) (a x w:X) (R m k:ℕ)
    (C:∀u v,(d u v).1≤m ∧ (d u v).2≤k) (T:∀u v,(dt u v).1≤m ∧ (dt u v).2≤k) :
    (labelTicket d dt xs a x w R).2 ≤ equalBill m k+
      (xs.length*(equalBill m k+k+(2*m+1)+4+2)+1)+3 := by
  have E (u v z:X): (sumEq (dt u v) (dt v z) (dt u z)).2≤equalBill m k :=
    sumEq_cost _ _ _ m k (T ..).1 (T ..).1 (T ..).1 (T ..).2 (T ..).2 (T ..).2
  have site (z:X) : (passSite d dt a x w R z).2≤equalBill m k+k+(2*m+1)+4 := by
    have H:=(unaryLE_val (d a z).1 R).2
    have B:=E x z w;have A:=C a z
    dsimp only [passSite];omega
  exact Nat.add_le_add_right (Nat.add_le_add (E x w a) (allQ_work _ _ site xs)) 3
#print axioms distCell_val
#print axioms BFSCell_bound
#print axioms labelTicket_spec
#print axioms labelTicket_work
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter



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
omit [DecidableEq X] in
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



/-! Strict edge-order and rigidity comparisons from a stored half-coordinate
desk. All guard loops are over fixed host edges or junctions, never subsets
of graph vertices or unevaluated decidable predicates on a source graph. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 260000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
def lessOffset (d:ℕ) (u v:Half×ℕ) :=
  let p:=shift u.1 d
  let z:=halfLE v.1 p.1
  (!z.1,u.2+v.2+p.2+z.2+5)
theorem lessOffset_true (d:ℕ) (u v:Half×ℕ) :
    (lessOffset d u v).1=true↔u.1.read+(d:ℚ)/2<v.1.read := by
  have E (q:Bool) : ((!q)=true) ↔ ¬(q=true) := by cases q <;>decide
  change (!(halfLE v.1 (shift u.1 d).1).1)=true ↔ _
  rw [E,halfLE_val,shift_read,not_le]
theorem lessOffset_work (d w c:ℕ) (u v:Half×ℕ) (U:u.1.cap≤w) (V:v.1.cap≤w) (P:u.2≤c) (Q:v.2≤c) :
    (lessOffset d u v).2 ≤ c+c+(2*d+5)+(8*(w+d)+8)+5 := by
  have H:=shift_bounds u.1 d
  have B:=halfLE_work v.1 (shift u.1 d).1 (w+d) (by omega) (H.1.trans (Nat.add_le_add_right U d))
  dsimp only [lessOffset];omega
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
namespace KiwiLean.R412.Routing.Diagram.Search.Shape
open Adaptive StaticMeter ForestMeter
variable {h:ℕ} (b:Shape h) {X:Type} [DecidableEq X]
def orderRead (r:b.Cells→b.Points (X:=X)→Half×ℕ) (d k:ℕ) (e:b.Cells) (x y:b.Points (X:=X)) :=
  let v:=lessOffset d (r e x) (r e y)
  (decide (x=.inr (b.ruledFrom e) ∨ y=.inr (b.ruledTo e))||v.1,v.2+2*k+5)
def pairRead (g:b.Points (X:=X)→b.Points (X:=X)→Bool×ℕ) (t:b.Points (X:=X)→b.Palette×ℕ)
    (k:ℕ) (e:b.Cells) (x y:b.Points (X:=X)) :=
  let a:=g x y;let c:=t x;let z:=t y
  (a.1&&decide (b.active c.1 e ∧ b.active z.1 e),a.2+c.2+z.2+4*k+7)
def signalRead (r:b.Cells→b.Points (X:=X)→Half×ℕ) (d:ℕ) (e:b.Cells) (c:b.Palette) (x:b.Points (X:=X)) :=
  let u:=r e x;let v:=r e (.inr (b.ownedEnd c e))
  let p:=lessOffset d u v;let q:=lessOffset d v u
  (p.1||q.1,p.2+q.2+3)
omit [DecidableEq X] in
theorem signalRead_true (r:b.Cells→b.Points (X:=X)→Half×ℕ) (d:ℕ) (e:b.Cells) (c:b.Palette) (x:b.Points (X:=X)) :
    (b.signalRead r d e c x).1=true ↔ (d:ℚ)/2 < |(r e x).1.read-(r e (.inr (b.ownedEnd c e))).1.read| := by
  simp only [signalRead,Bool.or_eq_true,lessOffset_true]
  rcases le_total (r e x).1.read (r e (.inr (b.ownedEnd c e))).1.read with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    constructor
    · rintro (h|h) <;>linarith [Nat.cast_nonneg (α:=ℚ) d]
    · intro a;left;linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    constructor
    · rintro (h|h) <;>linarith [Nat.cast_nonneg (α:=ℚ) d]
    · intro a;right;linarith
def directRigid (e:b.Cells) (x:b.Points (X:=X)) (v:b.Nodes) : Bool :=
  match x with | .inl _=>false | .inr u=>decide (b.localEnd e u=v)
omit [DecidableEq X] in
theorem directRigid_true (e:b.Cells) (x:b.Points (X:=X)) (v:b.Nodes) :
    b.directRigid e x v=true ↔ ∃u,Sum.inr u=x ∧ b.localEnd e u=v := by
  cases x <;>simp [directRigid]
def edgeRigid (r:b.Cells→b.Points (X:=X)→Half×ℕ) (d k:ℕ) (e:b.Cells) (c:b.Palette)
    (x:b.Points (X:=X)) (v:b.Nodes) (f:b.Cells) :=
  let s:=b.signalRead r d f c x
  (decide (b.rawLong f=true ∧ f≠e ∧ b.active c e ∧ b.active c f ∧ b.localEnd e (b.ownedEnd c f)=v)
    &&s.1,s.2+7*k+9)
def rigidRead (edges:List b.Cells) (r:b.Cells→b.Points (X:=X)→Half×ℕ) (t:b.Points (X:=X)→b.Palette×ℕ)
    (d k:ℕ) (e:b.Cells) (x:b.Points (X:=X)) (v:b.Nodes) :=
  let c:=t x;let a:=anyQ (b.edgeRigid r d k e c.1 x v) edges
  (b.directRigid e x v || a.1,c.2+a.2+2*k+5)
def tiedRead (nodes:List b.Nodes) (edges:List b.Cells) (r:b.Cells→b.Points (X:=X)→Half×ℕ)
    (t:b.Points (X:=X)→b.Palette×ℕ) (d k:ℕ) (e:b.Cells) (x y:b.Points (X:=X)) :=
  anyQ (fun v=>let u:=b.rigidRead edges r t d k e x v;let w:=b.rigidRead edges r t d k e y v
                (u.1&&w.1,u.2+w.2+3)) nodes
theorem rigidRead_actual (edges:List b.Cells) (r:b.Cells→b.Points (X:=X)→Half×ℕ) (t:b.Points (X:=X)→b.Palette×ℕ)
    (he:∀e,e∈edges) (D k:ℕ) (e:b.Cells) (x:b.Points (X:=X)) (v:b.Nodes) :
    (b.rigidRead edges r t (20*D) k e x v).1=
    b.localRigid D (fun z=>(t z).1) (fun f z=>(r f z).1.read) e x v := by
  apply Bool.eq_iff_iff.mpr
  rw [localRigid,decide_eq_true_iff]
  simp only [rigidRead,Bool.or_eq_true,b.directRigid_true,anyQ_iff,edgeRigid,Bool.and_eq_true,decide_eq_true_iff,
    he,true_and,b.signalRead_true,localSignal,Nat.cast_mul,Nat.cast_ofNat]
  have z:(20*(D:ℚ))/2=10*D:=by ring
  rw [z]
  constructor
  · rintro (q|⟨f,⟨fl,fe,ae,af,u⟩,s⟩)
    · exact Or.inl q
    · exact Or.inr ⟨f,fl,fe,ae,af,s,u⟩
  · rintro (q|⟨f,fl,fe,ae,af,s,u⟩)
    · exact Or.inl q
    · exact Or.inr ⟨f,⟨fl,fe,ae,af,u⟩,s⟩
theorem tiedRead_actual (nodes:List b.Nodes) (edges:List b.Cells) (r:b.Cells→b.Points (X:=X)→Half×ℕ)
    (t:b.Points (X:=X)→b.Palette×ℕ) (hn:∀v,v∈nodes) (he:∀e,e∈edges) (D k:ℕ) (e:b.Cells) (x y:b.Points (X:=X)) :
    (b.tiedRead nodes edges r t (20*D) k e x y).1=
    b.localTied D (fun z=>(t z).1) (fun f z=>(r f z).1.read) e x y := by
  apply Bool.eq_iff_iff.mpr
  rw [localTied,decide_eq_true_iff]
  simp only [tiedRead,anyQ_iff,hn,true_and,Bool.and_eq_true,b.rigidRead_actual edges r t he]
namespace PreparedRow
open Markers Stretch.Cone.Run Spread
variable {b} [Fintype X] {g:Adj X} {xs:List X} {c:b.Clues X} {D:ℕ} (w:b.PreparedRow g xs c D)
theorem metadata_ordered (r:b.Cells→b.Points (X:=X)→Half×ℕ) (R:∀e z,(r e z).1.read=w.feed e z)
    (k:ℕ) (e:b.Cells) (x y:b.Points (X:=X)) :
    (b.orderRead r (20*stepD (b:=b) (D:=D)) k e x y).1=w.beforeBit e x y := by
  apply Bool.eq_iff_iff.mpr
  rw [beforeBit,decide_eq_true_iff]
  simp only [orderRead,Bool.or_eq_true,decide_eq_true_iff,lessOffset_true,R,feed,Nat.cast_mul,Nat.cast_ofNat]
  have z:(20*(stepD (b:=b) (D:=D):ℚ))/2=10*(stepD (b:=b) (D:=D):ℚ):=by ring
  rw [z];exact or_assoc
theorem metadata_paired (get:b.Points (X:=X)→b.Points (X:=X)→Bool×ℕ) (t:b.Points (X:=X)→b.Palette×ℕ)
    (G:∀x y,(get x y).1=b.augmented g c x y) (T:∀z,(t z).1=w.tag z) (k:ℕ) (e:b.Cells) (x y:b.Points (X:=X)) :
    (b.pairRead get t k e x y).1=(b.rowRuler g xs c D w.tag e).pair x y := by simp only [pairRead,G,T];rfl
theorem metadata_tied (nodes:List b.Nodes) (edges:List b.Cells) (r:b.Cells→b.Points (X:=X)→Half×ℕ)
    (t:b.Points (X:=X)→b.Palette×ℕ) (hn:∀v,v∈nodes) (he:∀e,e∈edges) (R:∀e z,(r e z).1.read=w.feed e z)
    (T:∀z,(t z).1=w.tag z) (k:ℕ) (e:b.Cells) (x y:b.Points (X:=X)) :
    (b.tiedRead nodes edges r t (20*stepD (b:=b) (D:=D)) k e x y).1=(b.rowRuler g xs c D w.tag e).tie x y := by
  rw [b.tiedRead_actual nodes edges r t hn he]
  simp only [T,R];rfl
#print axioms metadata_ordered
#print axioms metadata_paired
#print axioms metadata_tied
end PreparedRow
end KiwiLean.R412.Routing.Diagram.Search.Shape
