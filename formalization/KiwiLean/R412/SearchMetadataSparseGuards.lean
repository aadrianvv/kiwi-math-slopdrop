import KiwiLean.R412.SearchMetadataChartScan
import KiwiLean.R412.SearchRawOutput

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
  simp only [lessOffset,Bool.not_eq_true',Bool.eq_false_iff,halfLE_val,shift_read,not_le]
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
theorem signalRead_true (r:b.Cells→b.Points (X:=X)→Half×ℕ) (d:ℕ) (e:b.Cells) (c:b.Palette) (x:b.Points (X:=X)) :
    (b.signalRead r d e c x).1=true ↔ (d:ℚ)/2<|(r e x).1.read-(r e (.inr (b.ownedEnd c e))).1.read| := by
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
  tauto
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
  change (_ ∨ _) ↔ _ ∨ _ ∨ _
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
