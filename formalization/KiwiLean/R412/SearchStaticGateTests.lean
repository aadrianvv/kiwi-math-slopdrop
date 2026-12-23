import KiwiLean.R412.SearchStaticHalf
/-! Read all actual checks of the ruler prevalidator using half-integer rails
and explicit ordered finite loops. False candidates are treated identically. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open ForestMeter
variable {X:Type} {n D:ℕ}
abbrev Check := Bool×ℕ
def both (a b:Check) : Check := (a.1 && b.1,a.2+b.2+3)
theorem both_true (a b:Check) : (both a b).1=true ↔ a.1=true ∧ b.1=true := by simp [both]
structure AxisWire (X:Type) (n:ℕ) where
  left:X
  right:X
  norm:ℕ
  rad:X→Half×ℕ
  site:Fin (n+1)→X×ℕ
  pair:X→X→Check
def AxisWire.mean (a:AxisWire X n) (D:ℕ) : RulerRow X n D :=
  ⟨a.left,a.right,fun x=>(a.rad x).1.read,fun j=>(a.site j).1,fun x y=>(a.pair x y).1,fun _ _=>false,a.norm⟩
def testLE (a b:Half×ℕ) : Check :=
  let v:=halfLE a.1 b.1;(v.1,a.2+b.2+v.2+3)
def liftRad (a:Half×ℕ) (weight D:ℕ) :=
  let m:=unaryMul D weight;let z:=shift a.1 m.1;(z.1,a.2+m.2+z.2+4)
def siteRad (a:AxisWire X n) (i:Fin (n+1)) :=
  let v:=a.site i;let q:=a.rad v.1;(q.1,v.2+q.2+3)
theorem testLE_true (a b:Half×ℕ) : (testLE a b).1=true↔a.1.read≤b.1.read:=halfLE_val ..
theorem liftRad_mean (a:Half×ℕ) (weight D:ℕ) :
    (liftRad a weight D).1.read=a.1.read+((D:ℚ)*weight)/2 := by
  simp only [liftRad,shift_read,(unaryMul_val ..).1,Nat.cast_mul]
def middleQ (a:AxisWire X n) (D:ℕ) (i:Fin n) :=
  let u:=siteRad a i.castSucc;let v:=siteRad a i.succ
  both (testLE u v) (testLE v (liftRad u 128 D))
def gapQ (a:AxisWire X n) (D:ℕ) (i:Fin n) :=
  testLE (liftRad (siteRad a i.castSucc) 64 D) (siteRad a i.succ)
def boxQ (a:AxisWire X n) (x:X) :=
  both (testLE (Half.zero,1) (a.rad x)) (testLE (a.rad x) (a.rad a.right))
def symmetricQ (g:X→X→Check) (x y:X) :=
  let p:=g x y;let q:=g y x;(!p.1 || q.1,p.2+q.2+3)
def graphQ (g:X→X→Check) (xs:List X) :=
  both (allQ (fun x=>allQ (symmetricQ g x) xs) xs)
    (allQ (fun x=>let a:=g x x;(!a.1,a.2+2)) xs)
theorem graphQ_true (g:X→X→Check) (xs:List X) (H:∀x,x∈xs) :
    (graphQ g xs).1=true ↔ (∀x y,(g x y).1=true→(g y x).1=true) ∧ (∀x,(g x x).1=false) := by
  have E (a b:Bool) : (!a || b)=true ↔ (a=true→b=true):=by cases a <;> cases b <;> decide
  simp only [graphQ,both_true,allQ_iff,H,true_implies,symmetricQ,E,Bool.not_eq_true']
theorem boxQ_true (a:AxisWire X n) (x:X) : (boxQ a x).1=true ↔
    0≤(a.rad x).1.read ∧ (a.rad x).1.read≤(a.rad a.right).1.read := by
  have Z:Half.zero.read=0:=by norm_num [Half.zero,Half.read]
  simp only [boxQ,both_true,testLE_true,Z]
theorem middleQ_true (a:AxisWire X n) (D:ℕ) (i:Fin n) :
    (middleQ a D i).1=true ↔ 0≤(a.mean D).radial ((a.mean D).sites i.succ)-(a.mean D).radial ((a.mean D).sites i.castSucc) ∧
    (a.mean D).radial ((a.mean D).sites i.succ)-(a.mean D).radial ((a.mean D).sites i.castSucc)≤64*D := by
  simp only [middleQ,both_true,testLE_true,liftRad_mean,siteRad,AxisWire.mean]
  constructor <;> intro H <;> constructor <;> linarith
theorem gapQ_true (a:AxisWire X n) (D:ℕ) (i:Fin n) : (gapQ a D i).1=true ↔
    32*(D:ℚ)≤(a.mean D).radial ((a.mean D).sites i.succ)-(a.mean D).radial ((a.mean D).sites i.castSucc) := by
  simp only [gapQ,testLE_true,liftRad_mean,siteRad,AxisWire.mean]
  constructor <;> intro H <;> linarith
def axisQ [DecidableEq X] (a:AxisWire X n) (D:ℕ) (xs:List X) :=
  let t:=physicalRange n;let z:=a.site 0;let v:=a.site (Fin.last n)
  let A:=both (decide (1≤a.norm ∧ 0<D),a.norm+D+4) (decide (z.1=a.left ∧ v.1=a.right),z.2+v.2+2*xs.length+5)
  let O:=both (testLE (a.rad a.left) (Half.zero,1)) (testLE (Half.zero,1) (a.rad a.left))
  let M:=allQ (middleQ a D) t.1;let gaps:=if n≤1 then (true,2) else allQ (gapQ a D) t.1
  let body:=both A (both O (both (allQ (boxQ a) xs) (both M (both gaps (graphQ a.pair xs)))))
  (body.1,t.2+body.2+4)
theorem axisQ_true [DecidableEq X] (a:AxisWire X n) (D:ℕ) (xs:List X) (H:∀x,x∈xs) :
    (axisQ a D xs).1=true ↔ (a.mean D).Valid := by
  have Z:Half.zero.read=0:=by norm_num [Half.zero,Half.read]
  have C:=graphQ_true a.pair xs H
  have eq0 (r:ℚ) : (r≤0 ∧ 0≤r) ↔ r=0 := le_antisymm_iff.symm
  by_cases hn:n≤1 <;> simp only [axisQ,both_true,decide_eq_true_iff,physicalRange_val,allQ_iff,List.mem_finRange,true_implies,
    H,hn,ite_true,ite_false,C,boxQ_true,middleQ_true,gapQ_true,testLE_true,Z,eq0,
    RulerRow.Valid,AxisWire.mean,true_or,false_or,true_and] <;> aesop
#print axioms graphQ_true
#print axioms axisQ_true
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
