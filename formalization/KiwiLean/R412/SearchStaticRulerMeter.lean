import KiwiLean.R412.SearchStaticHalf
import KiwiLean.R412.SearchStaticIntervals
/-! Stored rail traversal pays every precomputed distance and adjacency read.
Its output is the original get-vertex-after-k-predecessors routine. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Stretch.Cone.Run ForestMeter Adaptive
variable {X:Type} [DecidableEq X] [Fintype X]
def walkQ (e:EdgeQ X) (d:NatRead X) (xs:List X) (v:X) : ℕ→X→X×ℕ
  | 0,x=>(x,1)
  | k+1,x=>
    let a:=seekQ (StaticMeter.parentTest e d v x) xs;let z:=walkQ e d xs v k (a.1.1.getD x)
    (z.1,a.2+z.2+5)
theorem walkQ_val (e:EdgeQ X) (d:NatRead X) (H:(fun x y=>(d x y).1)=Recovery.distances (edgeVal e))
    (xs:List X) (v:X) (t:ℕ) (x:X) : (walkQ e d xs v t x).1=Recovery.pathVertex (edgeVal e) xs v t x := by
  induction t generalizing x with
  | zero=>rfl
  | succ t ih=>
    have F:(seekQ (StaticMeter.parentTest e d v x) xs).1=Recovery.predecessor (fun x y=>(d x y).1) (edgeVal e) xs v x := seekQ_val ..
    rw [H] at F
    simp only [walkQ,Recovery.pathVertex,F,ih]
def walkStep (m e d:ℕ) := 1+m*((e+2*d+5)+4)+5
omit [Fintype X] [DecidableEq X] in
theorem walkQ_work (e:EdgeQ X) (d:NatRead X) (c a:ℕ) (he:∀x y,(e x y).2≤c) (hd:∀x y,(d x y).2≤a)
    (xs:List X) (v:X) (t:ℕ) (x:X) : (walkQ e d xs v t x).2≤1+t*walkStep xs.length c a := by
  induction t generalizing x with
  | zero=>simp [walkQ]
  | succ t ih=>
    let f:=StaticMeter.parentTest e d v x;let z:=seekQ f xs
    have H (y:X) : (f y).2≤c+2*a+5:=by
      have A:=he x y;have B:=hd y v;have C:=hd x v;change (e x y).2+(d y v).2+(d x v).2+5≤_;omega
    have Q:=seekQ_work f xs _ H
    have W:=ih (z.1.1.getD x)
    change z.2+(walkQ e d xs v t (z.1.1.getD x)).2+5≤_;rw [Nat.succ_mul]
    change z.2≤1+xs.length*((c+2*a+5)+4) at Q;unfold walkStep at ⊢ W;omega
def railStop (e:EdgeQ X) (a:Rail X) (xs:List X) (o v:X) (D n j:ℕ) :=
  let z:=intervalQ D n;let v1:=unaryLE j z.1;let v2:=unaryLE z.1 j
  let loc:=if v1.1 && v2.1 then (n,3) else
    let s:=unaryMul D 32; let u:=unaryMul j s.1;(u.1,s.2+u.2+5)
  let t:=walkQ (haloEdge e a) (deskDist a) xs v loc.1 o
  (t.1,t.2+loc.2+z.2+v1.2+v2.2+9)
private theorem sameSlot (D n j:ℕ) :
    ((unaryLE j (intervalQ D n).1).1 && (unaryLE (intervalQ D n).1 j).1)=decide (j=ProjectionAxis.intervals D n) := by
  by_cases H:j=ProjectionAxis.intervals D n
  · simp [(unaryLE_val ..).1,intervalQ_val,H]
  · by_cases S:j≤ProjectionAxis.intervals D n
    · have R:¬ProjectionAxis.intervals D n≤j:=fun t=>H (Nat.le_antisymm S t)
      simp [(unaryLE_val ..).1,intervalQ_val,H,R]
    · simp [(unaryLE_val ..).1,intervalQ_val,H,S]
theorem railStop_val (e:EdgeQ X) (c:ℕ) (xs:List X) (H:∀x,x∈xs) (p:X→Bool×ℕ) (r:ℕ) (o v:X) (D n j:ℕ) :
    let a:=(buildRail e c xs p r).1
    (railStop e a xs o v D n j).1=Recovery.pathVertex (haloGraph (edgeVal e) a.mask r) xs v
      (if j=ProjectionAxis.intervals D n then n else j*(32*D)) o := by
  let a:=(buildRail e c xs p r).1
  have B:=buildRail_spec e c xs H p r;have G:edgeVal (haloEdge e a)=haloGraph (edgeVal e) a.mask r := by
    change restrict (edgeVal e) a.halo=_;rw [B.2.1];rfl
  have V:(fun i j=>(deskDist a i j).1)=Recovery.distances (edgeVal (haloEdge e a)) := by
    rw [G];funext i j;exact B.2.2 j i
  change (railStop e a xs o v D n j).1=_
  simp only [railStop,sameSlot,decide_eq_true_eq,walkQ_val _ _ V,G]
  by_cases hj:j=ProjectionAxis.intervals D n
  · simp [hj,a]
  simp [hj,(unaryMul_val ..).1,Nat.mul_comm D 32,a]
def travelCost (m c d v:ℕ) :=
  1+m*walkStep m (c+2*m+4) d + ((1+32*(2*v+4))+(1+(32*v)*(2*(m+1)+4))+5)+intervalTicks v m+2*(2*(m+1)+1)+9
theorem railStop_work (e:EdgeQ X) (c:ℕ) (he:∀x y,(e x y).2≤c) (a:Rail X) (xs:List X)
    (hl:xs.length=Fintype.card X) (o v:X) (D n j:ℕ) (HN:n≤Fintype.card X) (J:j≤ProjectionAxis.intervals D n) :
    (railStop e a xs o v D n j).2≤travelCost (Fintype.card X) c a.desk.length D := by
  let m:=Fintype.card X
  have ej:j≤m+1:=J.trans ((intervals_cap ..).trans (Nat.add_le_add_right HN 1))
  have C:=inducedQ_work e a.halo c he
  have R:∀x y,(deskDist a x y).2≤a.desk.length:=fun x y=>ForestRead.fetch_cost (y,x) _
  have W (u:ℕ) (hu:u≤m) : (walkQ (haloEdge e a) (deskDist a) xs v u o).2≤1+m*walkStep m (c+2*m+4) a.desk.length :=
    (walkQ_work (haloEdge e a) (deskDist a) _ _ C R xs v u o).trans (by rw [hl];gcongr)
  have SZ:(intervalQ D n).1≤m+1:=(intervalQ_val ..).le.trans ((intervals_cap ..).trans (Nat.add_le_add_right HN 1))
  have L:=(unaryLE_val j (intervalQ D n).1).2;have Q:=(unaryLE_val (intervalQ D n).1 j).2
  have P:(intervalQ D n).2 ≤ intervalTicks D m := (intervalQ_work ..).trans (by unfold intervalTicks;gcongr)
  change (railStop e a xs o v D n j).2≤travelCost m c a.desk.length D
  by_cases F:j=ProjectionAxis.intervals D n
  · have key:decide (j=ProjectionAxis.intervals D n)=true:=decide_eq_true F
    simp only [railStop,sameSlot,key,ite_true]
    have w:=W n HN;unfold travelCost;omega
  have h:=stop_cap D n j J;simp only [F,ite_false] at h
  have U:=W (j*(32*D)) (h.trans HN)
  have V:=Nat.mul_le_mul_left (32*D) (show 2*j+4≤2*(m+1)+4 by omega)
  simp only [railStop,sameSlot,decide_eq_true_eq,F,ite_false,(unaryMul_val ..).1,(unaryMul_val ..).2,Nat.mul_comm D 32];unfold travelCost;omega
#print axioms railStop_val
#print axioms railStop_work
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
