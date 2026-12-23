import KiwiLean.R412.SearchTapeMetricGuard

/-! Guards used by every attempted physical clock step. Since all names
are present by construction in the prepared graph row, its cover conjunct
does not require enumerating hypothetical inputs. Every numerical check
is made on all vertices and all actual paths. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Bump Bump.Exact Shifts.Exact
variable {X J I:Type} {M N m:ℕ}

def positiveWord (v:Fraction×ℕ) :=
  let q:=nonposQ v.1;(!q.1,v.2+q.2+3)

theorem positiveWord_true (v:Fraction×ℕ) (H:v.1.valid) :
    (positiveWord v).1=true ↔ 0<v.1.read := by
  change (!(nonposQ v.1).1)=true ↔ _
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  exact (not_congr (nonposQ_read H)).trans not_le

def layerMetrics (xs:List X) (js:List J) (old prf:X→X→Fraction×ℕ) (path:J→X→X→Fraction×ℕ) :=
  let a:=metricWords xs old;let p:=metricWords xs prf;let q:=everyQ (fun j=>metricWords xs (path j)) js
  (a.1&&p.1&&q.1,a.2+p.2+q.2+3)

theorem layerMetrics_true [Fintype X] [DecidableEq X] [Fintype J] (Q:Layer X J)
    (xs:List X) (js:List J) (cover:∀x,x∈xs) (full:∀j,j∈js)
    (old prf:X→X→Fraction×ℕ) (path:J→X→X→Fraction×ℕ)
    (O:∀x y,(old x y).1.valid ∧ (old x y).1.read=Q.previous x y)
    (P:∀x y,(prf x y).1.valid ∧ (prf x y).1.read=Q.profile x y)
    (S:∀j x y,(path j x y).1.valid ∧ (path j x y).1.read=Q.path j x y) :
    (layerMetrics xs js old prf path).1=Q.validQ := by
  have A:=metricWords_true xs cover old Q.previous (fun x y=>(O x y).1) (fun x y=>(O x y).2)
  have B:=metricWords_true xs cover prf Q.profile (fun x y=>(P x y).1) (fun x y=>(P x y).2)
  have C (j):=metricWords_true xs cover (path j) (Q.path j) (fun x y=>(S j x y).1) (fun x y=>(S j x y).2)
  apply Bool.eq_iff_iff.mpr
  simp only [layerMetrics,Layer.validQ,decide_eq_true_iff,Bool.and_eq_true,everyQ_true,full,forall_const,A,B,C,and_assoc]

def allowLayer (xs:List X) (js:List J) (v u:Fraction×ℕ) (old prf:X→X→Fraction×ℕ)
    (path:J→X→X→Fraction×ℕ) :=
  let a:=positiveWord v;let b:=positiveWord u;let c:=layerMetrics xs js old prf path
  (a.1&&b.1&&c.1,a.2+b.2+c.2+3)

theorem allowLayer_read [Fintype X] [DecidableEq X] (Q:Kit X I M N m) (S:Stage X M) (h:ℕ)
    (cover:∀x,x∈Q.vertices) (js:List (Cell X M)) (full:∀j,j∈js)
    (v u:Fraction×ℕ) (old prf:X→X→Fraction×ℕ) (path:Cell X M→X→X→Fraction×ℕ)
    (V:v.1.valid ∧ v.1.read=Q.v h) (U:u.1.valid ∧ u.1.read=Q.u h)
    (O:∀x y,(old x y).1.valid ∧ (old x y).1.read=S.previous x y)
    (P:∀x y,(prf x y).1.valid ∧ (prf x y).1.read=Q.profile h x y)
    (D:∀j x y,(path j x y).1.valid ∧ (path j x y).1.read=Q.path S.tower h j x y) :
    (allowLayer Q.vertices js v u old prf path).1=Q.allow S h := by
  have E:=layerMetrics_true (Q.atLevel S h) Q.vertices js cover full old prf path O P D
  apply Bool.eq_iff_iff.mpr
  simp only [allowLayer,Kit.allow,decide_eq_true_iff,Bool.and_eq_true,E,
    positiveWord_true v V.1,positiveWord_true u U.1,V.2,U.2,and_assoc]
  exact (and_iff_right cover).symm

def layerReadBill (n s w k:ℕ) :=
  2*(k+(4+5*w)+3)+(metricBill n k w+metricBill n k w+(1+s*(metricBill n k w+3))+3)+3

theorem allowLayer_work (xs:List X) (js:List J) (v u:Fraction×ℕ) (old prf:X→X→Fraction×ℕ)
    (path:J→X→X→Fraction×ℕ) (w k:ℕ) (hw:1≤w) (V:v.1.width≤w ∧ v.2≤k) (U:u.1.width≤w ∧ u.2≤k)
    (O:∀x y,(old x y).1.width≤w ∧ (old x y).2≤k)
    (P:∀x y,(prf x y).1.width≤w ∧ (prf x y).2≤k)
    (D:∀j x y,(path j x y).1.width≤w ∧ (path j x y).2≤k) :
    (allowLayer xs js v u old prf path).2≤layerReadBill xs.length js.length w k := by
  have pos (s:Fraction×ℕ) (W:s.1.width≤w ∧ s.2≤k) : (positiveWord s).2≤k+(4+5*w)+3 := by
    have H:=nonposQ_work s.1
    change (nonposQ s.1).2≤4+5*s.1.width at H
    exact Nat.add_le_add_right (Nat.add_le_add W.2 (H.trans (by omega))) 3
  have mc (f:X→X→Fraction×ℕ) (H:∀x y,(f x y).1.width≤w ∧ (f x y).2≤k) :
      (metricWords xs f).2≤metricBill xs.length k w :=
    metricWords_cost xs f k w hw (fun x y=>(H x y).2) (fun x y=>(H x y).1)
  have q:=(finiteQ_charge (fun j=>metricWords xs (path j)) js _ (fun j _=>mc _ (D j))).1
  have t:=(Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (mc old O) (mc prf P)) q) 3)
  have v':=pos v V;have u':=pos u U
  change (positiveWord v).2+(positiveWord u).2+(layerMetrics xs js old prf path).2+3≤_
  unfold layerReadBill; rw [two_mul]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add v' u') t) 3

#print axioms allowLayer_read
#print axioms allowLayer_work
end KiwiLean.R412.BitWork
