import KiwiLean.R412.SearchForestBank
import KiwiLean.R412.SearchStaticRulerCap
import KiwiLean.R412.SearchStaticNatural
import KiwiLean.R412.SearchForestProbes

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
  simp only [sumEq,equalBill,(unaryAdd_val ..).2];omega

variable (d dt:X→X→ℕ×ℕ)
def passSite (a x w:X) (R:ℕ) (z:X) :=
  let q:=sumEq (dt x z) (dt z w) (dt x w)
  let v:=d a z;let l:=unaryLE v.1 R
  (!q.1||l.1,q.2+v.2+l.2+4)
theorem passSite_true (a x w:X) (R:ℕ) (z:X) :
    (passSite d dt a x w R z).1=true↔
      ForestRead.between (fun u v=>(dt u v).1) x z w → (d a z).1≤R := by
  have E (u v:Bool) : (!u||v)=true ↔ (u=true→v=true) := by cases u <;>cases v <;>decide
  simp only [passSite,E,sumEq_true,(unaryLE_val ..).1,decide_eq_true_iff,ForestRead.between]
def labelTicket (xs:List X) (a x w:X) (R:ℕ) :=
  let one:=sumEq (dt x w) (dt w a) (dt x a)
  let all:=allQ (passSite d dt a x w R) xs
  (one.1&&all.1,one.2+all.2+3)
theorem labelTicket_spec (xs:List X) (a x w:X) (R:ℕ) :
    (labelTicket d dt xs a x w R).1 =
      (ForestRead.ticket (fun u v=>(d u v).1) (fun u v=>(dt u v).1) xs a x w R).1 := by
  apply Bool.eq_iff_iff.mpr
  simp only [labelTicket,Bool.and_eq_true,sumEq_true,allQ_iff,passSite_true,ForestRead.ticket]
  split
  next h=>simp only [h,true_and,ForestRead.within_ok]
  next h=>simp only [h,false_and,Bool.false_eq_true]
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
