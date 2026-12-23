import KiwiLean.R412.SearchForestActualDeck
import KiwiLean.R412.SearchForestStreamCore
/-! Dense boolean association rows and the exact filtered list in original
order. Predicates are billed during construction; readback performs only
key comparisons. This separates static preprocessing from repeated LP or
round-dependent accesses. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open ForestMeter
variable {A B:Type}
def flagList (p:A→Bool×ℕ) (k:ℕ) : List A→List A×ℕ
  | []=>([],1)
  | a::as=>let q:=p a;let s:=flagList p k as
            (if q.1 then a::s.1 else s.1,q.2+s.2+k+4)
theorem flagList_val (p:A→Bool×ℕ) (k:ℕ) (as:List A) :
    (flagList p k as).1=as.filter (fun a=>(p a).1) := by
  induction as with
  | nil=>rfl
  | cons a as ih=>cases H:(p a).1 <;>simp [flagList,H,ih]
theorem flagList_work (p:A→Bool×ℕ) (k u:ℕ) (P:∀a,(p a).2≤u) (as:List A) :
    (flagList p k as).2≤1+as.length*(u+k+4) := by
  induction as with
  | nil=>simp [flagList]
  | cons a as ih=>
    change (p a).2+(flagList p k as).2+k+4≤_
    rw [List.length_cons,Nat.succ_mul]
    have H:=P a;omega
def flagCells (as:List A) (p:A→Bool×ℕ) (k:ℕ) :=
  wholeList (fun a=>let q:=p a;(q.1,q.2+k+3)) as
def flagRead [DecidableEq A] (as:List (A×Bool)) (k:ℕ) (a:A) :=
  let v:=pegRead false a as;(v.1,v.2*(k+1)+3)
theorem flagCells_read [DecidableEq A] (as:List A) (p:A→Bool×ℕ) (k u:ℕ) (a:A) (H:a∈as):
    (flagRead (flagCells as p k).1 u a).1=(p a).1 := by
  change (pegRead false a _).1=_
  rw [flagCells,wholeList_val]
  exact pegRead_on false _ as a H
theorem flagCells_fee (as:List A) (p:A→Bool×ℕ) (k u:ℕ) (H:∀a,(p a).2≤u):
    (flagCells as p k).2≤1+as.length*(u+k+3+4) :=
  wholeList_work _ _ _ (fun a _=>Nat.add_le_add_right (Nat.add_le_add_right (H a) k) 3)
theorem flagRead_fee [DecidableEq A] (as:List (A×Bool)) (k:ℕ) (a:A):
    (flagRead as k a).2≤(3*as.length+1)*(k+1)+3 :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ (pegRead_work ..)) 3
def pairFlagCells (as:List A) (bs:List B) (p:A→B→Bool×ℕ) (k:ℕ) :=
  let z:=crossRecords as bs;let q:=flagCells z.1 (fun a=>p a.1 a.2) k
  (q.1,z.2*(k+1)+q.2+4)
theorem pairFlag_read [DecidableEq A] [DecidableEq B] (as:List A) (bs:List B) (p:A→B→Bool×ℕ) (k u:ℕ)
    (a:A) (b:B) (A0:a∈as) (B0:b∈bs):
    (flagRead (pairFlagCells as bs p k).1 u (a,b)).1=(p a b).1 := by
  apply flagCells_read _ _ k u (a,b)
  rw [crossRecords_val];exact List.mem_product.mpr ⟨A0,B0⟩
theorem pairFlag_fee (as:List A) (bs:List B) (p:A→B→Bool×ℕ) (k c:ℕ) (H:∀a b,(p a b).2≤c):
    (pairFlagCells as bs p k).2≤crossCost as.length bs.length*(k+1)+
      (1+as.length*bs.length*(c+k+3+4))+4 := by
  let z:=crossRecords as bs
  have P:=flagCells_fee z.1 (fun a:A×B=>p a.1 a.2) k c (fun a=>H a.1 a.2)
  have L:z.1.length=as.length*bs.length:=by rw [show z.1=as ×ˢ bs from crossRecords_val ..,List.length_product]
  rw [L] at P
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ (crossRecords_cost as bs)) P) 4
#print axioms flagList_val
#print axioms pairFlag_read
#print axioms pairFlag_fee
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
