import KiwiLean.R412.ConePlan
import KiwiLean.R412.SearchBFSTableWork

/-! Stored searches used by the low-stretch preprocessing meter. No quantifier
over vertices or nested costed predicate is counted as a single operation. -/
set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Routing.Diagram.Search.ForestMeter
open Stretch.Cone.Run
variable {X : Type}

def firstQ (p : X → Bool × ℕ) (o : X) : List X → X × ℕ
  | [] => (o,1)
  | x::xs =>
    let q:=p x
    if q.1 then (x,q.2+2) else
    let t:=firstQ p o xs
    (t.1,q.2+2+t.2)

theorem firstQ_value (p : X → Bool × ℕ) (o : X) (xs:List X) :
    (firstQ p o xs).1=first (fun x=>(p x).1) o xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h:(p x).1 <;> simp [firstQ,first,h,ih]

theorem firstQ_work (p : X → Bool × ℕ) (b : ℕ) (hp : ∀x,(p x).2≤b) (o : X) (xs:List X) :
    (firstQ p o xs).2≤xs.length*(b+2)+1 := by
  induction xs with
  | nil => simp [firstQ]
  | cons x xs ih =>
    have hx:=hp x
    cases h:(p x).1 <;> simp only [firstQ,h,Bool.false_eq_true,ite_false,ite_true,List.length_cons,Nat.succ_mul] <;> omega

/-- Deliberately traverse all elements: this pays for callbacks on both true and false outcomes. -/
def allQ (p : X → Bool × ℕ) : List X→Bool × ℕ
  | [] => (true,1)
  | x::xs => let q:=p x; let t:=allQ p xs; (q.1 && t.1,q.2+2+t.2)

theorem allQ_iff (p : X → Bool × ℕ) (xs : List X) :
    (allQ p xs).1=true ↔ ∀x∈xs,(p x).1=true := by
  induction xs with
  | nil => simp [allQ]
  | cons x xs ih => simp [allQ, ih]

theorem allQ_work (p : X → Bool × ℕ) (b : ℕ) (hp : ∀x,(p x).2≤b) (xs:List X) :
    (allQ p xs).2≤xs.length*(b+2)+1 := by
  induction xs with
  | nil => simp [allQ]
  | cons x xs ih =>
    have hx:=hp x
    simp only [allQ,List.length_cons,Nat.succ_mul]
    omega

def anyQ (p : X → Bool × ℕ) (xs : List X) :=
  let t:=allQ (fun x=>let q:=p x; (!q.1,q.2+1)) xs
  (!t.1,t.2+1)

theorem anyQ_iff (p : X → Bool × ℕ) (xs : List X) :
    (anyQ p xs).1=true ↔ ∃x∈xs,(p x).1=true := by
  simp [anyQ,← Bool.not_eq_true,allQ_iff]

theorem anyQ_work (p : X → Bool × ℕ) (b : ℕ) (hp : ∀x,(p x).2≤b) (xs:List X) :
    (anyQ p xs).2≤xs.length*(b+3)+2 := by
  have h:=allQ_work (fun x=>let q:=p x; (!q.1,q.2+1)) (b+1) (fun x=>Nat.add_le_add_right (hp x) 1) xs
  exact Nat.add_le_add_right h 1

variable [DecidableEq X]

def maskList (p:X→Bool×ℕ) : List X→Finset X×ℕ
  | [] => (∅,0)
  | x::xs => let q:=p x; let t:=maskList p xs
             (if q.1 then insert x t.1 else t.1,q.2+t.1.card+3+t.2)

theorem maskList_value (p:X→Bool×ℕ) (xs:List X) :
    (maskList p xs).1=xs.toFinset.filter (fun x=>(p x).1=true) := by
  induction xs with
  | nil => simp [maskList]
  | cons x xs ih => cases h:(p x).1 <;> simp [maskList,h,ih,filter_insert]

theorem maskList_count (p:X→Bool×ℕ) (xs:List X) : (maskList p xs).1.card ≤ xs.length :=
  (congrArg Finset.card (maskList_value p xs)).le.trans ((card_filter_le ..).trans (List.toFinset_card_le _))

theorem maskList_work (p:X→Bool×ℕ) (b:ℕ) (hp : ∀x,(p x).2≤b) (xs:List X) :
    (maskList p xs).2≤xs.length*(b+xs.length+3) := by
  induction xs with
  | nil => simp [maskList]
  | cons x xs ih =>
    have hc:=maskList_count p xs
    have hx:=hp x
    change (p x).2+(maskList p xs).1.card+3+(maskList p xs).2≤_
    rw [List.length_cons,Nat.succ_mul]
    calc
      _ ≤ (b+xs.length+1+3)+xs.length*(b+(xs.length+1)+3) :=
        Nat.add_le_add (by omega) (ih.trans (Nat.mul_le_mul_left _ (by omega)))
      _ = _ := by omega

/-- Actual ordered restriction of the complete vertex list. Every input cell
is charged the full linear set-membership test and filter overhead. -/
def membersQ (xs:List X) (S:Finset X) :=
  (xs.filter (fun x=>decide (x∈S)),xs.length*(S.card+3)+1)

theorem membersQ_mem (xs:List X) (hv:∀u,u∈xs) (S:Finset X) (x:X) :
    x∈(membersQ xs S).1 ↔ x∈S := by simp [membersQ,hv]

theorem membersQ_size (xs:List X) (S:Finset X) : (membersQ xs S).1.length≤xs.length :=
  List.length_filter_le ..

def maskQ (xs:List X) (p:X→Bool×ℕ) (S:Finset X) :=
  let v:=membersQ xs S
  let t:=maskList p v.1
  (t.1,t.2+v.2+1)

theorem maskQ_value (xs:List X) (hv:∀u,u∈xs) (p:X→Bool×ℕ) (S:Finset X) :
    (maskQ xs p S).1=S.filter (fun x=>(p x).1=true) := by
  ext x
  simp [maskQ,maskList_value,membersQ_mem xs hv]

theorem maskQ_work (xs:List X) (p:X→Bool×ℕ) (b:ℕ) (hp:∀x,(p x).2≤b) (S:Finset X) :
    (maskQ xs p S).2≤xs.length*(b+xs.length+3)+xs.length*(S.card+3)+2 := by
  have h:=maskList_work p b hp (membersQ xs S).1
  have hs:=membersQ_size xs S
  have hm:=Nat.mul_le_mul hs (show b+(membersQ xs S).1.length+3≤b+xs.length+3 by omega)
  change (maskList p (membersQ xs S).1).2+(xs.length*(S.card+3)+1)+1≤_
  omega

#print axioms firstQ_work
#print axioms allQ_iff
#print axioms anyQ_iff
#print axioms maskQ_value
#print axioms maskQ_work
end KiwiLean.R412.Routing.Diagram.Search.ForestMeter
