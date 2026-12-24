import KiwiLean.R412.SearchStaticSparsePorts
/-! Raw live ticket tests and the literal order-preserving active-label
filter. Acceptance, optimizer success and geometry are never hypotheses. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.SparseMeter
open Adaptive
variable {X I E L:Type} {n:E→ℕ}
def selectLive (copy:ℕ) (f:I→Bool×ℕ) : List I→List I×ℕ
  | []=>([],1)
  | i::is=>let p:=f i;let q:=selectLive copy f is
           if p.1 then (i::q.1,p.2+q.2+copy+4) else (q.1,p.2+q.2+3)
theorem selectLive_val (copy:ℕ) (f:I→Bool×ℕ) (l:List I) :
    (selectLive copy f l).1=l.filter (fun i=>(f i).1) := by
  induction l with
  | nil=>rfl
  | cons i l ih=>cases H:(f i).1 <;> simp [selectLive,H,ih]
theorem selectLive_work (copy:ℕ) (f:I→Bool×ℕ) (l:List I) (W:ℕ) (H:∀i∈l,(f i).2≤W) :
    (selectLive copy f l).2≤1+l.length*(W+copy+4) := by
  induction l with
  | nil=>simp [selectLive]
  | cons i l ih=>
    have F:=H i List.mem_cons_self;have T:=ih (fun a ha=>H a (List.mem_cons_of_mem _ ha))
    cases e:(f i).1 <;> simp only [selectLive,e,Bool.false_eq_true,ite_false,ite_true,List.length_cons,Nat.succ_mul] <;>omega
def ticketLive (member:I→Bool×ℕ) (point:I→X→Bool×ℕ) (supp:E→X→Bool×ℕ)
    (e:Option E) (t:I×X×X) :=
  let v:=member t.1;let p:=point t.1 t.2.1;let q:=point t.1 t.2.2
  match e with
  | none=>two v (two p q)
  | some a=>two v (two (two p (supp a t.2.1)) (two q (supp a t.2.2)))
theorem ticketLive_val [DecidableEq X] [DecidableEq I] (T:RawMatrix X I L E n)
    (member:I→Bool×ℕ) (point:I→X→Bool×ℕ) (supp:E→X→Bool×ℕ)
    (M:∀i,(member i).1=true ↔ i∈T.labels) (P:∀i x,(point i x).1=true ↔x∈T.points i)
    (S:∀a x,(supp a x).1=true ↔x∈T.support a) (t:I×X×X) :
    (ticketLive member point supp none t).1=T.active T.points t ∧
    ∀a,(ticketLive member point supp (some a) t).1=T.active (fun i=>T.points i∩T.support a) t := by
  constructor
  · apply Bool.eq_iff_iff.mpr;simp only [ticketLive,two,Bool.and_eq_true,M,P,RawMatrix.active,decide_eq_true_iff]
  · intro a;apply Bool.eq_iff_iff.mpr
    simp only [ticketLive,two,Bool.and_eq_true,M,P,S,RawMatrix.active,decide_eq_true_iff,Finset.mem_inter]
theorem ticketLive_work (member:I→Bool×ℕ) (point:I→X→Bool×ℕ) (supp:E→X→Bool×ℕ)
    (W:ℕ) (M:∀i,(member i).2≤W) (P:∀i x,(point i x).2≤W)
    (S:∀a x,(supp a x).2≤W) (e:Option E) (t:I×X×X) :
    (ticketLive member point supp e t).2≤5*W+12 := by
  have K:=M t.1;have U:=P t.1 t.2.1;have V:=P t.1 t.2.2
  cases e with
  | none=>simp only [ticketLive,two];omega
  | some e=>have H:=S e t.2.1;have J:=S e t.2.2;simp only [ticketLive,two];omega
#print axioms selectLive_work
#print axioms ticketLive_val
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.SparseMeter
