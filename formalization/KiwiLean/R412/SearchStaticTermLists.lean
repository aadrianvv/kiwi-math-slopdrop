import KiwiLean.R412.SearchStaticLPColumns
/-! Genuine finite address stores for LP sparse templates. Each address is
produced and read at its charged cost; the output is a paid copy of every
occurrence, including repeats. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive
namespace SparseMeter
variable {A:Type} {m:ℕ}
abbrev Ref (m:ℕ) := Fin m×ℕ
abbrev LeftRight (m:ℕ) := List (Fin m)×List (Fin m)
abbrev Emission (m:ℕ) := LeftRight m×ℕ
def refs (f:A→Ref m) : List A→List (Fin m)×ℕ
  | []=>([],1)
  | a::as=>let p:=f a;let z:=refs f as;(p.1::z.1,p.2+z.2+m+5)
theorem refs_val (f:A→Ref m) (l:List A) : (refs f l).1=l.map (fun x=>(f x).1) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>simp only [refs,List.map_cons,ih]
theorem refs_work (f:A→Ref m) (l:List A) (C:ℕ) (H:∀x∈l,(f x).2≤C) :
    (refs f l).2≤1+l.length*(C+m+5) := by
  induction l with
  | nil=>simp [refs]
  | cons a l ih=>
    have F:=H a List.mem_cons_self;have T:=ih (fun x hx=>H x (List.mem_cons_of_mem _ hx))
    change (f a).2+(refs f l).2+m+5≤1+(l.length+1)*(C+m+5);rw [Nat.succ_mul];omega
def pairOut (a b:List (Fin m)×ℕ) : Emission m:=((a.1,b.1),a.2+b.2+4)
def small (p q:List (Ref m)) : Emission m:=pairOut (refs id p) (refs id q)
def semantic (u:SparseRow m) : LeftRight m := (u.left,u.right)
theorem small_val (p q:List (Ref m)) : (small p q).1=(p.map Prod.fst,q.map Prod.fst) := by
  simp only [small,pairOut,refs_val];rfl
def smallTicks (m W:ℕ) := 2*(1+3*(W+m+5))+4
theorem small_work (p q:List (Ref m)) (W:ℕ) (hp:p.length≤3) (hq:q.length≤3)
    (P:∀x∈p,x.2≤W) (Q:∀x∈q,x.2≤W) : (small p q).2≤smallTicks m W := by
  have C:=(refs_work id p W P).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hp) 1)
  have D:=(refs_work id q W Q).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hq) 1)
  change _+_+4≤2*(1+3*(W+m+5))+4;omega
def guard (q:Bool×ℕ) (t:Unit→Emission m) : Emission m :=
  if q.1 then let r:=t ();(r.1,q.2+r.2+3) else (([],[]),q.2+3)
theorem guard_val (q:Bool×ℕ) (t:Unit→Emission m) : (guard q t).1=if q.1 then (t ()).1 else ([],[]) := by
  cases h:q.1 <;> simp [guard,h]
theorem guard_work (q:Bool×ℕ) (t:Unit→Emission m) (w u:ℕ) (F:q.2≤w) (T:q.1=true→(t ()).2≤u) :
    (guard q t).2≤w+u+3 := by
  cases h:q.1 <;> simp only [guard,h,Bool.false_eq_true,ite_false,ite_true]
  · omega
  · have K:=T h;omega
def two (p q:Bool×ℕ) : Bool×ℕ:=(p.1 && q.1,p.2+q.2+3)
def refee (a:Emission m) (t:ℕ) : Emission m:=(a.1,a.2+t+3)
def extendRef (k:A×ℕ) (f:A→Ref m) : Ref m:=let y:=f k.1;(y.1,k.2+y.2+3)
def mappedLeft (f:A→Ref m) (as:List A) : Emission m:=pairOut (refs f as) ([],1)
def mappedRight (f:A→Ref m) (as:List A) : Emission m:=pairOut ([],1) (refs f as)
theorem mappedLeft_val (f:A→Ref m) (as:List A) : (mappedLeft f as).1=(as.map (fun a=>(f a).1),[]) := by
  simp only [mappedLeft,pairOut,refs_val]
theorem mappedRight_val (f:A→Ref m) (as:List A) : (mappedRight f as).1=([],as.map (fun a=>(f a).1)) := by
  simp only [mappedRight,pairOut,refs_val]
def batchTicks (m w:ℕ) := 8+1+w*(2*w+3+m+5)
theorem mapped_work (f:A→Ref m) (as:List A) (w:ℕ) (L:as.length≤w) (F:∀a∈as,(f a).2≤2*w+3) :
    (mappedLeft f as).2≤batchTicks m w ∧ (mappedRight f as).2≤batchTicks m w := by
  have P:=(refs_work f as (2*w+3) F).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ L) 1)
  change (refs f as).2+1+4≤_ ∧ 1+(refs f as).2+4≤_;unfold batchTicks;omega
#print axioms refs_work
#print axioms small_work
#print axioms mapped_work
end SparseMeter
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter

