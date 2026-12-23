import KiwiLean.R412.SearchForestStreamCore
/-! Paid list operations for a packed, genuinely dependent blueprint
object. Keys themselves have the usual small type; the record may contain
a typed local clock alphabet (and hence live in the next universe). -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
universe u v
variable {A:Type u} {B:Type v}
def fieldMap (f:A→B×ℕ) : List A→List B×ℕ
  | []=>([],1)
  | a::as=>let p:=f a;let z:=fieldMap f as;(p.1::z.1,p.2+z.2+4)
theorem fieldMap_val (f:A→B×ℕ) (as:List A) : (fieldMap f as).1=as.map (fun x=>(f x).1) := by
  induction as with
  | nil=>rfl
  | cons a as ih=>simp only [fieldMap,List.map_cons,ih]
theorem fieldMap_work (f:A→B×ℕ) (as:List A) (c:ℕ) (F:∀a∈as,(f a).2≤c) :
    (fieldMap f as).2≤1+as.length*(c+4) := by
  induction as with
  | nil=>simp [fieldMap]
  | cons a as ih=>
    have H:=F a List.mem_cons_self;have V:=ih (fun t ht=>F t (List.mem_cons_of_mem _ ht))
    change (f a).2+(fieldMap f as).2+4≤_;rw [List.length_cons,Nat.succ_mul as.length];omega
def fieldFlat (f:A→List B×ℕ) : List A→List B×ℕ
  | []=>([],1)
  | a::as=>let p:=f a;let z:=fieldFlat f as;(p.1++z.1,p.2+z.2+2*p.1.length+4)
theorem fieldFlat_val (f:A→List B×ℕ) (as:List A) : (fieldFlat f as).1=as.flatMap (fun x=>(f x).1) := by
  induction as with
  | nil=>rfl
  | cons a as ih=>simp only [fieldFlat,List.flatMap_cons,ih]
theorem fieldFlat_work (f:A→List B×ℕ) (as:List A) (c m:ℕ) (F:∀a∈as,(f a).2≤c ∧ (f a).1.length≤m) :
    (fieldFlat f as).2≤1+as.length*(c+2*m+4) := by
  induction as with
  | nil=>simp [fieldFlat]
  | cons a as ih=>
    have H:=F a List.mem_cons_self;have V:=ih (fun t ht=>F t (List.mem_cons_of_mem _ ht))
    change (f a).2+(fieldFlat f as).2+2*(f a).1.length+4≤_;rw [List.length_cons,Nat.succ_mul as.length];omega
#print axioms fieldMap_work
#print axioms fieldFlat_work
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter

