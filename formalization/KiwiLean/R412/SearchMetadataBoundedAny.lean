import KiwiLean.R412.SearchForestProbes
/-! Member-dependent callback bills for finite physical scans. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.ForestMeter
variable {A:Type}
theorem allQ_mem_work (f:A→Bool×ℕ) (b:ℕ) (l:List A) (H:∀x∈l,(f x).2≤b) :
    (allQ f l).2≤l.length*(b+2)+1 := by
  induction l with
  | nil=>simp [allQ]
  | cons a r ih=>
    have h:=ih (fun x hx=>H x (List.mem_cons_of_mem _ hx));have e:=H a List.mem_cons_self
    simp only [allQ,List.length_cons,Nat.succ_mul];omega
theorem anyQ_mem_work (f:A→Bool×ℕ) (b:ℕ) (l:List A) (H:∀x∈l,(f x).2≤b) :
    (anyQ f l).2≤l.length*(b+3)+2 := by
  have P:=allQ_mem_work (fun i=>let q:=f i;(!q.1,q.2+1)) (b+1) l (fun x hx=>Nat.add_le_add_right (H x hx) 1)
  exact Nat.add_le_add_right P 1
def separated (f g:A→Bool×ℕ) (l:List A) :=
  allQ (fun u=>let a:=f u;let b:=g u;(!(a.1&&b.1),a.2+b.2+4)) l
theorem separated_true (f g:A→Bool×ℕ) (l:List A) (al:∀x,x∈l) (S T:Finset A)
    (F:∀x,(f x).1=true↔x∈S) (G:∀x,(g x).1=true↔x∈T) :
    (separated f g l).1=true ↔ Disjoint S T := by
  have B (p q:Bool): (!(p&&q))=true ↔ (p=true→q=true→False) := by cases p <;>cases q <;>decide
  simp only [separated,allQ_iff,B,F,G,al,true_implies,Finset.disjoint_left]
theorem separated_fee (f g:A→Bool×ℕ) (l:List A) (u v:ℕ) (F:∀x∈l,(f x).2≤u) (G:∀x∈l,(g x).2≤v):
    (separated f g l).2≤l.length*(u+v+4+2)+1 :=
  allQ_mem_work _ _ l (fun x hx=>Nat.add_le_add_right (Nat.add_le_add (F x hx) (G x hx)) 4)
#print axioms anyQ_mem_work
#print axioms separated_true
#print axioms separated_fee
end KiwiLean.R412.Routing.Diagram.Search.ForestMeter
