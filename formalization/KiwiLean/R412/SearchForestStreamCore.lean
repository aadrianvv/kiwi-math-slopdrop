import KiwiLean.R412.SearchForestPegWords
/-! Charged finite record combinators for the full stock serial stream.
Constructors allocate each list cell; concatenations pay for both measuring
and copying their left operand. All ordinals are generated in stream order. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.ForestMeter
variable {A B C D E:Type}
def mapRecords (f:A→B) : List A→List B×ℕ
  | [] => ([],1)
  | a::as => let q:=mapRecords f as; (f a::q.1,q.2+4)
theorem mapRecords_val (f:A→B) (as:List A) : (mapRecords f as).1=as.map f := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [mapRecords,List.map_cons,ih]
theorem mapRecords_cost (f:A→B) (as:List A) : (mapRecords f as).2=4*as.length+1 := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [mapRecords,ih,List.length_cons,Nat.mul_succ]
def stampRecords (i:ℕ) : List A→List (A×ℕ)×ℕ
  | [] => ([],1)
  | a::as => let q:=stampRecords (i+1) as; ((a,i)::q.1,q.2+5)
theorem stampRecords_val (i:ℕ) (as:List A) : (stampRecords i as).1=as.zipIdx i := by
  induction as generalizing i with
  | nil => rfl
  | cons a as ih => simp only [stampRecords,List.zipIdx_cons,ih]
theorem stampRecords_cost (i:ℕ) (as:List A) : (stampRecords i as).2=5*as.length+1 := by
  induction as generalizing i with
  | nil => rfl
  | cons a as ih => simp only [stampRecords,ih,List.length_cons,Nat.mul_succ]
def emitBlocks (f:A→List B×ℕ) : List A→List B×ℕ
  | [] => ([],1)
  | a::as => let p:=f a;let q:=emitBlocks f as;(p.1++q.1,p.2+q.2+2*p.1.length+4)
theorem emitBlocks_val (f:A→List B×ℕ) (as:List A) :
    (emitBlocks f as).1=as.flatMap (fun a=>(f a).1) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [emitBlocks,List.flatMap_cons,ih]
theorem emitBlocks_cost (f:A→List B×ℕ) (as:List A) (c l:ℕ) (h:∀a∈as,(f a).2≤c ∧ (f a).1.length≤l) :
    (emitBlocks f as).2≤1+as.length*(c+2*l+4) := by
  induction as with
  | nil => simp [emitBlocks]
  | cons a as ih =>
    have H:=h a (List.mem_cons_self);have F:=ih (fun x hx=>h x (List.mem_cons_of_mem _ hx))
    change (f a).2+(emitBlocks f as).2+2*(f a).1.length+4≤_
    rw [List.length_cons,Nat.succ_mul as.length];omega
def crossRecords (as:List A) (bs:List B) := emitBlocks (fun a=>mapRecords (a,·) bs) as
theorem crossRecords_val (as:List A) (bs:List B) : (crossRecords as bs).1=as ×ˢ bs := by
  induction as with
  | nil => rfl
  | cons a as ih => change (mapRecords (a,·) bs).1++(crossRecords as bs).1=_;rw [mapRecords_val,ih,List.product_cons]
def crossCost (a b:ℕ) := 1+a*((4*b+1)+2*b+4)
theorem crossRecords_cost (as:List A) (bs:List B) : (crossRecords as bs).2≤crossCost as.length bs.length := by
  apply emitBlocks_cost;intro a _;rw [mapRecords_cost,mapRecords_val,List.length_map];exact ⟨le_rfl,le_rfl⟩
theorem crossCost_mono {a A b B:ℕ} (u:a≤A) (v:b≤B) : crossCost a b≤crossCost A B := by unfold crossCost;gcongr
theorem projected_grid (xs:List A) (ys:List B) (f:A→C) (g:B→D) (q:C×D→E) :
    (xs ×ˢ ys).map (fun p=>q (f p.1,g p.2))=((xs.map f) ×ˢ (ys.map g)).map q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.product_cons,List.map_append,List.map_map]
    exact congrArg (fun t=>ys.map (fun y=>q (f x,g y))++t) ih
theorem indexed_member {xs:List A} {a:A} {j:ℕ} (h:(a,j)∈xs.zipIdx) : xs[j]?=some a := by
  obtain ⟨hj,e⟩:=List.mem_zipIdx' h
  exact List.getElem?_eq_some_iff.mpr ⟨hj,e.symm⟩
#print axioms emitBlocks_cost
#print axioms crossRecords_val
#print axioms crossRecords_cost
#print axioms indexed_member
end KiwiLean.R412.Routing.Diagram.Search.ForestMeter

