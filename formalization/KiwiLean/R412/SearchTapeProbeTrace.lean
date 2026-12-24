import KiwiLean.R412.SearchTapeClockPathCost
import KiwiLean.R412.ProbeSearch

/-! Recover the actual signed-column word picked by Bellman, not just
its rational cost. This is the word subsequently flattened by the first
violated adaptive probe and serialized as its exact separating row. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2304
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Adaptive
variable {X:Type} [DecidableEq X] {m:ℕ}

def traceWord (eq:X→X→Bool×ℕ) (links:X→X→List (Fin m)×ℕ) (direct:X→X→Fin m×ℕ)
    (x:TapeRow m) (xs:List X) (u v:X) :=
  let t:=vertexTable eq links direct x xs v (xs.length-1)
  let p:=lineMeter eq links direct x u v t.1
  (p.1,t.2+p.2+2*xs.length+4)

theorem traceWord_read [Fintype X] (eq:X→X→Bool×ℕ) (E:∀u v,(eq u v).1=true ↔ u=v)
    (links:X→X→List (Fin m)×ℕ) (direct:X→X→Fin m×ℕ) (x:TapeRow m) (ok:x.ok)
    (xs:List X) (len:xs.length=Fintype.card X) (u v:X) :
    (traceWord eq links direct x xs u v).1=Bellman.shortest (fun a b=>(links a b).1) (fun a b=>(direct a b).1)
      x.point xs u v := by
  change (lineMeter _ _ _ _ _ _ _).1=_
  rw [lineMeter_value eq E _ _ _ ok,vertexTable_value eq E _ _ _ ok,len];rfl

theorem traceWord_fee (eq:X→X→Bool×ℕ) (E:∀u v,(eq u v).1=true ↔ u=v)
    (links:X→X→List (Fin m)×ℕ) (direct:X→X→Fin m×ℕ) (x:TapeRow m) (ok:x.ok)
    (xs:List X) (u v:X) (s L C:ℕ) (hs:∀i,Short s (x.point i)) (ne:1≤xs.length)
    (lk:∀i j,(links i j).1.length≤L ∧ (links i j).2≤C)
    (dc:∀i j,(direct i j).2≤C) (ec:∀i j,(eq i j).2≤C) :
    (traceWord eq links direct x xs u v).2≤wholePathBill m xs.length L C s := by
  have B:=(pathMeter_work eq E links direct x ok xs u v s L C hs ne lk dc ec).1
  apply le_trans _ B
  change (_+_)+2*xs.length+4≤(_+_+_)+2*xs.length+5
  omega

def tracedBundle (path:ℕ→List (Fin m)×ℕ) (j:ℕ) :=
  let v:=gather path (List.range (j+1));let a:=v.1.flatten
  (a,v.2+2*a.length+4*(j+2)^2+3)

theorem tracedBundle_eq (p:ℕ→List (Fin m)×ℕ) (j:ℕ) :
    (tracedBundle p j).1=(bundle (fun i=>(p i).1) j).flatten := by
  change ((gather p (List.range (j+1))).1).flatten=_
  exact congrArg List.flatten (gather_rows p (List.range (j+1)))

theorem flatten_budget {α:Type} (l:List (List α)) (c:ℕ) (H:∀v∈l,v.length≤c) :
    l.flatten.length≤l.length*c := by
  induction l with
  | nil=>simp
  | cons a l ih=>
    rw [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul l.length c]
    have A:=H a List.mem_cons_self;have B:=ih (fun v hv=>H v (List.mem_cons_of_mem _ hv));omega

theorem tracedBundle_fee (p:ℕ→List (Fin m)×ℕ) (j c k:ℕ) (H:∀i≤j,(p i).1.length≤c ∧ (p i).2≤k) :
    (tracedBundle p j).1.length≤(j+1)*c ∧ (tracedBundle p j).2≤
      (1+(j+1)*(k+3))+2*((j+1)*c)+4*(j+2)^2+3 := by
  let l:=List.range (j+1);let a:=gather p l
  have L:a.1.length=j+1 := by rw [show a.1=l.map _ from gather_rows ..,List.length_map,List.length_range]
  have F:a.1.flatten.length≤(j+1)*c := by
    refine (flatten_budget _ _ ?_).trans_eq (congrArg (·*c) L)
    intro v hv;rw [show a.1=l.map _ from gather_rows ..,List.mem_map] at hv
    obtain ⟨q,hq,rfl⟩:=hv;exact (H _ (Nat.le_of_lt_succ (List.mem_range.mp hq))).1
  have T:=gather_cost p l k (fun i hi=>(H i (Nat.le_of_lt_succ (List.mem_range.mp hi))).2)
  rw [show l.length=j+1 from List.length_range] at T
  exact ⟨F,Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add T (Nat.mul_le_mul_left 2 F)) _) 3⟩

#print axioms traceWord_read
#print axioms traceWord_fee
#print axioms tracedBundle_fee
end KiwiLean.R412.BitWork
