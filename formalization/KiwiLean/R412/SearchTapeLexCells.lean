import KiwiLean.R412.SearchTapeMinimumBudget
import KiwiLean.R412.SearchTapePhysicalBox
import KiwiLean.R412.LPLexicographic

/-! Emit and retain the actual minimizing coordinate values. Reading the
first entry with a coordinate reproduces function-update order even if
the supplied coordinate sweep repeats an address. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Adaptive
variable {r m : ℕ}

theorem unitWord_read (i : Fin m) : (unitWord i).1.point=ExactLP.unit i := by
  funext j; unfold TapeRow.point unitWord; rw [fetch_tabulate]
  change (if (idxEq j i).1=true then bitsOf 1 else bitsOf 0).read = if i=j then 1 else 0
  by_cases e : j=i
  · have H:=(idxEq_spec j i).1.mpr (congrArg Fin.val e)
    rw [ite_eq_left H,ite_eq_left e.symm];exact bitsOf_read _
  have H : ¬ (idxEq j i).1=true := fun z=>e (Fin.ext ((idxEq_spec j i).1.mp z))
  rw [ite_eq_right H,ite_eq_right (Ne.symm e)];exact bitsOf_read _

theorem unitWord_ok (i : Fin m) : (unitWord i).1.ok := by
  intro j; unfold unitWord; rw [fetch_tabulate]
  change CertifiedTape (if (idxEq j i).1=true then bitsOf 1 else bitsOf 0)
  split <;> exact certified_bits _

theorem unitWord_fee (i : Fin m) : (unitWord i).2≤1+m*(2*m+8)+(m+1)*(m+2)+3 := by
  apply tabulate_work _ (2*m+5)
  intro j; change (idxEq j i).2+3≤_; have K:=(idxEq_spec j i).2; have := j.isLt; omega

theorem pickWord_cost (i : Fin m) (l : List (Fin m×Fraction)) :
    (pickWord i l).2≤1+l.length*(2*m+5) := by
  induction l with
  | nil=>simp [pickWord]
  | cons p l ih =>
    rcases p with ⟨j,x⟩; have ee:=(idxEq_spec i j).2; have := i.isLt
    rw [pickWord,List.length_cons,Nat.succ_mul]; dsimp only; split <;> omega

theorem pickWord_ok (i : Fin m) (l : List (Fin m×Fraction)) (H : ∀p∈l,CertifiedTape p.2) :
    CertifiedTape (pickWord i l).1 := by
  induction l with
  | nil=>exact certified_bits _
  | cons p l ih=>rcases p with ⟨j,x⟩; rw [pickWord]; dsimp only; split
                 · exact H _ (List.mem_cons_self ..)
                 exact ih (fun p hp=>H p (List.mem_cons_of_mem _ hp))

theorem pickWord_cons_read (j i:Fin m) (x:Fraction) (l:List (Fin m×Fraction)) :
    (pickWord j ((i,x)::l)).1.read=Function.update (fun a=>(pickWord a l).1.read) i x.read j := by
  by_cases e:j=i
  · subst j;rw [Function.update_self]
    change (if (idxEq i i).1=true then (x,(idxEq i i).2+2) else ((pickWord i l).1,(idxEq i i).2+(pickWord i l).2+3)).1.read=_
    rw [ite_eq_left ((idxEq_spec i i).1.mpr rfl)]
  rw [Function.update_of_ne e]
  change (if (idxEq j i).1=true then (x,(idxEq j i).2+2) else ((pickWord j l).1,(idxEq j i).2+(pickWord j l).2+3)).1.read=_
  rw [ite_eq_right (fun eq=>e (Fin.ext ((idxEq_spec j i).1.mp eq)))]

theorem pickWord_cons_ok (i:Fin m) (x:Fraction) (l:List (Fin m×Fraction))
    (ok:CertifiedTape x) (rest:∀p∈l,CertifiedTape p.2):∀p∈((i,x)::l),CertifiedTape p.2:=by
  intro p h;rcases List.mem_cons.mp h with rfl|ht
  · exact ok
  exact rest p ht
#print axioms unitWord_read
#print axioms pickWord_cons_read
end KiwiLean.R412.BitWork
