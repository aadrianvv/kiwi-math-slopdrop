import KiwiLean.R412.SearchTapeDecisionCost

/-! No row-equality oracle in the ordinary indexed gate. Equality of small
row numbers really traverses the indices; all infeasible inputs are still
covered by the same polynomial independent of which signs are returned. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Adaptive
open Adaptive.ExactLP (Row)

def idxEq : ℕ→ℕ→Bool×ℕ
  | 0,0 => (true,2)
  | 0,_+1 => (false,2)
  | _+1,0 => (false,2)
  | a+1,b+1 => let t:=idxEq a b; (t.1,t.2+2)

theorem idxEq_spec (a b : ℕ) :
    ((idxEq a b).1=true ↔ a=b) ∧ (idxEq a b).2≤2*a+2 := by
  induction a generalizing b with
  | zero => cases b <;> simp [idxEq]
  | succ a ih =>
    cases b with
    | zero => simp [idxEq]
    | succ b =>
      exact ⟨(ih b).1.trans (by simp),(Nat.add_le_add_right (ih b).2 2).trans_eq (by omega)⟩

def rowEq {m r : ℕ} : Row (Fin r) m→Row (Fin r) m→Bool×ℕ
  | .inl a,.inl b => let z:=idxEq a b; (z.1,z.2+2)
  | .inr (.inl a),.inr (.inl b) => let z:=idxEq a b; (z.1,z.2+3)
  | .inr (.inr a),.inr (.inr b) => let z:=idxEq a b; (z.1,z.2+3)
  | _,_ => (false,3)

theorem rowEq_spec {m r : ℕ} (a b : Row (Fin r) m) :
    ((rowEq a b).1=true ↔ a=b) ∧ (rowEq a b).2≤2*(r+m+1)+5 := by
  rcases a with a|a|a <;> rcases b with b|b|b
  all_goals
    constructor
    · first | (simp [rowEq,Fin.ext_iff];done) | simpa [rowEq,Fin.ext_iff] using (idxEq_spec a.val b.val).1
    · dsimp only [rowEq];have H:=(idxEq_spec a.val b.val).2;have I:=a.isLt;omega

def binaryGate {m r : ℕ} (ps : List (Fin r×Inequality m)) (s : ℕ) := digitalDecision rowEq ps r s

theorem finiteGate_correct {m r : ℕ} (P : System (Fin r) m) (ps : List (Fin r×Inequality m))
    (h : HoldsRows P ps) (ok : inputOK ps) (all : ∀j,j∈ps.map Prod.fst)
    (s : ℕ) (H : P.bits s) (box : P.box) :
    ((binaryGate ps s).1=true ↔ ∃x,P.feasible x) ∧
    (binaryGate ps s).2≤digitalBill m ps.length r s (2*(r+m+1)+5) := by
  have E := digitalDecision_read P ps h rowEq (fun i j=>(rowEq_spec i j).1) s
  have C := digitalDecision_work P ps h ok (2*(r+m+1)+5) s H rowEq
    (fun i j=>(rowEq_spec i j).1) (fun i j=>(rowEq_spec i j).2)
  simp only [Fintype.card_fin] at E C
  exact ⟨E ▸ ExactLP.decision_spec all box H,C⟩

theorem finiteGate_polynomial : ∃k : ℕ, ∀ {m r : ℕ} (P : System (Fin r) m)
    (ps : List (Fin r×Inequality m)) (_ : HoldsRows P ps) (_ : inputOK ps) (s : ℕ) (_ : P.bits s),
    (binaryGate ps s).2 ≤ (m+r+ps.length+s+2)^k := by
  let size (x : ℕ×ℕ×ℕ×ℕ) := x.1+x.2.1+x.2.2.1+x.2.2.2
  have M : Growth size (fun x=>x.1) := Growth.small (by intro x; dsimp [size]; omega)
  have R : Growth size (fun x=>x.2.1) := Growth.small (by intro x; dsimp [size]; omega)
  have N : Growth size (fun x=>x.2.2.1) := Growth.small (by intro x; dsimp [size]; omega)
  have S : Growth size (fun x=>x.2.2.2) := Growth.small (by intro x; dsimp [size]; omega)
  obtain ⟨k,hk⟩:=digitalCost_polynomial M N R S (((Growth.const 2).mul ((R.add M).succ)).add (Growth.const 5))
  refine ⟨k,?_⟩
  intro m r P ps h ok s hs
  have C := digitalDecision_work P ps h ok (2*(r+m+1)+5) s hs rowEq
    (fun i j=>(rowEq_spec i j).1) (fun i j=>(rowEq_spec i j).2)
  rw [Fintype.card_fin] at C
  change (digitalDecision rowEq ps r s).2≤_
  exact C.trans (hk (m,r,ps.length,s))

#print axioms finiteGate_correct
#print axioms finiteGate_polynomial
end KiwiLean.R412.BitWork
