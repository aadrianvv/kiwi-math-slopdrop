import KiwiLean.R412.SearchTapeDecision

/-! Initial work before the LP loop: write the two dyadic bit strings,
actually build each homogeneous row, enumerate both added box sides, and
charge all source-row and coordinate reads. -/
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 8192
namespace KiwiLean.R412.BitWork
open Adaptive Adaptive.Rescale
open Adaptive.ExactLP (Row)
variable {ι : Type} {m : ℕ}

def initWidth (m N s : ℕ) := s+2+(m+1)+(ExactLP.slackBits m N s+1)+4
def affineBill (m b : ℕ) := 1+(m+1)*(4*(m+1)+qUnit b+qUnit (3*b+2)+15)+(m+2)*(m+3)+3

theorem emitScaled_work {n : ℕ} (u : Fraction) (c : Fin n→Fraction×ℕ) (B W : ℕ)
    (hu : u.width≤B) (ht : ∀j,(c j).1.width≤B) (hc : ∀j,(c j).2≤W) :
    (emitScaled u c).2≤1+n*((W+qUnit B+2)+3)+(n+1)*(n+2)+3 := by
  apply tabulate_work _ _
  intro j
  change (c j).2+(mulQ u _).2+2≤_
  exact Nat.add_le_add_right (Nat.add_le_add (hc j) (mulQ_work _ _ hu (ht j))) 2

theorem affineRows_work (u v : Fraction) (t : Inequality m) (b : ℕ) (h : 2≤b)
    (hu : u.width≤b) (hv : v.width≤b) (rhs : t.rhs.width≤b) (raw : ∀j,(t.row.fetch j).1.width≤b) :
    (mainMatrixRow u v t).2≤affineBill m b := by
  let c:=origCell t v
  have two : (bitsOf (-2)).width≤b := (by decide : (bitsOf (-2)).width≤2).trans h
  have W (j) : (c j).1.width≤3*b+2 ∧ (c j).2≤4*(m+1)+qUnit b+10 := by
    cases j using Fin.cases with
    | zero =>
      exact ⟨raw_sum_width rhs hv,(addQ_work _ _ rhs hv).trans (by omega)⟩
    | succ k =>
      have F:=fetch_work t.row k
      have P:=mulQ_work (bitsOf (-2)) (t.row.fetch k).1 two (raw k)
      exact ⟨(raw_prod_width two (raw k)).trans (by omega),by change (t.row.fetch k).2+(mulQ (bitsOf (-2)) (t.row.fetch k).1).2+3≤_; omega⟩
  apply (emitScaled_work u c (3*b+2) _ (hu.trans (by omega)) (fun k=>(W k).1) (fun k=>(W k).2)).trans
  unfold affineBill
  rw [show (4*(m+1)+qUnit b+10+qUnit (3*b+2)+2+3)=4*(m+1)+qUnit b+qUnit (3*b+2)+15 by omega]

theorem auxRows_work (u : Fraction) (b : ℕ) (h : 2≤b) (hu : u.width≤b) (neg : Bool) (i : Fin (m+1)) :
    (auxMatrixRow u neg i).2≤affineBill m b := by
  have cap (j : Fin (m+1)) : (boxVal neg i j).width≤2 := by
    unfold boxVal; split <;> split <;> first | decide | split <;> first | decide | cases neg <;> decide
  apply (emitScaled_work u _ (3*b+2) (4*(m+1)+7) (hu.trans (by omega))
    (fun j=>(cap j).trans (by omega)) (fun _=>le_rfl)).trans
  unfold affineBill
  have W:4*(m+1)+7+qUnit (3*b+2)+2+3≤4*(m+1)+qUnit b+qUnit (3*b+2)+15 := by omega
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left (m+1) W) 1) _) 3

def outputMatrixBill (m R N s : ℕ) :=
  let q:=affineBill m (initWidth m N s)
  (1+R*((q+2)+3))+(1+(m+1)*((q+3)+3))+(1+(m+1)*((q+3)+3))+
    R+(m+2)^2+(s+2+(m+1))+(ExactLP.slackBits m N s+1)+12

theorem homogeneous_work (ps : List (ι×Inequality m)) (N s : ℕ)
    (small : ∀p∈ps,p.2.rhs.width≤s+1 ∧ ∀j,(p.2.row.fetch j).1.width≤s+1) :
    (homogeneous ps N s).2≤outputMatrixBill m ps.length N s := by
  let b:=initWidth m N s
  let q:=affineBill m b
  let u:=marginWord (s+2+(m+1)); let v:=marginWord (ExactLP.slackBits m N s+1)
  have ub : u.width≤b := by unfold u; rw [marginWord_width]; dsimp [b,initWidth]; omega
  have vb : v.width≤b := by unfold v; rw [marginWord_width]; dsimp [b,initWidth]; omega
  have H : 2≤b := by dsimp [b,initWidth]; omega
  have sb : s+1≤b := by dsimp [b,initWidth]; omega
  let f (p : ι×Inequality m) := let z:=mainMatrixRow u v p.2; (((Sum.inl p.1 : Row ι m),z.1),z.2+2)
  let aux (neg : Bool) (k : Fin (m+1)) := let z:=auxMatrixRow u neg k
    (((if neg then Sum.inr (Sum.inr k) else Sum.inr (Sum.inl k) : Row ι m),z.1),z.2+3)
  let inds := List.finRange (m+1)
  have A:=(gather_cost f ps (q+2) (fun p hp=>Nat.add_le_add_right (affineRows_work u v p.2 b H ub vb
    ((small p hp).1.trans sb) (fun j=>((small p hp).2 j).trans sb)) 2))
  have C (neg : Bool) : (gather (aux neg) inds).2≤1+(m+1)*((q+3)+3) := by
    simpa only [inds,List.length_finRange] using gather_cost (aux neg) inds (q+3)
      (fun z _=>Nat.add_le_add_right (auxRows_work u b H ub neg z) 3)
  have E:=C false; have F:=C true
  have T:=Nat.add_le_add (Nat.add_le_add A E) F
  change (gather f ps).2+(gather (aux false) inds).2+(gather (aux true) inds).2+ps.length+(m+2)^2+
    (s+2+(m+1))+(ExactLP.slackBits m N s+1)+12 ≤ (1+ps.length*((q+2)+3))+(1+(m+1)*((q+3)+3))+
    (1+(m+1)*((q+3)+3))+ps.length+(m+2)^2+(s+2+(m+1))+(ExactLP.slackBits m N s+1)+12
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right T _) _) _) _) 12

#print axioms homogeneous_work
end KiwiLean.R412.BitWork
