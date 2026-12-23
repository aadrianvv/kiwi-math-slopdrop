import KiwiLean.R412.SearchTapeMatrixBudget
import KiwiLean.R412.GuessResources

/-! A uniform polynomial for *each* decision on an explicitly stored
canonical input matrix, including all rescalings on an infeasible input.
The only callback is equality of stored row addresses with its own
finite-symbol implementation cost; no optimization or feasibility oracle
is an input to the machine. -/
set_option autoImplicit false
set_option maxHeartbeats 250000
namespace KiwiLean.R412.BitWork
open Adaptive Adaptive.Rescale
open Adaptive.ExactLP (Row)
variable {ι : Type} {m : ℕ}

def inputOK (ps : List (ι×Inequality m)) := ∀p∈ps,CertifiedTape p.2.rhs ∧ p.2.row.ok

def digitalBill (m R N s E : ℕ) :=
  let r:=ExactLP.rowCount m N
  let L:=ExactLP.budget m N s
  let K:=rounds r L
  let B:=ExactLP.matrixBits m N s+K*stepDen (m+1) K
  (outputMatrixBill m R N s)+32*(grid (m+1) K+2)^2+
    (1+K*scanBill (m+1) (R+((m+1)+(m+1))) B L K (passes r K) E)+8

theorem digitalDecision_work [Fintype ι] [DecidableEq ι] (P : System ι m)
    (ps : List (ι×Inequality m)) (h : HoldsRows P ps) (ok : inputOK ps)
    (E s : ℕ) (hs : P.bits s) (eq : Row ι m→Row ι m→Bool×ℕ)
    (e : ∀u v,(eq u v).1=true ↔ u=v) (efee : ∀u v,(eq u v).2≤E) :
    (digitalDecision eq ps (Fintype.card ι) s).2≤digitalBill m ps.length (Fintype.card ι) s E := by
  let N:=Fintype.card ι
  let K:=rounds (ExactLP.rowCount m N) (ExactLP.budget m N s)
  let B:=ExactLP.matrixBits m N s+K*stepDen (m+1) K
  let rows:=homogeneous ps N s
  let den:=emitSmall (grid (m+1) K)
  have size (p) (hp : p∈ps) : p.2.rhs.width≤s+1 ∧ ∀j,(p.2.row.fetch j).1.width≤s+1 := by
    obtain ⟨rhs,row,_⟩:=h p hp
    have ov:=ok p hp
    constructor
    · exact ov.1.2 _ (rhs ▸ (hs p.1).1.within)
    intro j
    apply (ov.2 j).2
    change Within (s+1) (p.2.row.point j)
    rw [row]; exact ((hs p.1).2 j).within
  have C:=homogeneous_work ps N s size
  have ready : Ready (ExactLP.matrix P s) (ExactLP.matrixBits m N s) :=
    ⟨ExactLP.matrix_size hs,ExactLP.input_grid hs⟩
  have DK:=emitSmall_work (grid (m+1) K)
  have S:=tapeScan_cost eq e E efee (ExactLP.budget m N s) K (rounds_pos ..) den.1 (emitSmall_number _)
    DK.1 B K (ExactLP.matrixBits m N s) le_rfl _ ready rows.1 (homogeneous_aligned P ps h s)
  have length : rows.1.length=ps.length+((m+1)+(m+1)) := by
    have H:=congrArg List.length (homogeneous_names ps N s)
    simpa only [List.length_map,ExactLP.rows_length] using H
  dsimp only at S; rw [ExactLP.card_rows,length] at S
  change rows.2+den.2+(tapeScan _ _ _ _ _ _).2+8≤_
  unfold digitalBill
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add C DK.2) S) 8

theorem digitalCost_polynomial {α : Type} {n m R N s E : α→ℕ}
    (hm : Growth n m) (hr : Growth n R) (hN : Growth n N)
    (hs : Growth n s) (he : Growth n E) :
    Growth n (fun i=>digitalBill (m i) (R i) (N i) (s i) (E i)) := by
  unfold digitalBill outputMatrixBill affineBill initWidth scanBill normBill normWidth scaledBill
    startPass passBill passWidth addCost gridRoundBill contractBill mixedWidth termBill
    roundBudget pivotBill probeCost dotCharge qUnit normCharge
    ExactLP.rowCount ExactLP.budget ExactLP.slackBits vertexBits ExactLP.matrixBits grid stepDen rounds passes
  dsimp only
  repeat' first | assumption | apply Growth.const | apply Growth.add | apply Growth.mul | apply Growth.pow

#print axioms digitalDecision_work
#print axioms digitalCost_polynomial
end KiwiLean.R412.BitWork
