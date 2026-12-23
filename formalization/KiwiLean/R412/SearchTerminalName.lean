import KiwiLean.R412.SearchTerminalCuts
import KiwiLean.R412.RationalPanel

/-! Literal arithmetic for panel lengths, margins, orientations and initial
scores. Flags and base indices are finite static metadata, while prices
and scores are reads of the actual signal tape. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Perturbation.Exact

def conditionalPaid (flag : Bool×ℕ) (p : Fraction×ℕ) : Fraction×ℕ :=
  (if flag.1 then p.1 else zeroTape,flag.2+p.2+2)

theorem conditionalPaid_spec (flag : Bool×ℕ) (p : Fraction×ℕ)
    (hp : CertifiedTape p.1) : CertifiedTape (conditionalPaid flag p).1 ∧
    (conditionalPaid flag p).1.read=(if flag.1 then p.1.read else 0) := by
  cases h:flag.1 <;> simp [conditionalPaid,h,hp,zeroTape_ok.1,show CertifiedTape zeroTape from certified_bits 0]

def terminalScaled (a l : Fraction×ℕ) := timesPaid a l
def terminalMargin (a l r : Fraction×ℕ) := subPaid r (terminalScaled a l)
def terminalEnd (flag : Bool×ℕ) (a l r : Fraction×ℕ) := conditionalPaid flag (terminalMargin a l r)
def terminalCutCost (back front : Bool×ℕ) (a l r : Fraction×ℕ) :=
  addPaid (addPaid (terminalEnd back a l r) (terminalScaled a l)) (terminalEnd front a l r)
def terminalShift (back reverse : Bool×ℕ) (a l r : Fraction×ℕ) :=
  addPaid (terminalEnd back a l r) (conditionalPaid reverse (terminalScaled a l))
def terminalSign (reverse : Bool×ℕ) : Fraction×ℕ :=
  (if reverse.1 then bitsOf (-1) else bitsOf 1,reverse.2+2)
theorem terminalSign_spec (reverse : Bool×ℕ) : CertifiedTape (terminalSign reverse).1 ∧
    (terminalSign reverse).1.read=(if reverse.1 then -1 else 1) := by
  cases h:reverse.1 <;> simp [terminalSign,h,certified_bits,bitsOf_read]

def terminalInitial (back reverse : Bool×ℕ) (a l r score : Fraction×ℕ) :=
  addPaid (terminalShift back reverse a l r) (timesPaid (terminalSign reverse) (timesPaid a score))

theorem terminalEnd_spec (flag : Bool×ℕ) (a l r : Fraction×ℕ) (hr : CertifiedTape r.1) :
    CertifiedTape (terminalEnd flag a l r).1 ∧
    (terminalEnd flag a l r).1.read=(if flag.1 then r.1.read-a.1.read*l.1.read else 0) := by
  obtain ⟨H,E⟩:=conditionalPaid_spec flag (terminalMargin a l r) (subPaid_cert ..)
  refine ⟨H,E.trans ?_⟩
  rw [terminalMargin,terminalScaled,subPaid_read hr (timesPaid_cert ..),timesPaid_read]

theorem terminalCutCost_spec (back front : Bool×ℕ) (a l r : Fraction×ℕ) (hr : CertifiedTape r.1) :
    CertifiedTape (terminalCutCost back front a l r).1 ∧
    (terminalCutCost back front a l r).1.read=
      (if back.1 then r.1.read-a.1.read*l.1.read else 0)+a.1.read*l.1.read+
      (if front.1 then r.1.read-a.1.read*l.1.read else 0) := by
  have B:=terminalEnd_spec back a l r hr
  have F:=terminalEnd_spec front a l r hr
  refine ⟨addPaid_cert ..,?_⟩
  unfold terminalCutCost terminalScaled
  rw [addPaid_read (addPaid_cert ..) F.1,addPaid_read B.1 (timesPaid_cert ..),B.2,F.2,timesPaid_read]

theorem terminalShift_spec (back reverse : Bool×ℕ) (a l r : Fraction×ℕ) (hr : CertifiedTape r.1) :
    CertifiedTape (terminalShift back reverse a l r).1 ∧
    (terminalShift back reverse a l r).1.read=
      (if back.1 then r.1.read-a.1.read*l.1.read else 0)+(if reverse.1 then a.1.read*l.1.read else 0) := by
  have B:=terminalEnd_spec back a l r hr
  have R:=conditionalPaid_spec reverse (terminalScaled a l) (timesPaid_cert ..)
  refine ⟨addPaid_cert ..,?_⟩
  unfold terminalShift
  rw [addPaid_read B.1 R.1,B.2,R.2,terminalScaled,timesPaid_read]

theorem terminalInitial_spec (back reverse : Bool×ℕ) (a l r score : Fraction×ℕ) (hr : CertifiedTape r.1) :
    CertifiedTape (terminalInitial back reverse a l r score).1 ∧
    (terminalInitial back reverse a l r score).1.read=
      (if back.1 then r.1.read-a.1.read*l.1.read else 0)+(if reverse.1 then a.1.read*l.1.read else 0)+
      (if reverse.1 then -1 else 1)*(a.1.read*score.1.read) := by
  have S:=terminalShift_spec back reverse a l r hr
  refine ⟨addPaid_cert ..,?_⟩
  unfold terminalInitial
  rw [addPaid_read S.1 (timesPaid_cert ..),S.2,timesPaid_read,timesPaid_read,(terminalSign_spec reverse).2]

#print axioms terminalCutCost_spec
#print axioms terminalInitial_spec
end KiwiLean.R412.BitWork
