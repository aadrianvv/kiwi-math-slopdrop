import KiwiLean.R412.SearchTerminalCuts
import KiwiLean.R412.RationalSharing

/-! Literal sharing decision for each measured chart and pair. Both
eligibility checks and the half-open integer-floor equality are executed
even for erroneous guesses; no geometric correctness is assumed. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Perturbation.Exact

def signedRat (z : Signed) : Fraction := ⟨z,[true]⟩
theorem signedRat_read (z : Signed) : (signedRat z).read=(z.read:ℚ) := by
  simp [signedRat,Fraction.read,Rat.mkRat_eq_div,value]
theorem signedRat_valid (z : Signed) : (signedRat z).valid := by
  simp [signedRat,Fraction.valid,value]

def signedEqual (a b : Signed×ℕ) : Bool×ℕ :=
  equalPaid (signedRat a.1,a.2) (signedRat b.1,b.2)
theorem signedEqual_read (a b : Signed×ℕ) :
    (signedEqual a b).1=true ↔ a.1.read=b.1.read := by
  unfold signedEqual equalPaid
  rw [Bool.and_eq_true,leQ_read (signedRat_valid _) (signedRat_valid _),leQ_read (signedRat_valid _) (signedRat_valid _),le_antisymm_iff]
  simp only [signedRat_read,Int.cast_le]

variable {f v j n : ℕ}

def terminalEligible (Q : CutTape v f j) (z : Fin n→Fin f→Fraction×ℕ)
    (shield : Fin n→Bool×ℕ) (x : Fin n) : Bool×ℕ :=
  let a:=shield x
  let b:=Q.owns (z x)
  (a.1&&b.1,a.2+b.2+3)

def terminalSharing (Q : CutTape v f j) (z : Fin n→Fin f→Fraction×ℕ)
    (shield : Fin n→Bool×ℕ) (r : Fraction×ℕ) (x y : Fin n) : Bool×ℕ :=
  let a:=terminalEligible Q z shield x
  let b:=terminalEligible Q z shield y
  let g:=signedEqual (Q.slot (z x) r) (Q.slot (z y) r)
  (a.1&&b.1&&g.1,a.2+b.2+g.2+4)

theorem terminalSharing_read (Q : CutTape v f j) (z : Fin n→Fin f→Fraction×ℕ)
    (shield : Fin n→Bool×ℕ) (r : Fraction×ℕ) (x y : Fin n)
    (hc : ∀e,CertifiedTape (Q.cost e).1) (hz : ∀ x e,CertifiedTape (z x e).1) :
    (terminalSharing Q z shield r x y).1=
      Q.mathCuts.sharing Q.root Q.leaf Q.focus Q.aa Q.bb
        (fun x (_ : Unit→Fin 1) e=>(z x e).1.read) (fun x=>(shield x).1) r.1.read (fun _=>0) x y := by
  apply Bool.eq_iff_iff.mpr
  unfold terminalSharing terminalEligible Cuts.sharing Cuts.eligible Cuts.slot
  simp only [Bool.and_eq_true,beq_iff_eq,signedEqual_read,Q.owns_read hc _ (hz _),Q.slot_read hc _ (hz _)]
  rfl

#print axioms terminalSharing_read
end KiwiLean.R412.BitWork
