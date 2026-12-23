import KiwiLean.R412.SearchTerminalChannel
import KiwiLean.R412.SearchTerminalRate
import KiwiLean.R412.SearchTerminalCertifiedRead

/-! The shared-grid slot wires are real reads of the stored paint and
forbidden table. No local rerandomization or favorable-guess assumption.
The physical dyadic cap is generated as an actual binary power, divided
by the encoded integer 8M. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace KiwiLean.R412.BitWork
open Perturbation Perturbation.Exact Bump.Exact
open scoped Classical
variable {n e l M : ℕ}

def fenceWire (paint : Fin (l+4)→Fin M→Fin n→Fin n×ℕ)
    (forbid : Fin e→Fin n→Bool×ℕ) (base : Fin e)
    (s : Slots (Fin n) (Fin e) l M) (x : Fin n) : Bool×ℕ :=
  let c:=paint s.2.1 s.2.2.1 x
  let f:=forbid base x
  (decide (c.1≠s.2.2.2)||f.1,c.2+f.2+n+3)

theorem fenceWire_read (paint : Fin (l+4)→Fin M→Fin n→Fin n×ℕ)
    (forbid : Fin e→Fin n→Bool×ℕ) (base : Fin e)
    (s : Slots (Fin n) (Fin e) l M) (x : Fin n)
    (P : Paint (Fin n) l M) (Y : Fin e→Finset (Fin n))
    (hP : ∀ j i x,(paint j i x).1=P j i x) (hY : ∀ e x,(forbid e x).1=true ↔ x∈Y e) :
    (fenceWire paint forbid base s x).1=true ↔ P s.2.1 s.2.2.1 x≠s.2.2.2 ∨ x∈Y base := by
  simp [fenceWire,hP,hY]

def baseWire (base : Fin e) (s : Slots (Fin n) (Fin e) l M) : Bool×ℕ :=
  (decide (s.1=base),e+2)

def terminalHighBit : ℕ→Word
  | 0=>[true]
  | j+1=>false::terminalHighBit j

theorem terminalHighBit_num (j : ℕ) : value (terminalHighBit j)=2^j := by
  induction j with
  | zero=>rfl
  | succ j ih=>simp [terminalHighBit,value,ih,pow_succ];omega

theorem terminalHighBit_width (j : ℕ) : (terminalHighBit j).length=j+1 := by
  induction j with
  | zero=>rfl
  | succ j ih=>simp [terminalHighBit,ih]

def capScale (j : Fin (l+4)) : Fraction×ℕ := certifyRead (⟨⟨false,terminalHighBit j.val⟩,terminalHighBit 3⟩,j.val+5)
def capDen (M : ℕ) : Fraction×ℕ := timesPaid (bitsOf 8,1) (intTape (M,1))
def quotientPaid (scale den : Fraction×ℕ) : Fraction×ℕ :=
  let p:=quotQ scale.1 den.1
  (p.1,scale.2+den.2+p.2+3)
theorem quotientPaid_spec (scale den : Fraction×ℕ) :
    CertifiedTape (quotientPaid scale den).1 ∧
    (quotientPaid scale den).1.read=scale.1.read/den.1.read :=
  ⟨(quotQ_read _ _).2,(quotQ_read _ _).1⟩

def capWire (j : Fin (l+4)) (M : ℕ) : Fraction×ℕ := quotientPaid (capScale j) (capDen M)

theorem capDen_read (M : ℕ) : (capDen M).1.read=8*M := by
  rw [capDen,timesPaid_read,bitsOf_read,(intTape_spec (M,1)).2]

theorem capScale_read (j : Fin (l+4)) : (capScale j).1.read=resolution j := by
  rw [capScale,(certifyRead_spec _).2]
  simp [Fraction.read,Signed.read,terminalHighBit_num,Rat.mkRat_eq_div,resolution]

theorem capWire_read (j : Fin (l+4)) (M : ℕ) :
    CertifiedTape (capWire j M).1 ∧ (capWire j M).1.read=resolution j/(8*M) := by
  unfold capWire
  rw [←capDen_read M,←capScale_read j]
  exact quotientPaid_spec _ _

#print axioms fenceWire_read
#print axioms capWire_read
end KiwiLean.R412.BitWork
