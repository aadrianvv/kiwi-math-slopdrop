import KiwiLean.R412.SearchTerminalScriptCandidate
import KiwiLean.R412.SearchTerminalDisplayBridge

/-! Stored-script display readout: retrieve the exact selected name's
base, orientation, and shift from the same frozen ordinal table. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork
open Perturbation Perturbation.Exact Bump.Exact Routing.Diagram.Search.StaticMeter
open scoped Classical
variable {n e l M m k slots a v f j cap : ℕ} {B : Type} [DecidableEq B]

def chartDisplayData (s : FormCells (Fin e) v f j) (len : Fin e→Fraction×ℕ)
    (amp longer : Fraction×ℕ) : (Fin e×(Bool×ℕ)×(Fraction×ℕ))×ℕ :=
  let b:=cellBase s s.g
  let rev:=cellReverse s s.g
  let sh:=terminalShift (cellBack s s.g) rev amp (cellLength s len s.g) longer
  ((b.1,rev,sh),b.2+rev.2+sh.2+3)

def scriptDisplayData (desk : List (Fin a×Option (B×FormBox (Fin e)))) (w : ℕ) (i : Fin a)
    (len : Fin e→Fraction×ℕ) (amp longer : Fraction×ℕ) : Option (Fin e×(Bool×ℕ)×(Fraction×ℕ))×ℕ :=
  let p:=storedForm desk w i
  match p.1 with
  | none=>(none,p.2+2)
  | some (_,box)=>
    let q:=chartDisplayData box.2.2.2 len amp longer
    (some q.1,p.2+q.2+3)

theorem scriptDisplayData_read (scr : PanelForms.Script B (Fin e) v f j cap) (w : ℕ) (tag : Fin n→B×ℕ)
    (i : Fin scr.1.val) (len : Fin e→Fraction×ℕ) (score : Fin e→Fin n→Fraction×ℕ)
    (Y : Fin e→Finset (Fin n)) (amp longer : Fraction×ℕ) (hL : CertifiedTape longer.1) :
    let S : Signals (Fin n) (Fin e):=⟨fun e x=>(score e x).1.read,fun e=>(len e).1.read,Y,amp.1.read,longer.1.read⟩
    let A:=PanelForms.selector scr (fun x=>(tag x).1) i
    ∃ b rev sh,(scriptDisplayData (panelTable scr) w i len amp longer).1=some (b,rev,sh) ∧
      b=A.base A.g ∧ rev.1=A.reverse A.g ∧ CertifiedTape sh.1 ∧ sh.1.read=A.shift S A.g := by
  dsimp only
  unfold scriptDisplayData
  dsimp only
  rw [(storedForm_spec scr w i).1]
  dsimp only
  let s:=(sealForm (scr.2 i).2).2.2.2
  have H:=terminalShift_spec (cellBack s s.g) (cellReverse s s.g) amp (cellLength s len s.g) longer hL
  refine ⟨(cellBase s s.g).1,cellReverse s s.g,
    terminalShift (cellBack s s.g) (cellReverse s s.g) amp (cellLength s len s.g) longer, rfl,?_,?_,H.1,?_⟩
  all_goals rw [←physicalName_spec scr tag w i]
  · rfl
  · rfl
  · exact H.2

#print axioms scriptDisplayData_read
end KiwiLean.R412.BitWork
