import KiwiLean.R412.SearchTerminalScriptDisplay
import KiwiLean.R412.SearchTerminalFrozenChartCharges

/-! Exact paid frozen chart field lookup, including base, direction and
shift's binary width and actual arithmetic charge. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork
open Perturbation.Exact Routing.Diagram.Search.StaticMeter
open Adaptive
variable {e v f j cap : ℕ} {B : Type}

theorem scriptDisplayData_work (scr : PanelForms.Script B (Fin e) v f j cap) (w : ℕ)
    (i : Fin scr.1.val) (len : Fin e→Fraction×ℕ) (amp longer : Fraction×ℕ) (W K : ℕ) (hW : 3≤W)
    (wa : amp.1.width≤W) (wl : longer.1.width≤W) (wlen : ∀ i,(len i).1.width≤W)
    (ca : amp.2≤K) (cl : longer.2≤K) (clen : ∀ i,(len i).2≤K)
    (hhost : frozenCellBill v f j≤K) (fallback : Fin e) :
    let data:=scriptDisplayData (panelTable scr) w i len amp longer
    let field:=data.1.getD (fallback,(false,1),(zeroTape,1))
    data.2≤(3*cap+1)*(w+1)+4+2*K+stageK W (2*K+2) 4+6 ∧
    field.2.1.2≤K ∧ PaidBound (stageW W 4) (stageK W (2*K+2) 4) field.2.2 := by
  let box:=sealForm (scr.2 i).2
  let s:=box.2.2.2
  have B:=frozenCellCharges (scr.2 i).2
  have base (i : Fin box.2.1): (cellBase s i).2≤K:=(B.2.2.2.1 i).trans hhost
  have back (i : Fin box.2.1): (cellBack s i).2≤K:=(B.2.2.2.2.1 i).trans hhost
  have rev (i : Fin box.2.1): (cellReverse s i).2≤K:=(B.2.2.2.2.2.2.1 i).trans hhost
  have H:=cellShift_work s len amp longer s.g W K hW wa wl wlen ca cl base back rev clen
  dsimp only
  unfold scriptDisplayData
  dsimp only
  rw [(storedForm_spec scr w i).1]
  dsimp only
  refine ⟨?_,rev s.g,H⟩
  have b:=base s.g
  have r:=rev s.g
  have E:=(storedForm_spec scr w i).2
  have H' : (terminalShift (cellBack s s.g) (cellReverse s s.g) amp (cellLength s len s.g) longer).2≤stageK W (2*K+2) 4:=H.2
  change (storedForm (panelTable scr) w i).2+
    ((cellBase s s.g).2+(cellReverse s s.g).2+(terminalShift (cellBack s s.g) (cellReverse s s.g) amp (cellLength s len s.g) longer).2+3)+3≤_
  omega

#print axioms scriptDisplayData_work
end KiwiLean.R412.BitWork
