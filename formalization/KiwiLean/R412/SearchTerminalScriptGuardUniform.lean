import KiwiLean.R412.SearchTerminalScriptShareUniform
import KiwiLean.R412.SearchTerminalScriptGuardCost
import KiwiLean.R412.SearchTerminalConstantBudget
import KiwiLean.R412.SearchTerminalScriptPermit

/-! No fitted guard oracle: the density/permit, prices, all real tested
chart widths, sharing, and all center scans have a common explicit
terminal-stage bound. The fixed-host sum covers chart shapes. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork
open Perturbation Perturbation.Exact Bump.Exact Routing.Diagram.Search.StaticMeter
open Adaptive
variable {n e l M N k slots h v f j cap : ℕ} {B : Type}

def uniformWeightW (h W : ℕ) := pathWidth (W+1) h
def uniformWeightK (n h W K : ℕ) := crowdedSumBill h (W+1) K (labelBandBill n W K)

def uniformPriceW (W : ℕ) := stageW W 5
def uniformPriceK (W K : ℕ) := stageK W (2*K+2) 5
def uniformPricesCost (f cap w W K : ℕ) := (3*cap+1)*(w+1)+4+f*uniformPriceK W K+2*f+3
def uniformPriceCost (f cap w W K : ℕ) := uniformPriceK W K+(3*cap+1)*(w+1)+4+f*uniformPriceK W K+4*f+6

theorem scriptPrices_uniform (scr : PanelForms.Script B (Fin e) v f j cap) (w : ℕ) (i : Fin scr.1.val)
    (len : Fin e→Fraction×ℕ) (amp longer : Fraction×ℕ) (W K : ℕ) (hW : 3≤W)
    (wa : amp.1.width≤W) (wl : longer.1.width≤W) (wlen : ∀ i,(len i).1.width≤W)
    (ca : amp.2≤K) (cl : longer.2≤K) (clen : ∀ i,(len i).2≤K)
    (hhost : frozenCellBill v f j≤K) :
    (storedPrices (panelTable scr) w i len amp longer).2≤uniformPricesCost f cap w W K ∧
    storedEdgeCount (panelTable scr) w i len amp longer≤f ∧
    ∀ q,(storedEdgePrice (panelTable scr) w i len amp longer q).1.width≤uniformPriceW W ∧
      (storedEdgePrice (panelTable scr) w i len amp longer q).2≤uniformPriceCost f cap w W K := by
  let s:=(sealForm (scr.2 i).2).2.2.2
  have B:=frozenCellCharges (scr.2 i).2
  have H (i' : Fin (sealForm (scr.2 i).2).2.1):=
    cellCuts_work s len amp longer i' W K hW wa wl wlen ca cl (fun i=>(B.2.2.2.1 i).trans hhost)
      (fun i=>(B.2.2.2.2.1 i).trans hhost) (fun i=>(B.2.2.2.2.2.1 i).trans hhost) clen
  refine ⟨(storedPrices_work scr w i len amp longer (uniformPriceW W) (uniformPriceK W K)
    (fun i=>(H i).2) (fun i=>(H i).1)).1,?_,?_⟩
  · rw [storedEdgeCount_read];exact B.2.1
  · intro q
    exact storedEdgePrice_work scr w i len amp longer (uniformPriceW W) (uniformPriceK W K) q
      (fun i=>(H i).2) (fun i=>(H i).1)

#print axioms scriptPrices_uniform
end KiwiLean.R412.BitWork
