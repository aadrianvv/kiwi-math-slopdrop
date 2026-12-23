import KiwiLean.R412.SearchTerminalScriptGuardUniform
import KiwiLean.R412.SearchMetadataDeskCosts
/-! Uniform work of every literal physical association list agreeing
with the fixed-host chart script, with actual scan costs. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option linter.unusedSectionVars false
namespace KiwiLean.R412.BitWork
open Perturbation Perturbation.Exact Bump.Exact Routing.Diagram.Search.StaticMeter
open Adaptive
variable {n e l M k slots h v f j cap : ℕ} {B : Type} [DecidableEq B]
theorem deskPrices_uniform (scr : PanelForms.Script B (Fin e) v f j cap) (w : ℕ) (desk : List (Fin scr.1.val×Option (B×FormBox (Fin e)))) (ok : DeskAgrees scr w desk) (i : Fin scr.1.val)
    (len : Fin e→Fraction×ℕ) (amp longer : Fraction×ℕ) (W K : ℕ) (hW : 3≤W)
    (wa : amp.1.width≤W) (wl : longer.1.width≤W) (wlen : ∀ i,(len i).1.width≤W)
    (ca : amp.2≤K) (cl : longer.2≤K) (clen : ∀ i,(len i).2≤K)
    (hhost : frozenCellBill v f j≤K) :
    (storedPrices desk w i len amp longer).2≤uniformPricesCost f cap w W K ∧
    storedEdgeCount desk w i len amp longer≤f ∧
    ∀ q,(storedEdgePrice desk w i len amp longer q).1.width≤uniformPriceW W ∧
      (storedEdgePrice desk w i len amp longer q).2≤uniformPriceCost f cap w W K := by
  let s:=(sealForm (scr.2 i).2).2.2.2
  have B:=frozenCellCharges (scr.2 i).2
  have H (i' : Fin (sealForm (scr.2 i).2).2.1):=
    cellCuts_work s len amp longer i' W K hW wa wl wlen ca cl (fun i=>(B.2.2.2.1 i).trans hhost)
      (fun i=>(B.2.2.2.2.1 i).trans hhost) (fun i=>(B.2.2.2.2.2.1 i).trans hhost) clen
  refine ⟨(deskPrices_work scr w desk ok i len amp longer (uniformPriceW W) (uniformPriceK W K)
    (fun i=>(H i).2) (fun i=>(H i).1)).1,?_,?_⟩
  · rw [deskEdgeCount_read scr w desk ok];exact B.2.1
  · intro q
    exact deskEdgePrice_work scr w desk ok i len amp longer (uniformPriceW W) (uniformPriceK W K) q
      (fun i=>(H i).2) (fun i=>(H i).1)


#print axioms deskPrices_uniform
end KiwiLean.R412.BitWork
