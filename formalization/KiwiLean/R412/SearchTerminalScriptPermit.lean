import KiwiLean.R412.SearchTerminalScriptPrices
import KiwiLean.R412.SearchTerminalPermitBridge

/-! The exact local edge lists recovered from the original frozen menu
are the dependent indices required by the original permit predicate. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork
open Perturbation Perturbation.Exact Routing.Diagram.Search.StaticMeter
open scoped Classical
variable {n e l M k v f j cap : ℕ} {B : Type} [DecidableEq B]

theorem scriptEdgePrice_spec (scr : PanelForms.Script B (Fin e) v f j cap) (w : ℕ) (tag : Fin n→B×ℕ)
    (i : Fin scr.1.val) (len : Fin e→Fraction×ℕ) (score : Fin e→Fin n→Fraction×ℕ)
    (Y : Fin e→Finset (Fin n)) (amp longer : Fraction×ℕ) (hL : CertifiedTape longer.1)
    (t : Fin (storedEdgeCount (panelTable scr) w i len amp longer)) :
    let S : Signals (Fin n) (Fin e):=⟨fun e x=>(score e x).1.read,fun e=>(len e).1.read,Y,amp.1.read,longer.1.read⟩
    let A:=PanelForms.selector scr (fun x=>(tag x).1) i
    CertifiedTape (storedEdgePrice (panelTable scr) w i len amp longer t).1 ∧
      (storedEdgePrice (panelTable scr) w i len amp longer t).1.read=
        (A.cuts S).cost (Fin.cast (storedEdgeCount_read scr w i len amp longer) t) := by
  dsimp only
  rw [storedEdgePrice_read]
  let s:=(sealForm (scr.2 i).2).2.2.2
  let q:=Fin.cast (storedEdgeCount_read scr w i len amp longer) t
  refine ⟨cellCuts_cert s len amp longer hL q,?_⟩
  have H:=cellCuts_read s len score amp longer Y (fun x=>(tagTest tag (scr.2 i).1 x w).1) hL
  have E:=congrArg (fun C : Cuts (Fin (scr.2 i).2.val.1.val) (Fin (scr.2 i).2.val.2.1.val)=>C.cost q) H
  let original:=(scr.2 i).2.val.2.2.2
  let S : Signals (Fin n) (Fin e):=⟨fun e x=>(score e x).1.read,fun e=>(len e).1.read,Y,amp.1.read,longer.1.read⟩
  let F:=fun g : PanelForms.Form (Fin e) (scr.2 i).2.val.1.val (scr.2 i).2.val.2.1.val (scr.2 i).2.val.2.2.1.val=>
    ((PanelForms.interpret g (fun x=>decide ((tag x).1=(scr.2 i).1))).cuts S).cost q
  have E2:=congrArg F (freezeForm_spec original)
  exact E.trans E2

#print axioms scriptEdgePrice_spec
end KiwiLean.R412.BitWork
