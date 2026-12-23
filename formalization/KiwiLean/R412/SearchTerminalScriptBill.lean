import KiwiLean.R412.SearchTerminalScriptShare
import KiwiLean.R412.SearchTerminalScriptCandidate
import KiwiLean.R412.SearchTerminalChartUniformCost
import KiwiLean.R412.SearchTerminalDisplayCost

/-! The maximum uniform chart budget ranges over a bounded fixed-host
table, not over runtime rationals or candidate outputs. Each real row
charges its actual stored lookup and its exact local chart work. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork
open Perturbation Perturbation.Exact Routing.Diagram.Search.StaticMeter
open Adaptive
variable {n e l M slots v f j cap : ℕ} {B : Type} [DecidableEq B]

theorem scriptShare_work (scr : PanelForms.Script B (Fin e) v f j cap) (w : ℕ) (tag : Fin n→B×ℕ) (i : Fin scr.1.val)
    (len : Fin e→Fraction×ℕ) (score : Fin e→Fin n→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (d : Fin n→Fin n→Fraction×ℕ) (C : Fraction) (width : Fraction×ℕ)
    (paint : Fin (l+4)→Fin M→Fin n→Fin n×ℕ) (forbid : Fin e→Fin n→Bool×ℕ)
    (aux : Fin n→Bool×ℕ) (index : Fin slots→Slots (Fin n) (Fin e) l M)
    (draw : Fin slots→Word×ℕ) (grid : Word×ℕ) (x y : Fin n) (T : ℕ)
    (H : (chartShare (sealForm (scr.2 i).2).2.2.2 len score amp longer d C width paint forbid
      (fun x=>tagTest tag (scr.2 i).1 x w) aux index draw grid x y).2≤T) :
    (scriptShare (panelTable scr) w tag i len score amp longer d C width paint forbid aux index draw grid x y).2≤
      T+(3*cap+1)*(w+1)+7 := by
  unfold scriptShare
  dsimp only
  rw [(storedForm_spec scr w i).1]
  dsimp only
  have B:=(storedForm_spec scr w i).2
  omega

theorem scriptCandidate_work (scr : PanelForms.Script B (Fin e) v f j cap) (w : ℕ) (tag : Fin n→B×ℕ) (i : Fin scr.1.val)
    (len : Fin e→Fraction×ℕ) (score : Fin e→Fin n→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (d : Fin n→Fin n→Fraction×ℕ)
    (paint : Fin (l+4)→Fin M→Fin n→Fin n×ℕ) (forbid : Fin e→Fin n→Bool×ℕ)
    (port : Fin e→Fin n→Bool×ℕ) (index : Fin slots→Slots (Fin n) (Fin e) l M)
    (draw : Fin slots→Word×ℕ) (grid : Word×ℕ) (x : Fin n) (T : ℕ)
    (H : (chartCandidate (sealForm (scr.2 i).2).2.2.2 len score amp longer d paint forbid
      (fun x=>tagTest tag (scr.2 i).1 x w) port index draw grid x).2≤T) :
    (scriptCandidate (panelTable scr) w tag i len score amp longer d paint forbid port index draw grid x).2≤
      T+(3*cap+1)*(w+1)+7 := by
  unfold scriptCandidate
  dsimp only
  rw [(storedForm_spec scr w i).1]
  dsimp only
  have B:=(storedForm_spec scr w i).2
  omega

theorem scriptCandidate_width (scr : PanelForms.Script B (Fin e) v f j cap) (w : ℕ) (tag : Fin n→B×ℕ) (i : Fin scr.1.val)
    (len : Fin e→Fraction×ℕ) (score : Fin e→Fin n→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (d : Fin n→Fin n→Fraction×ℕ)
    (paint : Fin (l+4)→Fin M→Fin n→Fin n×ℕ) (forbid : Fin e→Fin n→Bool×ℕ)
    (port : Fin e→Fin n→Bool×ℕ) (index : Fin slots→Slots (Fin n) (Fin e) l M)
    (draw : Fin slots→Word×ℕ) (grid : Word×ℕ) (x : Fin n) (W : ℕ)
    (H : ∀ q,(chartCandidate (sealForm (scr.2 i).2).2.2.2 len score amp longer d paint forbid
      (fun x=>tagTest tag (scr.2 i).1 x w) port index draw grid x).1=some q→q.width≤W) :
    ∀ q,(scriptCandidate (panelTable scr) w tag i len score amp longer d paint forbid port index draw grid x).1=some q→q.width≤W := by
  intro q hq
  unfold scriptCandidate at hq
  dsimp only at hq
  rw [(storedForm_spec scr w i).1] at hq
  exact H q hq

#print axioms scriptShare_work
#print axioms scriptCandidate_work
end KiwiLean.R412.BitWork
