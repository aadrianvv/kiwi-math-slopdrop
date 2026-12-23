import KiwiLean.R412.SearchTerminalScriptCandidateUniform
import KiwiLean.R412.SearchTerminalScriptDisplayDataCost
import KiwiLean.R412.SearchTerminalScriptOutputCost

/-! A predetermined full bound for each actual displayed source point,
including frozen name scans and selected-coordinate widths uniformly
over every finite grid word and every rejected or successful guess. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork
open Perturbation Perturbation.Exact Bump.Exact Routing.Diagram.Search.StaticMeter
open Adaptive
variable {n e l M k slots v f j cap : ℕ} {B : Type} [DecidableEq B]

def screenWidth (f W l M slots : ℕ) :=
  max (uniformCandidateWidth f (chartFullWidth W l M slots+1)) (localSignalWidth W)+3

def screenCandidateBill (f j e W K n l M slots cap w : ℕ) :=
  uniformCandidateBill f j e (chartFullWidth W l M slots+1) (chartFullCost K W n e l M slots)
    (localSignalWidth W) (localSignalCost W K)+localSignalCost W K+3+(3*cap+1)*(w+1)+7
def screenDataBill (cap w W K : ℕ) :=
  (3*cap+1)*(w+1)+4+2*K+stageK W (2*K+2) 4+6

theorem scriptDisplayRow_uniform (scr : PanelForms.Script B (Fin e) v f j cap) (w : ℕ) (tag : Fin n→B×ℕ)
    (len : Fin e→Fraction×ℕ) (score : Fin e→Fin n→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (d : Fin n→Fin n→Fraction×ℕ)
    (paint : Fin (l+4)→Fin M→Fin n→Fin n×ℕ) (forbid : Fin e→Fin n→Bool×ℕ)
    (port : Fin e→Fin n→Bool×ℕ) (index : Fin slots≃Slots (Fin n) (Fin e) l M)
    (draw : Fin slots→Word×ℕ) (grid : Word×ℕ) (x : Fin n) (i : Fin e)
    (r : List (Fin scr.1.val))
    (P : Paint (Fin n) l M) (Y : Fin e→Finset (Fin n)) (σ : Slots (Fin n) (Fin e) l M→Fin k)
    (W K : ℕ) (hW : 3≤W)
    (hL : CertifiedTape longer.1) (hd : ∀ x y,CertifiedTape (d x y).1)
    (hP : ∀ j i x,(paint j i x).1=P j i x)
    (hY : ∀ e x,(forbid e x).1=true↔x∈Y e)
    (hg : value grid.1=k) (hdraw : ∀ j,value (draw j).1=(σ (index j)).val)
    (wa : amp.1.width≤W) (wl : longer.1.width≤W)
    (wlen : ∀ e,(len e).1.width≤W) (wscore : ∀ e x,(score e x).1.width≤W)
    (wd : ∀ x y,(d x y).1.width≤W) (wj : ∀ j,(draw j).1.length≤W) (wg : grid.1.length≤W)
    (ca : amp.2≤K) (cl : longer.2≤K) (clen : ∀ e,(len e).2≤K) (cscore : ∀ e x,(score e x).2≤K)
    (cd : ∀ x y,(d x y).2≤K) (cp : ∀ j i x,(paint j i x).2≤K)
    (cf : ∀ e x,(forbid e x).2≤K) (cj : ∀ j,(draw j).2≤K) (cg : grid.2≤K)
    (cport : ∀ e x,(port e x).2≤K) (ctag : ∀ x,(tag x).2+w+4≤K)
    (hhost : frozenCellBill v f j≤K) :
    let U:=screenWidth f W l M slots
    let T:=localSignalCost W K+1
    let C:=screenCandidateBill f j e W K n l M slots cap w
    let F:=screenDataBill cap w W K
    let out:=scriptDisplayRow (panelTable scr) w tag len score amp longer d paint forbid port index draw grid r x i
    out.1.2.width≤stageW U 2 ∧ out.2≤displayBill e U T (1+r.length*(C+2))+scr.1.val*(F+2)+3 := by
  let U:=screenWidth f W l M slots
  let T:=localSignalCost W K+1
  let C:=screenCandidateBill f j e W K n l M slots cap w
  let F:=screenDataBill cap w W K
  have U1 : uniformCandidateWidth f (chartFullWidth W l M slots+1)≤U:=(le_max_left ..).trans (Nat.le_add_right ..)
  have U2 : localSignalWidth W≤U:=(le_max_right ..).trans (Nat.le_add_right ..)
  have U3 : stageW W 4≤U:=(show stageW W 4≤localSignalWidth W from (le_max_left ..).trans (Nat.le_add_right ..)).trans U2
  have U4 : growW W≤U:=(show growW W≤localSignalWidth W from (le_max_right ..).trans (Nat.le_add_right ..)).trans U2
  have T1 : stageK W (2*K+2) 4≤T:=(show stageK W (2*K+2) 4≤localSignalCost W K from (le_max_left ..).trans (Nat.le_add_right ..)).trans (Nat.le_add_right ..)
  have T2 : growK W K≤T:=(show growK W K≤localSignalCost W K from (le_max_right ..).trans (Nat.le_add_right ..)).trans (Nat.le_add_right ..)
  have T3 : K≤T:=(show K≤localSignalCost W K from Nat.le_add_left ..).trans (Nat.le_add_right ..)
  have HC (j : Fin scr.1.val):=scriptCandidate_uniform scr w tag j len score amp longer d paint forbid port index draw grid x
    P Y σ W K hW hL hd hP hY hg hdraw wa wl wlen wscore wd wj wg ca cl clen cscore cd cp cf cj cg cport ctag hhost
  have HD (j : Fin scr.1.val):=scriptDisplayData_work scr w j len amp longer W K hW wa wl wlen ca cl clen hhost i
  exact scriptDisplayRow_work (panelTable scr) w tag len score amp longer d paint forbid port index draw grid r x i U T C F
    (by unfold U screenWidth;omega) (by unfold T;omega)
    (fun j=>(cport j x).trans T3) (fun j=>(HC j).1)
    (fun j q h=>((HC j).2 q h).trans U1) (fun j=>(HD j).1)
    (fun j=>(HD j).2.1.trans T3)
    (fun j=>bound_weaken (HD j).2.2 U3 T1)
    (fun j=>bound_weaken (bound_times ⟨wa,ca⟩ ⟨wscore j x,cscore j x⟩) U4 T2)

#print axioms scriptDisplayRow_uniform
end KiwiLean.R412.BitWork
