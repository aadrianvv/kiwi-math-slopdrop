import KiwiLean.R412.SearchTerminalChartShareCost
import KiwiLean.R412.SearchTerminalCandidateCost
import KiwiLean.R412.SearchCircuitOps

/-! A common polynomial work budget on the real chart, simultaneously
for all finite edge/side/vertex reads and every shared-grid guess. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork
open Perturbation Perturbation.Exact Bump.Exact Routing.Diagram.Search.StaticMeter
open Adaptive
variable {n e l M slots v f j : ℕ}

def chartFullWidth (W l M slots : ℕ) :=
  max (stageW W 5) (stageW (chartMixedWidth W l M slots+3) 3)+3

def chartFullCost (K W n e l M slots : ℕ) :=
  max (stageK W (2*K+2) 5) (stageK (chartMixedWidth W l M slots+3)
    (chartMixedCost K W n e l M slots+K) 3+K+3)+K+3

theorem chartFull_bounds (s : FormCells (Fin e) v f j)
    (len : Fin e→Fraction×ℕ) (score : Fin e→Fin n→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (d : Fin n→Fin n→Fraction×ℕ)
    (paint : Fin (l+4)→Fin M→Fin n→Fin n×ℕ) (forbid : Fin e→Fin n→Bool×ℕ)
    (index : Fin slots→Slots (Fin n) (Fin e) l M) (draw : Fin slots→Word×ℕ) (grid : Word×ℕ)
    (W K : ℕ) (hW : 3≤W) (hd : ∀ x y,CertifiedTape (d x y).1)
    (wa : amp.1.width≤W) (wl : longer.1.width≤W)
    (wlen : ∀ e,(len e).1.width≤W) (wscore : ∀ e x,(score e x).1.width≤W)
    (wd : ∀ x y,(d x y).1.width≤W) (wj : ∀ j,(draw j).1.length≤W) (wg : grid.1.length≤W)
    (ca : amp.2≤K) (cl : longer.2≤K) (cb : ∀ i,(cellBase s i).2≤K)
    (cr : ∀ i,(cellReverse s i).2≤K) (ck : ∀ i,(cellBack s i).2≤K)
    (cfront : ∀ i,(cellFront s i).2≤K) (cside : 3*s.side.length+1≤K)
    (clen : ∀ e,(len e).2≤K) (cscore : ∀ e x,(score e x).2≤K)
    (cd : ∀ x y,(d x y).2≤K) (cp : ∀ j i x,(paint j i x).2≤K)
    (cf : ∀ e x,(forbid e x).2≤K) (cj : ∀ j,(draw j).2≤K) (cg : grid.2≤K) :
    let S:=chartFullWidth W l M slots+1
    let T:=chartFullCost K W n e l M slots
    (∀ i,Short S ((cellCuts s len amp longer).cost i).1.read ∧ ((cellCuts s len amp longer).cost i).2≤T) ∧
    (∀ i x,((cellCuts s len amp longer).side i x).2≤T) ∧
    (∀ x i,Short S (chartScore s len score amp longer d paint forbid index draw grid x i).1.read ∧
      (chartScore s len score amp longer d paint forbid index draw grid x i).2≤T) := by
  dsimp only
  let U:=chartFullWidth W l M slots
  let T:=chartFullCost K W n e l M slots
  have wu : stageW W 5≤U:=by
    unfold U chartFullWidth
    exact (le_max_left ..).trans (Nat.le_add_right ..)
  have ws : stageW (chartMixedWidth W l M slots+3) 3≤U:=by
    unfold U chartFullWidth
    exact (le_max_right ..).trans (Nat.le_add_right ..)
  have ku : stageK W (2*K+2) 5≤T:=by
    unfold T chartFullCost
    exact (le_max_left ..).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  have ks : stageK (chartMixedWidth W l M slots+3) (chartMixedCost K W n e l M slots+K) 3+K+3≤T:=by
    unfold T chartFullCost
    exact (le_max_right ..).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
  have kk : K≤T:=by
    unfold T chartFullCost
    exact (Nat.le_add_left K _).trans (Nat.le_add_right ..)
  constructor
  · intro i
    have H:=cellCuts_work s len amp longer i W K hW wa wl wlen ca cl cb ck cfront clen
    have H1 : ((cellCuts s len amp longer).cost i).1.width≤stageW W 5:=H.1
    have H2 : ((cellCuts s len amp longer).cost i).2≤stageK W (2*K+2) 5:=H.2
    exact ⟨raw_short _ (H1.trans wu),H2.trans ku⟩
  constructor
  · intro i x
    exact ((cellSide_work s len amp longer i x).trans cside).trans kk
  · intro x i
    have H:=chartScore_work s len score amp longer d paint forbid index draw grid x i W K hW hd wa wl
      wlen wscore wd wj wg ca cl cb cr ck clen cscore cd cp cf cj cg
    exact ⟨raw_short _ (H.1.trans ws),H.2.trans ks⟩

#print axioms chartFull_bounds
end KiwiLean.R412.BitWork
