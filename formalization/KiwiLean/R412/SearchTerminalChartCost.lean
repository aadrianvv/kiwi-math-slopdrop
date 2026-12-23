import KiwiLean.R412.SearchTerminalChartScores
import KiwiLean.R412.SearchTerminalBumpCosts
import KiwiLean.R412.SearchTerminalSignalCost

/-! Exact fixed-depth chart arithmetic and the finite shared-slot sum.
All lookup charges are included, even on a false guess. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Perturbation Perturbation.Exact Bump.Exact Routing.Diagram.Search.StaticMeter
open Adaptive
variable {n e l M slots v f j : ℕ}

def chartNoiseW (W l M : ℕ) := max W (capOutputW l M)
def chartNoiseK (K n e l M : ℕ) := max (capOutputK l M) (2*K+n+e+5)
def chartMixedWidth (W l M slots : ℕ) :=
  max (stageW W 5) (pathWidth (3*(chartNoiseW W l M+1)+2) slots)
def chartMixedCost (K W n e l M slots : ℕ) :=
  max (stageK W (2*K+2) 5)
    (crowdedSumBill slots (3*(chartNoiseW W l M+1)+2)
       (terminalNoiseTermBill n (chartNoiseW W l M) (chartNoiseK K n e l M)) 1)

theorem chartScore_work (s : FormCells (Fin e) v f j)
    (len : Fin e→Fraction×ℕ) (score : Fin e→Fin n→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (d : Fin n→Fin n→Fraction×ℕ)
    (paint : Fin (l+4)→Fin M→Fin n→Fin n×ℕ) (forbid : Fin e→Fin n→Bool×ℕ)
    (index : Fin slots→Slots (Fin n) (Fin e) l M) (draw : Fin slots→Word×ℕ) (grid : Word×ℕ)
    (x : Fin n) (i : Fin f) (W K : ℕ) (hW : 3≤W)
    (hd : ∀ x y,CertifiedTape (d x y).1)
    (wa : amp.1.width≤W) (wl : longer.1.width≤W)
    (wlen : ∀ e,(len e).1.width≤W) (wscore : ∀ e x,(score e x).1.width≤W)
    (wd : ∀ x y,(d x y).1.width≤W) (wj : ∀ j,(draw j).1.length≤W) (wg : grid.1.length≤W)
    (ca : amp.2≤K) (cl : longer.2≤K) (cb : ∀ i,(cellBase s i).2≤K)
    (cr : ∀ i,(cellReverse s i).2≤K) (ck : ∀ i,(cellBack s i).2≤K)
    (clen : ∀ e,(len e).2≤K) (cscore : ∀ e x,(score e x).2≤K)
    (cd : ∀ x y,(d x y).2≤K) (cp : ∀ j i x,(paint j i x).2≤K)
    (cf : ∀ e x,(forbid e x).2≤K) (cj : ∀ j,(draw j).2≤K) (cg : grid.2≤K) :
    let U:=chartMixedWidth W l M slots+3
    let B:=chartMixedCost K W n e l M slots+K
    (chartScore s len score amp longer d paint forbid index draw grid x i).1.width≤stageW U 3 ∧
    (chartScore s len score amp longer d paint forbid index draw grid x i).2≤stageK U B 3+K+3 := by
  let base:=cellBase s i
  let L:=cellLength s len i
  let S:=cellScore s score x i
  let U₀:=chartNoiseW W l M
  let B₀:=chartNoiseK K n e l M
  let fenc:=fun j y=>fenceWire paint forbid base.1 (index j) y
  let b:=fun j=>baseWire base.1 (index j)
  let cap:=fun j=>capWire (index j).2.1 M
  let noise:=terminalNoise (d x) fenc b cap draw grid
  let init:=cellInitial s len score amp longer x i
  have Cb : base.2≤K:=cb i
  have Lcost : L.2≤2*K+2:=by
    change base.2+(len base.1).2+2≤_
    have :=clen base.1;omega
  have Scost : S.2≤2*K+2:=by
    change base.2+(score base.1 x).2+2≤_
    have :=cscore base.1 x;omega
  have H := terminalInitial_bound (cellBack s i) (cellReverse s i) amp L longer S W (2*K+2) hW
    ((ck i).trans (by omega)) ((cr i).trans (by omega))
    (by exact ⟨wa,ca.trans (by change K≤2*K+2;omega)⟩) (by exact ⟨wlen base.1,Lcost⟩) (by exact ⟨wl,cl.trans (by change K≤2*K+2;omega)⟩) (by exact ⟨wscore base.1 x,Scost⟩)
  have Wle : W≤U₀:=le_max_left ..
  have Kle : K≤B₀:=le_max_of_le_right (by omega)
  have hc : ∀ j,CertifiedTape (cap j).1:=fun j=>(capWire_read (index j).2.1 M).1
  have Wcap (j : Fin slots) : (cap j).1.width≤U₀:= (capWire_work (index j).2.1 M).1.trans (le_max_right ..)
  have Ccap (j : Fin slots) : (cap j).2≤B₀:= (capWire_work (index j).2.1 M).2.trans (le_max_left ..)
  have CF (j : Fin slots) (y : Fin n) : (fenc j y).2≤B₀:=
    (fenceWire_work paint forbid base.1 (index j) y K K cp cf).trans (le_max_of_le_right (by omega))
  have Cb' (j : Fin slots) : (b j).2≤B₀:=le_max_of_le_right (by change e+2≤2*K+n+e+5;omega)
  have T:=terminalNoise_work (d x) fenc b cap draw grid U₀ B₀ (hd x) hc
    (fun y=>(wd x y).trans Wle) Wcap (fun j=>(wj j).trans Wle) (wg.trans Wle)
    (fun y=>(cd x y).trans Kle) CF Cb' Ccap (fun j=>(cj j).trans Kle) (cg.trans Kle)
  let U:=chartMixedWidth W l M slots+3
  let B:=chartMixedCost K W n e l M slots+K
  have wi₀ : init.1.width≤chartMixedWidth W l M slots:=H.1.trans (le_max_left ..)
  have ci₀ : init.2≤chartMixedCost K W n e l M slots:=H.2.trans (le_max_left ..)
  have wn₀ : noise.1.width≤chartMixedWidth W l M slots:=T.1.trans (le_max_right ..)
  have cn₀ : noise.2≤chartMixedCost K W n e l M slots:=T.2.trans (le_max_right ..)
  have wi : init.1.width≤U:=wi₀.trans (by unfold U;omega)
  have ci : init.2≤B:=ci₀.trans (by unfold B;omega)
  have wn : noise.1.width≤U:=wn₀.trans (by unfold U;omega)
  have cn : noise.2≤B:=cn₀.trans (by unfold B;omega)
  have G:=terminalScore_bound init noise (cellReverse s i) U B (by unfold U;omega)
    ((cr i).trans (by unfold B;omega)) ⟨wi,ci⟩ ⟨wn,cn⟩
  refine ⟨G.1,?_⟩
  change (terminalScore init noise (cellReverse s i)).2+base.2+3≤_
  have h:=G.2
  change (terminalScore init noise (cellReverse s i)).2≤stageK U B 3 at h
  change (terminalScore init noise (cellReverse s i)).2+base.2+3≤stageK U B 3+K+3
  omega

#print axioms chartScore_work
end KiwiLean.R412.BitWork
