import KiwiLean.R412.SearchTerminalFrozenChartCharges
import KiwiLean.R412.SearchTerminalChartCandidateCost
import KiwiLean.R412.SearchTerminalScriptBill

/-! Uniform output width and work for every actual frozen blueprint
candidate. The host-only chart dimension sum is a fixed finite sum
of explicit arithmetic polynomials. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork
open Perturbation Perturbation.Exact Bump.Exact Routing.Diagram.Search.StaticMeter
open Adaptive
open Finset
variable {n e l M k slots v f j cap : ℕ} {B : Type} [DecidableEq B]

def uniformCandidateBill (f j e S K W L : ℕ) :=
  ∑ p ∈ Finset.range (f+1) ×ˢ Finset.range (j+1),candidateBill 0 p.1 p.2 e S K W L

def uniformCandidateWidth (f S : ℕ) := ∑ a∈Finset.range (f+1),stageW (CutTape.baseW a S) 7

theorem uniformCandidateBill_ge (f j e S K W L a b : ℕ) (ha : a≤f) (hb : b≤j) :
    candidateBill 0 a b e S K W L≤uniformCandidateBill f j e S K W L := by
  let G (p : ℕ×ℕ):=candidateBill 0 p.1 p.2 e S K W L
  have H : (a,b)∈Finset.range (f+1) ×ˢ Finset.range (j+1):=
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩
  change G (a,b)≤∑ p∈Finset.range (f+1) ×ˢ Finset.range (j+1),G p
  exact Finset.single_le_sum (f:=G) (fun p _=>Nat.zero_le (G p)) H

theorem uniformCandidateWidth_ge (f S a : ℕ) (ha : a≤f) :
    stageW (CutTape.baseW a S) 7≤uniformCandidateWidth f S := by
  let G (a : ℕ):=stageW (CutTape.baseW a S) 7
  have H : a∈Finset.range (f+1):=Finset.mem_range.mpr (by omega)
  change G a≤∑ p∈Finset.range (f+1),G p
  exact Finset.single_le_sum (f:=G) (fun p _=>Nat.zero_le (G p)) H

def localSignalWidth (W : ℕ) := max (stageW W 4) (growW W)+3
def localSignalCost (W K : ℕ) := max (stageK W (2*K+2) 4) (growK W K)+K

theorem scriptCandidate_uniform (scr : PanelForms.Script B (Fin e) v f j cap) (w : ℕ) (tag : Fin n→B×ℕ) (i : Fin scr.1.val)
    (len : Fin e→Fraction×ℕ) (score : Fin e→Fin n→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (d : Fin n→Fin n→Fraction×ℕ)
    (paint : Fin (l+4)→Fin M→Fin n→Fin n×ℕ) (forbid : Fin e→Fin n→Bool×ℕ)
    (port : Fin e→Fin n→Bool×ℕ) (index : Fin slots≃Slots (Fin n) (Fin e) l M)
    (draw : Fin slots→Word×ℕ) (grid : Word×ℕ) (x : Fin n)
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
    (scriptCandidate (panelTable scr) w tag i len score amp longer d paint forbid port index draw grid x).2≤
      uniformCandidateBill f j e (chartFullWidth W l M slots+1) (chartFullCost K W n e l M slots)
        (localSignalWidth W) (localSignalCost W K)+localSignalCost W K+3+(3*cap+1)*(w+1)+7 ∧
    ∀ q,(scriptCandidate (panelTable scr) w tag i len score amp longer d paint forbid port index draw grid x).1=some q→
        q.width≤uniformCandidateWidth f (chartFullWidth W l M slots+1) := by
  let box:=sealForm (scr.2 i).2
  let s:=box.2.2.2
  have B:=frozenCellCharges (scr.2 i).2
  have base (i : Fin box.2.1): (cellBase s i).2≤K:=(B.2.2.2.1 i).trans hhost
  have back (i : Fin box.2.1): (cellBack s i).2≤K:=(B.2.2.2.2.1 i).trans hhost
  have front (i : Fin box.2.1): (cellFront s i).2≤K:=(B.2.2.2.2.2.1 i).trans hhost
  have rev (i : Fin box.2.1): (cellReverse s i).2≤K:=(B.2.2.2.2.2.2.1 i).trans hhost
  have side : 3*s.side.length+1≤K:=B.2.2.2.2.2.2.2.trans hhost
  have H:=chartFull_bounds s len score amp longer d paint forbid index draw grid W K hW hd wa wl
    wlen wscore wd wj wg ca cl base rev back front side clen cscore cd cp cf cj cg
  have G (i' : Fin box.2.1):=
    (chartScore_read s len score amp longer d paint forbid index draw grid P Y
      (fun x=>(tagTest tag (scr.2 i).1 x w).1) σ x i' hL hd hP hY hg hdraw).1
  let U:=localSignalWidth W
  let T:=localSignalCost W K
  have W1 : stageW W 4≤U:=(le_max_left ..).trans (Nat.le_add_right ..)
  have W2 : growW W≤U:=(le_max_right ..).trans (Nat.le_add_right ..)
  have K1 : stageK W (2*K+2) 4≤T:=(le_max_left ..).trans (Nat.le_add_right ..)
  have K2 : growK W K≤T:=(le_max_right ..).trans (Nat.le_add_right ..)
  have K3 : K≤T:=Nat.le_add_left ..
  have shift : PaidBound U T (terminalShift (cellBack s s.g) (cellReverse s s.g) amp (cellLength s len s.g) longer):=
    bound_weaken (cellShift_work s len amp longer s.g W K hW wa wl wlen ca cl base back rev clen) W1 K1
  have nom : PaidBound U T (timesPaid amp (score (cellBase s s.g).1 x)):=
    bound_weaken (bound_times ⟨wa,ca⟩ ⟨wscore _ _,cscore _ _⟩) W2 K2
  have L:=chartCandidate_work s len score amp longer d paint forbid (fun x=>tagTest tag (scr.2 i).1 x w) port
    index draw grid x (chartFullWidth W l M slots+1) (chartFullCost K W n e l M slots) U T hL
    (fun i=>(H.1 i).1) (fun i=>(H.1 i).2) H.2.1 G (fun i=>(H.2.2 x i).1) (fun i=>(H.2.2 x i).2)
    ((ctag x).trans K3) ((rev s.g).trans K3) (fun i=>(cport i x).trans K3) ((base s.g).trans K3) shift nom
  have F:=uniformCandidateBill_ge f j e (chartFullWidth W l M slots+1) (chartFullCost K W n e l M slots) U T box.2.1 box.2.2.1 B.2.1 B.2.2.1
  refine ⟨scriptCandidate_work scr w tag i len score amp longer d paint forbid port index draw grid x _ (L.1.trans (Nat.add_le_add_right (Nat.add_le_add_right F T) 3)),?_⟩
  exact scriptCandidate_width scr w tag i len score amp longer d paint forbid port index draw grid x _
    (fun q h=>(L.2 q h).trans (uniformCandidateWidth_ge f (chartFullWidth W l M slots+1) box.2.1 B.2.1))

#print axioms scriptCandidate_uniform
end KiwiLean.R412.BitWork
