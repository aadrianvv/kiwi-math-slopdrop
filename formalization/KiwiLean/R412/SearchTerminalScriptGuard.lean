import KiwiLean.R412.SearchTerminalScriptPermit
import KiwiLean.R412.SearchTerminalScriptShare
import KiwiLean.R412.SearchTerminalWeights
import KiwiLean.R412.SearchTerminalLimits

/-! Exact preflight and crowded checks on the frozen menu, using the
real dynamic metric, active-label mass, actual dyadic widths and
shared-grid signal/paint words. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork
open Perturbation Perturbation.Exact Bump.Exact Routing.Diagram.Search.StaticMeter
open scoped Classical
variable {n e l M N m k slots a h v f j cap : ℕ} {B : Type} [DecidableEq B]

def scriptGuard (desk : List (Fin a×Option (B×FormBox (Fin e)))) (w : ℕ) (tag : Fin n→B×ℕ)
    (len : Fin e→Fraction×ℕ) (score : Fin e→Fin n→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (d : Fin n→Fin n→Fraction×ℕ) (width : Fin a→Fraction×ℕ)
    (point : Fin h→Fin n→Bool×ℕ) (active : Fin h→Bool×ℕ) (label : Fin h→Fin n×ℕ) (mass : Fin h→Fraction×ℕ)
    (b Δ K : Fraction×ℕ) (N extra : ℕ)
    (paint : Fin (l+4)→Fin M→Fin n→Fin n×ℕ) (forbid : Fin e→Fin n→Bool×ℕ)
    (aux : Fin n→Bool×ℕ) (index : Fin slots→Slots (Fin n) (Fin e) l M)
    (draw : Fin slots→Word×ℕ) (grid : Word×ℕ) : (Bool×ℕ)×(Bool×ℕ) :=
  let wt:=fun i=>terminalWeight d point active label (width i) mass
  let edges:=fun i=>storedEdgeCount desk w i len amp longer
  let price:=fun i=>storedEdgePrice desk w i len amp longer
  let C:=terminalSeparation b Δ (qNat M)
  let cap:=qTimes (terminalDensity (qNat M) (qNat N) (qNat e) b Δ) K
  let limit:=terminalLimit M N e l a n extra b Δ K
  let L:=qPow (qConst 2) l
  let permit:=terminalPermit d wt width edges price C.1 cap.1 L.1 (qNat M).1 (pack (natWordQ grid.1)).1
  let share:=fun i=>scriptShare desk w tag i len score amp longer d C.1 (width i) paint forbid aux index draw grid
  let crowd:=terminalCrowded wt share limit.1
  let countBill:=((List.finRange a).map (fun i=>(storedPrices desk w i len amp longer).2+2)).sum
  ((permit.1,permit.2+C.2+cap.2+L.2+(qNat M).2+grid.2+(pack (natWordQ grid.1)).2+countBill),
    (crowd.1,crowd.2+limit.2+C.2))

theorem scriptGuard_exact (scr : PanelForms.Script B (Fin e) v f j cap) (w : ℕ) (tag : Fin n→B×ℕ)
    (len : Fin e→Fraction×ℕ) (score : Fin e→Fin n→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (d : Fin n→Fin n→Fraction×ℕ) (width : Fin scr.1.val→Fraction×ℕ)
    (point : Fin h→Fin n→Bool×ℕ) (active : Fin h→Bool×ℕ) (label : Fin h→Fin n×ℕ) (mass : Fin h→Fraction×ℕ)
    (b Δ K : Fraction×ℕ) (extra : ℕ)
    (paint : Fin (l+4)→Fin M→Fin n→Fin n×ℕ) (forbid : Fin e→Fin n→Bool×ℕ)
    (aux : Fin n→Bool×ℕ) (index : Fin slots≃Slots (Fin n) (Fin e) l M)
    (draw : Fin slots→Word×ℕ) (grid : Word×ℕ) (A : Accepted (Fin n) (Fin e) M m l k)
    {L : Type} {q : Fin e→ℕ} (T : Tables (Fin n) (Fin h) L (Fin e) N m q)
    (Z : Menu (Fin n) (Fin h) (Fin e) (Fin scr.1.val)) (U : Finset (Fin n))
    (hL : CertifiedTape longer.1) (hd : ∀ x y,CertifiedTape (d x y).1)
    (hw : ∀ j,CertifiedTape (width j).1) (hm : ∀ i,CertifiedTape (mass i).1)
    (hP : ∀ j i x,(paint j i x).1=A.colors j i x)
    (hY : ∀ e x,(forbid e x).1=true ↔ x∈A.report.S.forbidden e)
    (hT : ∀ x,(aux x).1=true↔x∈U)
    (hg : value grid.1=k) (hdraw : ∀ j,value (draw j).1=(A.grid (index j)).val)
    (hS : A.report.S=⟨fun e x=>(score e x).1.read,fun e=>(len e).1.read,A.report.S.forbidden,amp.1.read,longer.1.read⟩)
    (hD : A.report.d=fun x y=>(d x y).1.read)
    (hn : Z.names=PanelForms.selector scr (fun x=>(tag x).1))
    (hr : ∀ j,(width j).1.read=Z.width j)
    (rMass : ∀ i,(mass i).1.read=T.labels.mass i)
    (ha : ∀ i,(active i).1=true↔i∈T.labels.labels)
    (hp : ∀ i x,(point i x).1=true↔x∈T.labels.points i)
    (hz : ∀ i,(label i).1=Z.label i)
    (hb : b.1.read=T.b) (hΔ : Δ.1.read=Z.Δ) (hK : K.1.read=T.K) (hk : CertifiedTape K.1)
    (he : extra=Z.extras) :
    let out:=scriptGuard (panelTable scr) w tag len score amp longer d width point active label mass
      b Δ K N extra paint forbid aux index draw grid
    out.1.1=(Z.bins T U A.report l).permit l M k ∧ out.2.1=(Z.bins T U A.report l).crowded A.colors A.grid := by
  dsimp only
  let Q : Bins (Fin n) (Fin e) (Fin scr.1.val) :=
    { (Z.bins T U A.report l) with names:=PanelForms.selector scr (fun x=>(tag x).1) }
  have QQ : Q=Z.bins T U A.report l:=by unfold Q Menu.bins;rw [hn]
  let wt:=fun i=>terminalWeight d point active label (width i) mass
  let edges:=fun i=>storedEdgeCount (panelTable scr) w i len amp longer
  let price:=fun i=>storedEdgePrice (panelTable scr) w i len amp longer
  let C:=terminalSeparation b Δ (qNat M)
  let bound:=qTimes (terminalDensity (qNat M) (qNat N) (qNat e) b Δ) K
  let lim:=terminalLimit M N e l scr.1.val n extra b Δ K
  let power:=qPow (qConst 2) l
  have HC : C.1.read=Q.C:=by rw [show C.1.read=_ from terminalSeparation_read b Δ M,hb,hΔ];rfl
  have HB : bound.1.read=Q.B:=by simp [bound,qTimes_read,terminalDensity_read,hb,hΔ,hK,Q,Menu.bins]
  have HL : lim.1.read=Q.limit:=by rw [show lim.1.read=_ from terminalLimit_read M N e l scr.1.val n extra b Δ K hk,hb,hΔ,hK,he];simp [Q,Menu.bins,Menu.ceilingQ]
  have WC (i : Fin scr.1.val) (x : Fin n):=terminalWeight_read T.labels Z.label d point active label (width i) mass x hd (hw i) hm rMass ha hp hz
  have WR (i : Fin scr.1.val) (x : Fin n) : (wt i x).1.read=Q.w i x:=by
    rw [(WC i x).2,hr,←hD];rfl
  let idx (i : Fin scr.1.val) : Fin (edges i)≃(Q.names i).F :=
    finCongr (storedEdgeCount_read scr w i len amp longer)
  have PP (i : Fin scr.1.val) (p : Fin (edges i)) : CertifiedTape (price i p).1 :=
    (scriptEdgePrice_spec scr w tag i len score A.report.S.forbidden amp longer hL p).1
  have PR (i : Fin scr.1.val) (p : Fin (edges i)) : (price i p).1.read=((Q.names i).cuts Q.S).cost (idx i p) := by
    have H:= (scriptEdgePrice_spec scr w tag i len score A.report.S.forbidden amp longer hL p).2
    change (price i p).1.read=((PanelForms.selector scr (fun x=>(tag x).1) i).cuts A.report.S).cost _
    rw [hS]
    exact H
  have SP (i : Fin scr.1.val) (x y : Fin n) :
      (scriptShare (panelTable scr) w tag i len score amp longer d C.1 (width i) paint forbid aux index draw grid x y).1=
      Q.share A.colors i A.grid x y := by
    rw [scriptShare_read scr w tag i len score amp longer d C.1 (width i) paint forbid aux index draw grid A.colors
      A.report.S.forbidden U A.grid x y hL hd hP hY hT hg hdraw, HC,hr,←hD,←hS]
    rfl
  rw [←QQ]
  refine ⟨?_,?_⟩
  · exact terminalPermit_bins Q d wt width edges price C.1 bound.1 power.1 (qNat M).1 (pack (natWordQ grid.1)).1 idx
      hd (fun i x=>(WC i x).1) hw PP (terminalSeparation_cert ..) (qTimes_cert ..) (qPow_cert ..)
      (qNat_cert _) (certified_pack _) (fun x y=>congrFun (congrFun hD.symm x) y) WR hr PR HC HB
      (by simp [power]) (qNat_read _) (by rw [pack_read,natWordQ_read,hg])
  · exact terminalCrowding_bins Q wt _ lim.1 A.colors A.grid (fun i x=>(WC i x).1) (by unfold lim terminalLimit;exact qTimes_cert ..) WR HL SP

#print axioms scriptGuard_exact
end KiwiLean.R412.BitWork
