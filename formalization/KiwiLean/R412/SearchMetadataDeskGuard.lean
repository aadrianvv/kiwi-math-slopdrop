import KiwiLean.R412.SearchMetadataDeskPayload
import KiwiLean.R412.SearchTerminalScriptGuardBins
/-! Joint permit/crowding on the entire actual repeated chart list, using only physical per-row payload truth. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 320000
namespace KiwiLean.R412.BitWork
open Perturbation Perturbation.Exact Bump.Exact Routing.Diagram.Search.StaticMeter
open scoped Classical
variable {n e l M N m k slots h v f j cap : ℕ} {B : Type}
variable [DecidableEq B]
theorem deskGuard_bins_exact (scr : PanelForms.Script B (Fin e) v f j cap) (w : ℕ) (desk:List (Fin scr.1.val×Option (B×FormBox (Fin e)))) (ok:DeskAgrees scr w desk) (tag : Fin n→B×ℕ)
    (len : Fin e→Fraction×ℕ) (score : Fin e→Fin n→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (d : Fin n→Fin n→Fraction×ℕ) (width : Fin scr.1.val→Fraction×ℕ)
    (point : Fin h→Fin n→Bool×ℕ) (active : Fin h→Bool×ℕ) (label : Fin h→Fin n×ℕ) (mass : Fin h→Fraction×ℕ)
    (b Δ K : Fraction×ℕ) (extra : ℕ)
    (paint : Fin (l+4)→Fin M→Fin n→Fin n×ℕ) (forbid : Fin e→Fin n→Bool×ℕ)
    (aux : Fin n→Bool×ℕ) (index : Fin slots≃Slots (Fin n) (Fin e) l M)
    (draw : Fin slots→Word×ℕ) (grid : Word×ℕ) (A : Accepted (Fin n) (Fin e) M m l k)
    (W : Weights (Fin h) (Fin n)) (z : Fin h→Fin n) (Q₀ : Bins (Fin n) (Fin e) (Fin scr.1.val))
    (hQS : Q₀.S=A.report.S) (hQD : Q₀.d=A.report.d)
    (hQW : ∀ i x,Q₀.w i x=weight W z A.report.d (Q₀.width i) x)
    (hL : CertifiedTape longer.1) (hd : ∀ x y,CertifiedTape (d x y).1)
    (hw : ∀ j,CertifiedTape (width j).1) (hm : ∀ i,CertifiedTape (mass i).1)
    (hP : ∀ j i x,(paint j i x).1=A.colors j i x)
    (hY : ∀ e x,(forbid e x).1=true ↔ x∈A.report.S.forbidden e)
    (hT : ∀ x,(aux x).1=true↔x∈Q₀.aux)
    (hg : value grid.1=k) (hdraw : ∀ j,value (draw j).1=(A.grid (index j)).val)
    (hS : A.report.S=⟨fun e x=>(score e x).1.read,fun e=>(len e).1.read,A.report.S.forbidden,amp.1.read,longer.1.read⟩)
    (hD : A.report.d=fun x y=>(d x y).1.read)
    (hn : Q₀.names=PanelForms.selector scr (fun x=>(tag x).1))
    (hr : ∀ j,(width j).1.read=Q₀.width j)
    (rMass : ∀ i,(mass i).1.read=W.mass i)
    (ha : ∀ i,(active i).1=true↔i∈W.labels)
    (hp : ∀ i x,(point i x).1=true↔x∈W.points i)
    (hz : ∀ i,(label i).1=z i)
    (hC : Q₀.C=100*b.1.read^2*(1+ampScale Δ.1.read M))
    (hB : Q₀.B=density M N e b.1.read Δ.1.read*K.1.read)
    (hlim : Q₀.limit=limit M N e l scr.1.val n extra b.1.read Δ.1.read K.1.read)
    (hk : CertifiedTape K.1) :
    let out:=scriptGuard desk w tag len score amp longer d width point active label mass
      b Δ K N extra paint forbid aux index draw grid
    out.1.1=Q₀.permit l M k ∧ out.2.1=Q₀.crowded A.colors A.grid := by
  dsimp only
  let Q : Bins (Fin n) (Fin e) (Fin scr.1.val) :=
    { Q₀ with names:=PanelForms.selector scr (fun x=>(tag x).1) }
  have QQ : Q=Q₀:=by unfold Q;rw [←hn]
  let wt:=fun i=>terminalWeight d point active label (width i) mass
  let edges:=fun i=>storedEdgeCount desk w i len amp longer
  let price:=fun i=>storedEdgePrice desk w i len amp longer
  let C:=terminalSeparation b Δ (qNat M)
  let bound:=qTimes (terminalDensity (qNat M) (qNat N) (qNat e) b Δ) K
  let lim:=terminalLimit M N e l scr.1.val n extra b Δ K
  let power:=qPow (qConst 2) l
  have HC : C.1.read=Q.C:=(terminalSeparation_read b Δ M).trans hC.symm
  have HB : bound.1.read=Q.B:=by rw [show bound.1.read=_ from qTimes_read ..,terminalDensity_read];exact hB.symm
  have HL : lim.1.read=Q.limit:=(terminalLimit_read M N e l scr.1.val n extra b Δ K hk).trans hlim.symm
  have WC (i : Fin scr.1.val) (x : Fin n):=terminalWeight_read W z d point active label (width i) mass x hd (hw i) hm rMass ha hp hz
  have WR (i : Fin scr.1.val) (x : Fin n) : (wt i x).1.read=Q.w i x:=by
    rw [(WC i x).2,hr,←hD];exact (hQW i x).symm
  let idx (i : Fin scr.1.val) : Fin (edges i)≃(Q.names i).F :=
    finCongr (deskEdgeCount_read scr w desk ok i len amp longer)
  have PP (i : Fin scr.1.val) (p : Fin (edges i)) : CertifiedTape (price i p).1 :=
    (deskEdgePrice_spec scr w desk ok tag i len score A.report.S.forbidden amp longer hL p).1
  have PR (i : Fin scr.1.val) (p : Fin (edges i)) : (price i p).1.read=((Q.names i).cuts Q.S).cost (idx i p) := by
    have H:= (deskEdgePrice_spec scr w desk ok tag i len score A.report.S.forbidden amp longer hL p).2
    change (price i p).1.read=((PanelForms.selector scr (fun x=>(tag x).1) i).cuts Q₀.S).cost _
    rw [hQS,hS]
    exact H
  have SP (i : Fin scr.1.val) (x y : Fin n) :
      (scriptShare desk w tag i len score amp longer d C.1 (width i) paint forbid aux index draw grid x y).1=
      Q.share A.colors i A.grid x y := by
    rw [deskShare_read scr w desk ok tag i len score amp longer d C.1 (width i) paint forbid aux index draw grid A.colors
      A.report.S.forbidden Q₀.aux A.grid x y hL hd hP hY hT hg hdraw, HC,hr,←hD,←hS]
    change _ = (PanelForms.selector scr (fun x=>(tag x).1) i).sharingSafe Q₀.S Q₀.aux Q₀.C Q₀.d A.colors (Q₀.width i) A.grid x y
    rw [hQS,hQD]
  rw [←QQ]
  refine ⟨?_,?_⟩
  · exact terminalPermit_bins Q d wt width edges price C.1 bound.1 power.1 (qNat M).1 (pack (natWordQ grid.1)).1 idx
      hd (fun i x=>(WC i x).1) hw PP (terminalSeparation_cert ..) (qTimes_cert ..) (qPow_cert ..)
      (qNat_cert _) (certified_pack _) (fun x y=>by change (d x y).1.read=Q₀.d x y;rw [hQD,hD]) WR hr PR HC HB
      (by simp [power]) (qNat_read _) (by rw [pack_read,natWordQ_read,hg])
  · exact terminalCrowding_bins Q wt _ lim.1 A.colors A.grid (fun i x=>(WC i x).1) (by unfold lim terminalLimit;exact qTimes_cert ..) WR HL SP

#print axioms deskGuard_bins_exact
end KiwiLean.R412.BitWork
