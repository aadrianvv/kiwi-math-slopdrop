import KiwiLean.R412.SearchTerminalFrozenChartCharges
import KiwiLean.R412.SearchTerminalScriptBill

/-! A genuinely uniform polynomial over all actual fixed-host chart
sizes, not a budget fitted to an accepted trial. A finite host-only
sum of the local explicit polynomial bounds covers every chart. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork
open Perturbation Perturbation.Exact Bump.Exact Routing.Diagram.Search.StaticMeter
open Adaptive
open Finset
variable {n e l M k slots v f j cap : ℕ} {B : Type} [DecidableEq B]

def uniformShareBill (f j S K W L T : ℕ) :=
  ∑ p ∈ Finset.range (f+1) ×ˢ Finset.range (j+1),terminalShareBill p.1 p.2 S K W L T

theorem uniformShareBill_ge (f j S K W L T a b : ℕ) (ha : a≤f) (hb : b≤j) :
    terminalShareBill a b S K W L T≤uniformShareBill f j S K W L T := by
  let G (p : ℕ×ℕ):=terminalShareBill p.1 p.2 S K W L T
  have H : (a,b)∈Finset.range (f+1) ×ˢ Finset.range (j+1):=
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),Finset.mem_range.mpr (by omega)⟩
  change G (a,b)≤∑ p∈Finset.range (f+1) ×ˢ Finset.range (j+1),G p
  exact Finset.single_le_sum (f:=G) (fun p _=>Nat.zero_le (G p)) H

theorem scriptShare_uniform (scr : PanelForms.Script B (Fin e) v f j cap) (w : ℕ) (tag : Fin n→B×ℕ) (i : Fin scr.1.val)
    (len : Fin e→Fraction×ℕ) (score : Fin e→Fin n→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (d : Fin n→Fin n→Fraction×ℕ) (C : Fraction) (width : Fraction×ℕ)
    (paint : Fin (l+4)→Fin M→Fin n→Fin n×ℕ) (forbid : Fin e→Fin n→Bool×ℕ)
    (aux : Fin n→Bool×ℕ) (index : Fin slots≃Slots (Fin n) (Fin e) l M)
    (draw : Fin slots→Word×ℕ) (grid : Word×ℕ) (x y : Fin n)
    (P : Paint (Fin n) l M) (Y : Fin e→Finset (Fin n)) (σ : Slots (Fin n) (Fin e) l M→Fin k)
    (W K : ℕ) (hW : 3≤W)
    (hL : CertifiedTape longer.1) (hd : ∀ x y,CertifiedTape (d x y).1)
    (hP : ∀ j i x,(paint j i x).1=P j i x)
    (hY : ∀ e x,(forbid e x).1=true↔x∈Y e)
    (hg : value grid.1=k) (hdraw : ∀ j,value (draw j).1=(σ (index j)).val)
    (wa : amp.1.width≤W) (wl : longer.1.width≤W)
    (wlen : ∀ e,(len e).1.width≤W) (wscore : ∀ e x,(score e x).1.width≤W)
    (wd : ∀ x y,(d x y).1.width≤W) (wj : ∀ j,(draw j).1.length≤W) (wg : grid.1.length≤W)
    (wC : C.width≤W) (wr : width.1.width≤W)
    (ca : amp.2≤K) (cl : longer.2≤K) (clen : ∀ e,(len e).2≤K) (cscore : ∀ e x,(score e x).2≤K)
    (cd : ∀ x y,(d x y).2≤K) (cp : ∀ j i x,(paint j i x).2≤K)
    (cf : ∀ e x,(forbid e x).2≤K) (cj : ∀ j,(draw j).2≤K) (cg : grid.2≤K)
    (caux : ∀ x,(aux x).2≤K) (ctag : ∀ x,(tag x).2+w+4≤K) (cr : width.2≤K)
    (hhost : frozenCellBill v f j≤K) :
    (scriptShare (panelTable scr) w tag i len score amp longer d C width paint forbid aux index draw grid x y).2≤
      uniformShareBill f j (chartFullWidth W l M slots+1) (chartFullCost K W n e l M slots)
        W K (chartShieldBill n W K)+(3*cap+1)*(w+1)+7 := by
  let box:=sealForm (scr.2 i).2
  let s:=box.2.2.2
  have B:=frozenCellCharges (scr.2 i).2
  have H:=chartFull_bounds s len score amp longer d paint forbid index draw grid W K hW hd wa wl
    wlen wscore wd wj wg ca cl (fun i=>(B.2.2.2.1 i).trans hhost)
    (fun i=>(B.2.2.2.2.2.2.1 i).trans hhost) (fun i=>(B.2.2.2.2.1 i).trans hhost)
    (fun i=>(B.2.2.2.2.2.1 i).trans hhost) (B.2.2.2.2.2.2.2.trans hhost)
    clen cscore cd cp cf cj cg
  have G (x : Fin n) (i' : Fin box.2.1):=
    (chartScore_read s len score amp longer d paint forbid index draw grid P Y
      (fun x=>(tagTest tag (scr.2 i).1 x w).1) σ x i' hL hd hP hY hg hdraw).1
  have sh (x : Fin n) := chartShield_work s d C (fun x=>tagTest tag (scr.2 i).1 x w) forbid aux x W K wd wC cd caux cf ctag
    (fun i=>(B.2.2.2.1 i).trans hhost)
  have L:=chartShare_work s len score amp longer d C width paint forbid (fun x=>tagTest tag (scr.2 i).1 x w) aux
    index draw grid x y (chartFullWidth W l M slots+1) (chartFullCost K W n e l M slots) W K (chartShieldBill n W K)
    hL (fun i=>(H.1 i).1) (fun i=>(H.1 i).2) H.2.1 G (fun x i=>(H.2.2 x i).1) (fun x i=>(H.2.2 x i).2) wr cr sh
  have T:=uniformShareBill_ge f j (chartFullWidth W l M slots+1) (chartFullCost K W n e l M slots) W K
    (chartShieldBill n W K) box.2.1 box.2.2.1 B.2.1 B.2.2.1
  exact scriptShare_work scr w tag i len score amp longer d C width paint forbid aux index draw grid x y _ (L.trans T)

#print axioms scriptShare_uniform
end KiwiLean.R412.BitWork
