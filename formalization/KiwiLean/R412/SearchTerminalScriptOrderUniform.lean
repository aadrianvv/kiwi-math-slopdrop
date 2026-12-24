import KiwiLean.R412.SearchTerminalLaneUniform

/-! Composition of the uniform physical display and actual width-scale
word bounds with the true occupied-key lane length and bill. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork
open Perturbation Perturbation.Exact Bump.Exact Routing.Diagram.Search.StaticMeter
open Adaptive
variable {n e l M k slots v f j cap : ℕ} {B : Type} [DecidableEq B]

theorem scriptOrder_uniform (scr : PanelForms.Script B (Fin e) v f j cap) (w : ℕ) (tag : Fin n→B×ℕ)
    (len : Fin e→Fraction×ℕ) (score : Fin e→Fin n→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (d : Fin n→Fin n→Fraction×ℕ)
    (paint : Fin (l+4)→Fin M→Fin n→Fin n×ℕ) (forbid : Fin e→Fin n→Bool×ℕ)
    (port : Fin e→Fin n→Bool×ℕ) (index : Fin slots≃Slots (Fin n) (Fin e) l M)
    (draw : Fin slots→Word×ℕ) (grid : Word×ℕ)
    (rows : List (Fin n)) (r : List (Fin scr.1.val)) (i : Fin e) (left right : Fin n) (closed : Bool)
    (dist : Fin n→Fin n→ℕ×ℕ) (scale : Fraction×ℕ)
    (P : Paint (Fin n) l M) (Y : Fin e→Finset (Fin n)) (σ : Slots (Fin n) (Fin e) l M→Fin k)
    (W K D : ℕ) (hW : 3≤W)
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
    (hhost : frozenCellBill v f j≤K) (cDist : ∀ x y,(dist x y).2≤D)
    (Wscale Kscale : ℕ) (hscale : PaidBound Wscale Kscale scale) :
    let U:=screenWidth f W l M slots
    let T:=localSignalCost W K+1
    let C:=screenCandidateBill f j e W K n l M slots cap w
    let F:=screenDataBill cap w W K
    let V:=max (stageW U 2) Wscale+6
    let L:=max (displayBill e U T (1+r.length*(C+2))+scr.1.val*(F+2)+5) Kscale
    let out:=scriptOrder rows (panelTable scr) w tag len score amp longer d paint forbid port index draw grid scale
      r i left right closed dist
    out.1.length≤rows.length*rows.length ∧ out.2≤laneBill n rows.length rows.length V L D+L := by
  let U:=screenWidth f W l M slots
  let T:=localSignalCost W K+1
  let C:=screenCandidateBill f j e W K n l M slots cap w
  let F:=screenDataBill cap w W K
  let V:=max (stageW U 2) Wscale+6
  let L:=max (displayBill e U T (1+r.length*(C+2))+scr.1.val*(F+2)+5) Kscale
  have H (x : Fin n):=scriptDisplayRow_uniform scr w tag len score amp longer d paint forbid port index draw grid x i r P Y σ W K hW
    hL hd hP hY hg hdraw wa wl wlen wscore wd wj wg ca cl clen cscore cd cp cf cj cg cport ctag hhost
  have Hwidth (x : Fin n) : (scriptDisplayRow (panelTable scr) w tag len score amp longer d paint forbid port index draw grid r x i).1.2.width≤V:=
    (H x).1.trans ((le_max_left ..).trans (Nat.le_add_right ..))
  have Hcost (x : Fin n) : (scriptDisplayRow (panelTable scr) w tag len score amp longer d paint forbid port index draw grid r x i).2+2≤L:=by
    have H':=(H x).2
    exact (Nat.add_le_add_right H' 2).trans (le_max_left ..)
  have sw : scale.1.width≤V:=hscale.1.trans ((le_max_right ..).trans (Nat.le_add_right ..))
  have sc : scale.2≤L:=hscale.2.trans (le_max_right ..)
  have G:=scriptOrder_work rows (panelTable scr) w tag len score amp longer d paint forbid port index draw grid scale r i
    left right closed dist V L D (by unfold V;omega) sw sc Hwidth Hcost cDist
  exact ⟨G.2.1.trans (Nat.mul_le_mul G.1 G.1),G.2.2.trans (Nat.add_le_add_right (laneBill_mono_rows n rows.length _ _ V L D G.1) L)⟩

#print axioms scriptOrder_uniform
end KiwiLean.R412.BitWork
