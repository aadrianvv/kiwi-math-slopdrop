import KiwiLean.R412.SearchTerminalDeskUniform
import KiwiLean.R412.SearchMetadataDeskShareUniform
import KiwiLean.R412.SearchTerminalPowerCost

/-! Composition of the true guard scans with the actual uniform chart
price/share bounds and the finite literal arithmetic tree. -/
set_option autoImplicit false
set_option synthInstance.maxSize 3072
namespace KiwiLean.R412.BitWork
open Perturbation Perturbation.Exact Bump.Exact Routing.Diagram.Search.StaticMeter
open Adaptive
variable {n e l M k slots h v f j cap : ℕ} {B : Type} [DecidableEq B]

theorem deskGuard_budget (scr : PanelForms.Script B (Fin e) v f j cap) (w : ℕ) (desk : List (Fin scr.1.val×Option (B×FormBox (Fin e)))) (ok : DeskAgrees scr w desk) (tag : Fin n→B×ℕ)
    (len : Fin e→Fraction×ℕ) (score : Fin e→Fin n→Fraction×ℕ) (amp longer : Fraction×ℕ)
    (d : Fin n→Fin n→Fraction×ℕ) (width : Fin scr.1.val→Fraction×ℕ)
    (point : Fin h→Fin n→Bool×ℕ) (active : Fin h→Bool×ℕ) (label : Fin h→Fin n×ℕ) (mass : Fin h→Fraction×ℕ)
    (b Δ K : Fraction×ℕ) (N extra : ℕ)
    (paint : Fin (l+4)→Fin M→Fin n→Fin n×ℕ) (forbid : Fin e→Fin n→Bool×ℕ)
    (aux : Fin n→Bool×ℕ) (index : Fin slots≃Slots (Fin n) (Fin e) l M)
    (draw : Fin slots→Word×ℕ) (grid : Word×ℕ)
    (P : Paint (Fin n) l M) (Y : Fin e→Finset (Fin n)) (σ : Slots (Fin n) (Fin e) l M→Fin k)
    (W T : ℕ) (hW : 64≤W) (hT : 1≤T)
    (hL : CertifiedTape longer.1) (hd : ∀ x y,CertifiedTape (d x y).1)
    (hm : ∀ i,CertifiedTape (mass i).1) (hr : ∀ i,CertifiedTape (width i).1)
    (hP : ∀ j i x,(paint j i x).1=P j i x)
    (hY : ∀ e x,(forbid e x).1=true↔x∈Y e)
    (hg : value grid.1=k) (hdraw : ∀ j,value (draw j).1=(σ (index j)).val)
    (wa : amp.1.width≤W) (wl : longer.1.width≤W)
    (wlen : ∀ e,(len e).1.width≤W) (wscore : ∀ e x,(score e x).1.width≤W)
    (wd : ∀ x y,(d x y).1.width≤W) (wj : ∀ j,(draw j).1.length≤W) (wg : grid.1.length≤W)
    (wr : ∀ i,(width i).1.width≤W) (wm : ∀ i,(mass i).1.width≤W)
    (ca : amp.2≤T) (cl : longer.2≤T) (clen : ∀ e,(len e).2≤T) (cscore : ∀ e x,(score e x).2≤T)
    (cd : ∀ x y,(d x y).2≤T) (cp : ∀ j i x,(paint j i x).2≤T)
    (cf : ∀ e x,(forbid e x).2≤T) (cj : ∀ j,(draw j).2≤T) (cg : grid.2≤T)
    (caux : ∀ x,(aux x).2≤T) (ctag : ∀ x,(tag x).2+w+4≤T)
    (cr : ∀ i,(width i).2≤T) (cm : ∀ i,(mass i).2≤T)
    (cpoint : ∀ i x,(point i x).2≤T) (cactive : ∀ i,(active i).2≤T) (clabel : ∀ i,(label i).2≤T)
    (hhost : frozenCellBill v f j≤T)
    (header : ∀ a,PaidBound W T (ConstantCost.inWords M N e l scr.1.val n extra b Δ K a)) :
    let C:=ConstantCost.limits W T ConstantCost.C
    let Bnd:=ConstantCost.limits W T ConstantCost.B
    let Lim:=ConstantCost.limits W T ConstantCost.L
    let V:=W+C.1+Bnd.1+Lim.1+uniformWeightW h W+uniformPriceW W+l+M+6
    let U:=T+uniformWeightK n h W T+uniformPriceCost f cap w W T
    let S:=uniformShareBill f j (chartFullWidth V l M slots+1) (chartFullCost T V n e l M slots)
        V T (chartShieldBill n V T)+(3*cap+1)*(w+1)+7
    let Q:=C.2+Bnd.2+Lim.2+(1+l*(qUnit (l+3)+4))+intTapeBill M 1+T+invBill W
    let out:=scriptGuard desk w tag len score amp longer d width point active label mass
      b Δ K N extra paint forbid aux index draw grid
    out.1.2≤terminalPermitBill n scr.1.val f (V+1) V U+Q+scr.1.val*(uniformPricesCost f cap w W T+2) ∧
    out.2.2≤1+scr.1.val*((1+n*(crowdedOneBill n (V+1) U S V+3))+3)+Q := by
  dsimp only
  let C:=ConstantCost.limits W T ConstantCost.C
  let Bnd:=ConstantCost.limits W T ConstantCost.B
  let Lim:=ConstantCost.limits W T ConstantCost.L
  let V:=W+C.1+Bnd.1+Lim.1+uniformWeightW h W+uniformPriceW W+l+M+6
  let U:=T+uniformWeightK n h W T+uniformPriceCost f cap w W T
  have H:=ConstantCost.constants_work M N e l scr.1.val n extra b Δ K W T hW hT header
  have WV : W≤V:=by unfold V;omega
  have TU : T≤U:=by unfold U;omega
  have WW (i : Fin scr.1.val) (x : Fin n):=
    terminalWeight_work d point active label (width i) mass x W T (W+1) (by omega)
      wd (wr i) cd cpoint cactive clabel (cr i) hm (fun j=>raw_short _ (wm j)) cm
  have PP (i : Fin scr.1.val):=deskPrices_uniform scr w desk ok i len amp longer W T (by omega) wa wl wlen ca cl clen hhost
  have SS (i : Fin scr.1.val) (x y : Fin n):=
    deskShare_uniform scr w desk ok tag i len score amp longer d (terminalSeparation b Δ (qNat M)).1 (width i)
      paint forbid aux index draw grid x y P Y σ V T (by omega) hL hd hP hY hg hdraw
      (wa.trans WV) (wl.trans WV) (fun e=>(wlen e).trans WV) (fun e x=>(wscore e x).trans WV)
      (fun x y=>(wd x y).trans WV) (fun i=>(wj i).trans WV) (wg.trans WV)
      (H.1.1.trans (by change C.1≤V;unfold V;omega)) ((wr i).trans WV)
      ca cl clen cscore cd cp cf cj cg caux ctag (cr i) hhost
  have Mbound:=intTape_work (M,1) M 1 le_rfl le_rfl
  have gb : (natWordQ grid.1).width≤W:=max_le wg (by change 1≤W;omega)
  have gc:=pack_charge (natWordQ grid.1) W gb
  have gw:=(pack_window (natWordQ grid.1)).trans (Nat.add_le_add_right gb 1)
  have Wwidth (i : Fin scr.1.val) (x : Fin n) : (terminalWeight d point active label (width i) mass x).1.width≤V:=
    (WW i x).1.trans (by change uniformWeightW h W≤V;unfold V;omega)
  have Wcost (i : Fin scr.1.val) (x : Fin n) : (terminalWeight d point active label (width i) mass x).2≤U:=
    (WW i x).2.trans (by change uniformWeightK n h W T≤U;unfold U;omega)
  refine scriptGuard_work desk w tag len score amp longer d width point active label mass
    b Δ K N extra paint forbid aux index draw grid f (V+1) V U _ _ _ (by unfold V;omega)
    hd hm hr (fun i j=>(deskEdgePrice_spec scr w desk ok tag i len score Y amp longer hL j).1)
    (fun i x=>raw_short _ (Wwidth i x)) (fun x y=>(wd x y).trans WV) Wwidth (fun i=>(wr i).trans WV)
    (fun i j=>((PP i).2.2 j).1.trans (by unfold V;omega))
    (H.1.1.trans (by change C.1≤V;unfold V;omega)) (H.2.1.1.trans (by change Bnd.1≤V;unfold V;omega))
    ((qPowTwo_width l).trans (by unfold V;omega)) (Mbound.1.trans (by unfold V;omega))
    (gw.trans (by unfold V;omega)) (H.2.2.1.trans (by change Lim.1≤V;unfold V;omega))
    (fun x y=>(cd x y).trans TU) Wcost (fun i=>(cr i).trans TU)
    (fun i j=>((PP i).2.2 j).2.trans (by unfold U;omega))
    (fun i=>(PP i).2.1) SS (fun i=>(PP i).1) ?_ ?_
  · have cC:=H.1.2
    have cB:=H.2.1.2
    have cL:=qPowTwo_work l
    have cM : (qNat M).2 ≤ intTapeBill M 1:=Mbound.2
    omega
  · have cC:=H.1.2
    have cLim:=H.2.2.2
    omega

#print axioms deskGuard_budget
end KiwiLean.R412.BitWork
