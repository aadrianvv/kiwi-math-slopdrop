import KiwiLean.R412.SearchTerminalPageCost
import KiwiLean.R412.SearchTerminalPageGuardCost
import KiwiLean.R412.SearchTerminalPageOrderCost
import KiwiLean.R412.SearchTerminalExtraRead

/-! Composition of the actual setup and the complete metered dense
publisher. The caller supplies raw accessor caps discharged by the
uniform guard/order theorems, not a bound on a winning output. -/
set_option autoImplicit false
set_option synthInstance.maxSize 6144
set_option linter.unusedSectionVars false
namespace KiwiLean.R412.BitWork
open Routing Perturbation Perturbation.Exact Bump.Exact Stretch.Cone.Run PrivateGrid
open Routing.Diagram.Search.StaticMeter
open Adaptive
open Routing.Diagram.Search.ForestMeter
open scoped Classical
noncomputable section
variable {h n : ℕ} {V E : Type} [Fintype V] [Fintype E] {H : Diagram V E}
variable {z : SerialCell h (Fin n)} {scr : z.2.key.Script}

theorem pageTerminal_uniform (page : PageMeta H z scr)
    (d : OrdinalPage (z.2.key.Points (X:=Fin n)) page.I z.2.key.Cells)
    (report : ReportStore (z.2.key.Points (X:=Fin n)) z.2.key.Cells)
    (eq : z.2.key.Points (X:=Fin n)→z.2.key.Points (X:=Fin n)→Bool×ℕ)
    (edge : z.2.key.Cells→z.2.key.Cells→Bool×ℕ)
    {M f y t : ℕ} (a : FinishArrays d.xs.data.length d.es.data.length f y t n)
    (rows : List (Fin (page.head.l+4)×SplitRows (z.2.key.Points (X:=Fin n)) M))
    (root : z.2.key.Points (X:=Fin n))
    (cmp : Fin (page.head.l+4)→Fin (page.head.l+4)→Bool×ℕ)
    (tag : Fin M×z.2.key.Points (X:=Fin n)→Fin M×z.2.key.Points (X:=Fin n)→Bool×ℕ)
    (sb : FinBook (Slots (z.2.key.Points (X:=Fin n)) z.2.key.Cells page.head.l M))
    (draw : sb.Id→Word×ℕ) (grid : Word×ℕ) (bits : List Bool)
    (bound : bits.length≤n^2) {k : ℕ}
    (P : Paint d.xs.Id page.head.l M) (Y : d.es.Id→Finset d.xs.Id)
    (σ : Slots d.xs.Id d.es.Id page.head.l M→Fin k)
    (W T B D F U Z : ℕ) (hW : 64≤W) (hT : 1≤T)
    (formModel : page.img.panel=panelTable scr)
    (hP : ∀ j i x,(ordinalPaint d.xs page.img.width rows root cmp tag j i x).1=P j i x)
    (hY : ∀ e x,(page.img.ordinalForbidden d e x).1=true↔x∈Y e)
    (hg : value grid.1=k) (hdraw : ∀ j,value (draw j).1=(σ (slotIndex d.xs d.es sb j)).val)
    (wa : PaidBound W T report.ordinalAmp) (wl : PaidBound W T report.ordinalLong)
    (wlen : ∀ e,PaidBound W T (report.ordinalLength d.es page.img.width edge e))
    (wscore : ∀ e x,PaidBound W T (report.ordinalScore d.xs d.es page.img.width eq edge e x))
    (wd : ∀ x y,PaidBound W T (report.ordinalDist d.xs page.img.width eq x y))
    (width : ∀ i,PaidBound W T (normalizedRead (pairWidth (page.img.testDesk d (page.head.l+1)).1.names page.img.width i)))
    (mass : PaidBound W T (normalizedRead (page.img.density,page.img.density.width+3)))
    (wDraw : ∀ j,(draw j).1.length≤W) (wg : grid.1.length≤W)
    (cp : ∀ j i x,(ordinalPaint d.xs page.img.width rows root cmp tag j i x).2≤T)
    (cf : ∀ e x,(page.img.ordinalForbidden d e x).2≤T)
    (cj : ∀ j,(slotMeterDraw d.xs d.es sb page.img.width draw j).2≤T) (cg : grid.2≤T)
    (caux : ∀ x,(page.img.ordinalAux d x).2≤T) (cport : ∀ e x,(planPort d.xs d.es page.img.width page.img.sockets e x).2≤T)
    (ctag : ∀ x,(page.img.ordinalTag d x).2+page.img.width+4≤T)
    (cpoint : ∀ i x,(page.img.ordinalPoint page.keys d i x).2≤T)
    (cactive : ∀ i,(page.img.ordinalActive page.keys d i).2≤T)
    (clabel : ∀ i,(page.img.ordinalAnchor page.keys d i).2≤T)
    (host : frozenCellBill (Fintype.card z.2.key.Nodes) (Fintype.card z.2.key.Cells) (Fintype.card z.2.key.Cells+1)≤T)
    (b : PaidBound W T (normalizedRead (page.img.bRat,page.img.bRat.width+3)))
    (Δ : PaidBound W T (normalizedRead (page.img.delta,page.img.delta.width+3)))
    (_K : PaidBound W T (normalizedRead (page.img.K,page.img.K.width+3)))
    (hM : M+2≤W) (cM : intTapeBill M 1≤T)
    (header : ∀ a,PaidBound W T (ConstantCost.inWords M page.head.N d.es.data.length page.head.l
      (page.img.testDesk d (page.head.l+1)).1.names.data.length d.xs.data.length (Fintype.card z.2.key.Nodes)
      (normalizedRead (page.img.bRat,page.img.bRat.width+3))
      (normalizedRead (page.img.delta,page.img.delta.width+3)) (normalizedRead (page.img.K,page.img.K.width+3)) a))
    (deskFee : (page.img.testDesk d (page.head.l+1)).2≤F)
    (blueFee : (page.img.ordinalForms d).2≤U)
    (fixedFee : (physicalRange d.xs.data.length).2+(planRows d.es page.img.width page.tile.edges).2≤Z)
    (distVal : ∀ i j,(planDist d.xs page.img.width page.img.source i j).1≤B)
    (distFee : ∀ i j,(planDist d.xs page.img.width page.img.source i j).2≤D) :
    let aCnt:=(page.img.testDesk d (page.head.l+1)).1.names.data.length
    let ne:=d.xs.data.length
    let e:=d.es.data.length
    let h:=d.ls.data.length
    let fc:=Fintype.card z.2.key.Cells
    let j:=fc+1
    let w:=page.img.width
    let l:=page.head.l
    let slots:=sb.data.length
    let C:=ConstantCost.limits W T ConstantCost.C
    let Bnd:=ConstantCost.limits W T ConstantCost.B
    let Lim:=ConstantCost.limits W T ConstantCost.L
    let Vg:=W+C.1+Bnd.1+Lim.1+uniformWeightW h W+uniformPriceW W+l+M+6
    let Ug:=T+uniformWeightK ne h W T+uniformPriceCost fc aCnt w W T
    let Sg:=uniformShareBill fc j (chartFullWidth Vg l M slots+1) (chartFullCost T Vg ne e l M slots)
        Vg T (chartShieldBill ne Vg T)+(3*aCnt+1)*(w+1)+7
    let Q:=C.2+Bnd.2+Lim.2+(1+l*(qUnit (l+3)+4))+intTapeBill M 1+T+invBill W
    let G:=3*page.img.guards.aux.length+1+Fintype.card z.2.key.Nodes+4+
      (terminalPermitBill ne aCnt fc (Vg+1) Vg Ug+Q+aCnt*(uniformPricesCost fc aCnt w W T+2))+
      (1+aCnt*((1+ne*(crowdedOneBill ne (Vg+1) Ug Sg Vg+3))+3)+Q)
    let Uo:=screenWidth fc W l M slots
    let To:=localSignalCost W T+1
    let Co:=screenCandidateBill fc j e W T ne l M slots z.2.key.scriptCap w
    let Fo:=screenDataBill z.2.key.scriptCap w W T
    let sc:=ConstantCost.limits W T ConstantCost.U
    let Vo:=max (stageW Uo 2) sc.1+6
    let Lo:=max (displayBill e Uo To (1+page.tile.picks.length*(Co+2))+scr.1.val*(Fo+2)+5) sc.2
    let Korder:=finishLookupBill e f y n w+laneBill ne ne ne Vo Lo D+Lo+4
    (pageTerminal page d report eq edge a rows root cmp tag sb draw grid bits).2 ≤
      F+U+Z+publishDenseBill ne t e f y n w (planRows d.es w page.tile.edges).1.length (ne*ne) Korder n B D G+9 := by
  dsimp only
  let w:=page.img.width
  let desk:=(page.img.testDesk d (page.head.l+1)).1
  let blue:=(page.img.ordinalForms d).1
  let vertices:=(physicalRange d.xs.data.length).1
  let paid:=slotMeterDraw d.xs d.es sb w draw
  let ix:=slotIndex d.xs d.es sb
  have Eindex : (fun i=>(slotOut d.xs d.es sb w i).1)=(ix : sb.Id→Slots d.xs.Id d.es.Id page.head.l M):=
    funext (slotOut_val d.xs d.es sb w)
  have Hdraw (j:sb.Id):value (paid j).1=(σ (ix j)).val:=hdraw j
  have WD (j:sb.Id):(paid j).1.length≤W:=wDraw j
  have ok:DeskAgrees (repeatScript (rebaseScript d.es scr) (page.head.l+1) desk.names) w desk.cells:=
    page.img.testDesk_model d formModel (page.head.l+1)
  have blueOk : blue=panelTable (rebaseScript d.es scr):=by
    change (writePanel d.es w page.img.panel).1=_
    rw [formModel,writePanel_exact]
  have gg:=pageGuard_fee page d desk report eq edge rows root cmp tag ix paid grid P Y σ W T hW hT
    ok hP hY hg Hdraw wa wl wlen wscore wd width mass WD wg cp cf cj cg caux ctag cpoint cactive clabel host header
  have oo (i:d.es.Id):=pageOrder_fee page d blue report eq edge a rows root cmp tag ix paid grid vertices page.tile.picks i
    P Y σ W T D hW hT blueOk hP hY hg Hdraw wa wl wlen wscore wd WD wg cp cf cj cg cport ctag host distFee b Δ hM cM
  have Lverts:vertices.length=d.xs.data.length:=by dsimp only [vertices];rw [physicalRange_val,List.length_finRange]
  have Gfee:=pageExtra_fee page
  refine pageTerminal_fee page d report eq edge a rows root cmp tag sb draw grid bits bound _ _ B D _ F U Z
     deskFee blueFee fixedFee ?_ ?_ ?_ distVal distFee
  · rw [Eindex]
    have A:=gg.1;have B:=gg.2
    exact Nat.add_le_add (Nat.add_le_add Gfee A) B
  · intro i
    rw [Eindex]
    exact (oo i).1.trans (by rw [Lverts])
  · intro i
    rw [Eindex]
    have H:=(oo i).2
    rw [Lverts] at H
    exact H

#print axioms pageTerminal_uniform
end
end KiwiLean.R412.BitWork
