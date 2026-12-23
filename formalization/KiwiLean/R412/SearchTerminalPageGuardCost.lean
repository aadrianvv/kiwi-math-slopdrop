import KiwiLean.R412.SearchTerminalPageGuard
import KiwiLean.R412.SearchTerminalFullDeskBudget
import KiwiLean.R412.SearchTerminalOrdinalReportCost
import KiwiLean.R412.SearchMetadataPageMeta
import KiwiLean.R412.SearchMetadataExpandedInput

/-! Actual terminal guard wired to a retained numerical report, immutable
emitted PageMeta, and the just-read physical shared grid. The only
runtime arguments not yet contained in the page are its paint and
grid words. Every tested form-level pair is read from the real desk. -/
set_option autoImplicit false
set_option synthInstance.maxSize 6144
set_option linter.unusedSectionVars false
namespace KiwiLean.R412.BitWork
open Routing Perturbation Perturbation.Exact Bump.Exact Stretch.Cone.Run
open Routing.Diagram.Search.StaticMeter
open Routing.Diagram.Search.ForestMeter
open Adaptive
open scoped Classical
noncomputable section
variable {h n : ℕ} {V E : Type} [Fintype V] [Fintype E] {H : Diagram V E}
variable {z : SerialCell h (Fin n)} {scr : z.2.key.Script}

theorem pageGuard_fee (page : PageMeta H z scr) (d : OrdinalPage (z.2.key.Points (X:=Fin n)) page.I z.2.key.Cells)
    (desk : TestDesk z.2.key.Palette d.es.Id scr.1.val (page.head.l+1))
    (report : ReportStore (z.2.key.Points (X:=Fin n)) z.2.key.Cells)
    (eq : z.2.key.Points (X:=Fin n)→z.2.key.Points (X:=Fin n)→Bool×ℕ)
    (edge : z.2.key.Cells→z.2.key.Cells→Bool×ℕ)
    {M slots : ℕ}
    (rows : List (Fin (page.head.l+4)×SplitRows (z.2.key.Points (X:=Fin n)) M))
    (root : z.2.key.Points (X:=Fin n))
    (cmp : Fin (page.head.l+4)→Fin (page.head.l+4)→Bool×ℕ)
    (tag : Fin M×z.2.key.Points (X:=Fin n)→Fin M×z.2.key.Points (X:=Fin n)→Bool×ℕ)
    (index : Fin slots≃Slots d.xs.Id d.es.Id page.head.l M)
    (draw : Fin slots→Word×ℕ) (grid : Word×ℕ)
    {k : ℕ} (P : Paint d.xs.Id page.head.l M) (Y : d.es.Id→Finset d.xs.Id)
    (σ : Slots d.xs.Id d.es.Id page.head.l M→Fin k)
    (W T : ℕ) (hW : 64≤W) (hT : 1≤T)
    (ok : DeskAgrees (repeatScript (rebaseScript d.es scr) (page.head.l+1) desk.names) page.img.width desk.cells)
    (hP : ∀ j i x,(ordinalPaint d.xs page.img.width rows root cmp tag j i x).1=P j i x)
    (hY : ∀ e x,(page.img.ordinalForbidden d e x).1=true↔x∈Y e)
    (hg : value grid.1=k) (hdraw : ∀ j,value (draw j).1=(σ (index j)).val)
    (wa : PaidBound W T report.ordinalAmp) (wl : PaidBound W T report.ordinalLong)
    (wlen : ∀ e,PaidBound W T (report.ordinalLength d.es page.img.width edge e))
    (wscore : ∀ e x,PaidBound W T (report.ordinalScore d.xs d.es page.img.width eq edge e x))
    (wd : ∀ x y,PaidBound W T (report.ordinalDist d.xs page.img.width eq x y))
    (wr : ∀ i,PaidBound W T (normalizedRead (pairWidth desk.names page.img.width i)))
    (wm : PaidBound W T (normalizedRead (page.img.density,page.img.density.width+3)))
    (wj : ∀ j,(draw j).1.length≤W) (wg : grid.1.length≤W)
    (cp : ∀ j i x,(ordinalPaint d.xs page.img.width rows root cmp tag j i x).2≤T)
    (cf : ∀ e x,(page.img.ordinalForbidden d e x).2≤T) (cj : ∀ j,(draw j).2≤T) (cg : grid.2≤T)
    (caux : ∀ x,(page.img.ordinalAux d x).2≤T)
    (ctag : ∀ x,(page.img.ordinalTag d x).2+page.img.width+4≤T)
    (cpoint : ∀ i x,(page.img.ordinalPoint page.keys d i x).2≤T)
    (cactive : ∀ i,(page.img.ordinalActive page.keys d i).2≤T)
    (clabel : ∀ i,(page.img.ordinalAnchor page.keys d i).2≤T)
    (host : frozenCellBill (Fintype.card z.2.key.Nodes) (Fintype.card z.2.key.Cells) (Fintype.card z.2.key.Cells+1)≤T)
    (header : ∀ a,PaidBound W T (ConstantCost.inWords M page.head.N d.es.data.length page.head.l desk.names.data.length d.xs.data.length
      (Fintype.card z.2.key.Nodes) (normalizedRead (page.img.bRat,page.img.bRat.width+3))
      (normalizedRead (page.img.delta,page.img.delta.width+3)) (normalizedRead (page.img.K,page.img.K.width+3)) a)) :
    let f:=Fintype.card z.2.key.Cells
    let j:=f+1
    let cap:=desk.names.data.length
    let n:=d.xs.data.length
    let h:=d.ls.data.length
    let e:=d.es.data.length
    let a:=desk.names.data.length
    let w:=page.img.width
    let l:=page.head.l
    let C:=ConstantCost.limits W T ConstantCost.C
    let Bnd:=ConstantCost.limits W T ConstantCost.B
    let Lim:=ConstantCost.limits W T ConstantCost.L
    let V:=W+C.1+Bnd.1+Lim.1+uniformWeightW h W+uniformPriceW W+l+M+6
    let U:=T+uniformWeightK n h W T+uniformPriceCost f cap w W T
    let S:=uniformShareBill f j (chartFullWidth V l M slots+1) (chartFullCost T V n e l M slots)
        V T (chartShieldBill n V T)+(3*cap+1)*(w+1)+7
    let Q:=C.2+Bnd.2+Lim.2+(1+l*(qUnit (l+3)+4))+intTapeBill M 1+T+invBill W
    let out:=pageGuard page d desk report eq edge rows root cmp tag index draw grid
    out.1.2≤terminalPermitBill n a f (V+1) V U+Q+a*(uniformPricesCost f cap w W T+2) ∧
    out.2.2≤1+a*((1+n*(crowdedOneBill n (V+1) U S V+3))+3)+Q := by
  dsimp only
  let w:=page.img.width
  let rat:=fun f:Fraction=>normalizedRead (f,f.width+3)
  exact deskGuard_budget (repeatScript (rebaseScript d.es scr) (page.head.l+1) desk.names) w desk.cells ok (page.img.ordinalTag d)
    (report.ordinalLength d.es w edge) (report.ordinalScore d.xs d.es w eq edge) report.ordinalAmp report.ordinalLong
    (report.ordinalDist d.xs w eq) (fun i=>normalizedRead (pairWidth desk.names w i))
    (page.img.ordinalPoint page.keys d) (page.img.ordinalActive page.keys d) (page.img.ordinalAnchor page.keys d)
    (fun _=>normalizedRead (page.img.density,page.img.density.width+3))
    (rat page.img.bRat) (rat page.img.delta) (rat page.img.K) page.head.N (Fintype.card z.2.key.Nodes)
    (ordinalPaint d.xs w rows root cmp tag) (page.img.ordinalForbidden d) (page.img.ordinalAux d)
    index draw grid P Y σ W T hW hT (normalizedRead_spec _).1 (fun _ _=>(normalizedRead_spec _).1)
    (fun _=>(normalizedRead_spec _).1) (fun _=>(normalizedRead_spec _).1) hP hY hg hdraw
    wa.1 wl.1 (fun e=>(wlen e).1) (fun e x=>(wscore e x).1) (fun x y=>(wd x y).1) wj wg
    (fun i=>(wr i).1) (fun _=>wm.1) wa.2 wl.2 (fun e=>(wlen e).2) (fun e x=>(wscore e x).2)
    (fun x y=>(wd x y).2) cp cf cj cg caux ctag (fun i=>(wr i).2) (fun _=>wm.2) cpoint cactive clabel host header

#print axioms pageGuard_fee
end
end KiwiLean.R412.BitWork
