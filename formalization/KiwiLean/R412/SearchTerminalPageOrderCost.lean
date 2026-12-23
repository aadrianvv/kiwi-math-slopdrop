import KiwiLean.R412.SearchTerminalPageOrder
import KiwiLean.R412.SearchTerminalScriptOrderUniform
import KiwiLean.R412.SearchTerminalOrderScaleCost
import KiwiLean.R412.SearchTerminalPageGuard
import KiwiLean.R412.SearchMetadataFinishArrays
import KiwiLean.R412.SearchMetadataBlueWire

/-! Actual unexpanded blueprint lane ordering, using physical reported
signals, original finite source and plan lists, and the saved edge
row for the left/right/closed decisions. -/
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

theorem pageOrder_fee (page : PageMeta H z scr) (d : OrdinalPage (z.2.key.Points (X:=Fin n)) page.I z.2.key.Cells)
    (blue : List (Fin scr.1.val×Option (z.2.key.Palette×FormBox d.es.Id)))
    (report : ReportStore (z.2.key.Points (X:=Fin n)) z.2.key.Cells)
    (eq : z.2.key.Points (X:=Fin n)→z.2.key.Points (X:=Fin n)→Bool×ℕ)
    (edge : z.2.key.Cells→z.2.key.Cells→Bool×ℕ)
    {M slots f y t : ℕ} (a : FinishArrays d.xs.data.length d.es.data.length f y t n)
    (rows : List (Fin (page.head.l+4)×SplitRows (z.2.key.Points (X:=Fin n)) M))
    (root : z.2.key.Points (X:=Fin n))
    (cmp : Fin (page.head.l+4)→Fin (page.head.l+4)→Bool×ℕ)
    (tag : Fin M×z.2.key.Points (X:=Fin n)→Fin M×z.2.key.Points (X:=Fin n)→Bool×ℕ)
    (index : Fin slots≃Slots d.xs.Id d.es.Id page.head.l M)
    (draw : Fin slots→Word×ℕ) (grid : Word×ℕ)
    (vertices : List d.xs.Id) (picks : List (Fin scr.1.val)) (i : d.es.Id)
    {k : ℕ} (P : Paint d.xs.Id page.head.l M) (Y : d.es.Id→Finset d.xs.Id)
    (σ : Slots d.xs.Id d.es.Id page.head.l M→Fin k)
    (W K D : ℕ) (hW : 64≤W) (hK : 1≤K)
    (hblue : blue=panelTable (rebaseScript d.es scr))
    (hP : ∀ j i x,(ordinalPaint d.xs page.img.width rows root cmp tag j i x).1=P j i x)
    (hY : ∀ e x,(page.img.ordinalForbidden d e x).1=true↔x∈Y e)
    (hg : value grid.1=k) (hdraw : ∀ j,value (draw j).1=(σ (index j)).val)
    (wa : PaidBound W K report.ordinalAmp) (wl : PaidBound W K report.ordinalLong)
    (wlen : ∀ e,PaidBound W K (report.ordinalLength d.es page.img.width edge e))
    (wscore : ∀ e x,PaidBound W K (report.ordinalScore d.xs d.es page.img.width eq edge e x))
    (wd : ∀ x y,PaidBound W K (report.ordinalDist d.xs page.img.width eq x y))
    (wj : ∀ j,(draw j).1.length≤W) (wg : grid.1.length≤W)
    (cp : ∀ j i x,(ordinalPaint d.xs page.img.width rows root cmp tag j i x).2≤K)
    (cf : ∀ e x,(page.img.ordinalForbidden d e x).2≤K) (cj : ∀ j,(draw j).2≤K) (cg : grid.2≤K)
    (cport : ∀ e x,(planPort d.xs d.es page.img.width page.img.sockets e x).2≤K)
    (ctag : ∀ x,(page.img.ordinalTag d x).2+page.img.width+4≤K)
    (host : frozenCellBill (Fintype.card z.2.key.Nodes) (Fintype.card z.2.key.Cells) (Fintype.card z.2.key.Cells+1)≤K)
    (cDist : ∀ x y,(planDist d.xs page.img.width page.img.source x y).2≤D)
    (b : PaidBound W K (normalizedRead (page.img.bRat,page.img.bRat.width+3)))
    (Δ : PaidBound W K (normalizedRead (page.img.delta,page.img.delta.width+3)))
    (hM : M+2≤W) (cM : intTapeBill M 1≤K) :
    let U:=screenWidth (Fintype.card z.2.key.Cells) W page.head.l M slots
    let T:=localSignalCost W K+1
    let C:=screenCandidateBill (Fintype.card z.2.key.Cells) (Fintype.card z.2.key.Cells+1) d.es.data.length W K d.xs.data.length page.head.l M slots z.2.key.scriptCap page.img.width
    let F:=screenDataBill z.2.key.scriptCap page.img.width W K
    let sc:=ConstantCost.limits W K ConstantCost.U
    let V:=max (stageW U 2) sc.1+6
    let L:=max (displayBill d.es.data.length U T (1+picks.length*(C+2))+scr.1.val*(F+2)+5) sc.2
    let out:=pageOrder page d blue report eq edge a rows root cmp tag index draw grid vertices picks i
    out.1.length≤vertices.length*vertices.length ∧
      out.2≤finishLookupBill d.es.data.length f y n page.img.width+laneBill d.xs.data.length vertices.length vertices.length V L D+L+4 := by
  dsimp only
  let w:=page.img.width
  let rat:=fun f:Fraction=>normalizedRead (f,f.width+3)
  let cell:=a.edge.atId w i
  have H:=scriptOrder_uniform (rebaseScript d.es scr) w (page.img.ordinalTag d)
    (report.ordinalLength d.es w edge) (report.ordinalScore d.xs d.es w eq edge) report.ordinalAmp report.ordinalLong
    (report.ordinalDist d.xs w eq) (ordinalPaint d.xs w rows root cmp tag) (page.img.ordinalForbidden d)
    (planPort d.xs d.es w page.img.sockets) index draw grid vertices picks i cell.1.left cell.1.right cell.1.closed
    (planDist d.xs w page.img.source) (terminalOrderScale (rat page.img.bRat) report.ordinalAmp (rat page.img.delta) M) P Y σ W K D (by omega)
    (normalizedRead_spec _).1 (fun _ _=>(normalizedRead_spec _).1) hP hY hg hdraw
    wa.1 wl.1 (fun e=>(wlen e).1) (fun e x=>(wscore e x).1) (fun x y=>(wd x y).1) wj wg
    wa.2 wl.2 (fun e=>(wlen e).2) (fun e x=>(wscore e x).2) (fun x y=>(wd x y).2)
    cp cf cj cg cport ctag host cDist _ _ (ConstantCost.orderScale_work M (rat page.img.bRat) report.ordinalAmp (rat page.img.delta) W K hW hK b wa Δ hM cM)
  let run:=fun q : List (Fin scr.1.val×Option (z.2.key.Palette×FormBox d.es.Id))=>
    scriptOrder vertices q w (page.img.ordinalTag d)
      (report.ordinalLength d.es w edge) (report.ordinalScore d.xs d.es w eq edge) report.ordinalAmp report.ordinalLong
      (report.ordinalDist d.xs w eq) (ordinalPaint d.xs w rows root cmp tag) (page.img.ordinalForbidden d)
      (planPort d.xs d.es w page.img.sockets) index draw grid
      (terminalOrderScale (rat page.img.bRat) report.ordinalAmp (rat page.img.delta) M) picks i
      cell.1.left cell.1.right cell.1.closed (planDist d.xs w page.img.source)
  have E := congrArg run hblue
  have HC:cell.2≤finishLookupBill d.es.data.length f y n w:=(a.lookup_fee w).1 i
  constructor
  · exact (congrArg (fun q : List d.xs.Id×ℕ=>q.1.length) E).le.trans H.1
  · have cost:=((congrArg Prod.snd E).le.trans H.2)
    let U:=screenWidth (Fintype.card z.2.key.Cells) W page.head.l M slots
    let T:=localSignalCost W K+1
    let C:=screenCandidateBill (Fintype.card z.2.key.Cells) (Fintype.card z.2.key.Cells+1) d.es.data.length W K d.xs.data.length page.head.l M slots z.2.key.scriptCap w
    let F:=screenDataBill z.2.key.scriptCap w W K
    let sc:=ConstantCost.limits W K ConstantCost.U
    let V:=max (stageW U 2) sc.1+6
    let L:=max (displayBill d.es.data.length U T (1+picks.length*(C+2))+scr.1.val*(F+2)+5) sc.2
    change (run blue).2≤laneBill d.xs.data.length vertices.length vertices.length V L D+L at cost
    change cell.2+(run blue).2+4≤finishLookupBill d.es.data.length f y n w+laneBill d.xs.data.length vertices.length vertices.length V L D+L+4
    simpa only [Nat.add_assoc] using Nat.add_le_add_right (Nat.add_le_add HC cost) 4

#print axioms pageOrder_fee
end
end KiwiLean.R412.BitWork
