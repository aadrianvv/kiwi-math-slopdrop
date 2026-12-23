import KiwiLean.R412.SearchTerminalPageBill

/-! Composition of the actual setup and the complete metered dense
publisher. The caller supplies raw accessor caps discharged by the
uniform guard/order theorems, not a bound on a winning output. -/
set_option autoImplicit false
set_option synthInstance.maxSize 6144
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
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

def pageBill (page : PageMeta H z scr)
    (d : OrdinalPage (z.2.key.Points (X:=Fin n)) page.I z.2.key.Cells)
    {M f y t : ℕ} (sb : FinBook (Slots (z.2.key.Points (X:=Fin n)) z.2.key.Cells page.head.l M))
    (W T B D F U Z : ℕ) : PageBill where
  fc:=Fintype.card z.2.key.Cells
  nodes:=Fintype.card z.2.key.Nodes
  cap:=z.2.key.scriptCap
  a:=(page.img.testDesk d (page.head.l+1)).1.names.data.length
  ne:=d.xs.data.length
  e:=d.es.data.length
  h:=d.ls.data.length
  l:=page.head.l
  M:=M
  slots:=sb.data.length
  w:=page.img.width
  W:=W
  T:=T
  B:=B
  D:=D
  F:=F
  U:=U
  Z:=Z
  aux:=page.img.guards.aux.length
  t:=t
  f:=f
  y:=y
  n:=n
  rows:=(planRows d.es page.img.width page.tile.edges).1.length
  picks:=page.tile.picks.length
  tests:=scr.1.val

private theorem displayBill_add (e W K L x:ℕ) : displayBill e W K L+x=displayBill e W K (L+x) := by
  unfold displayBill
  omega

theorem pageTerminal_bill (page : PageMeta H z scr)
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
    (pageTerminal page d report eq edge a rows root cmp tag sb draw grid bits).2 ≤
      (@pageBill h n V E H z scr page d M f y t sb W T B D F U Z).cost := by
  have H:=@pageTerminal_uniform h n V E ‹Fintype V› ‹Fintype E› H z scr page d report eq edge M f y t a rows root cmp tag sb draw grid bits bound k P Y σ W T B D F U Z
    hW hT formModel hP hY hg hdraw wa wl wlen wscore wd width mass wDraw wg cp cf cj cg caux cport ctag cpoint cactive clabel
    host b Δ _K hM cM header deskFee blueFee fixedFee distVal distFee
  refine H.trans_eq ?_
  simp only [pageBill,PageBill.cost,displayBill_add]

#print axioms pageTerminal_bill
end
end KiwiLean.R412.BitWork
