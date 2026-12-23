import KiwiLean.R412.SearchTerminalPageOrder
import KiwiLean.R412.SearchTerminalOrdinalRecord
import KiwiLean.R412.SearchTerminalCarrierBlueprint

/-! The actual unexpanded per-edge lane order reads the original
candidate's named blueprint, not a new order chosen after acceptance. -/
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

theorem pageOrder_reads (page : PageMeta H z scr) (d : OrdinalPage (z.2.key.Points (X:=Fin n)) page.I z.2.key.Cells)
    (blue : List (Fin scr.1.val×Option (z.2.key.Palette×FormBox d.es.Id)))
    (report : ReportStore (z.2.key.Points (X:=Fin n)) z.2.key.Cells)
    (eq : z.2.key.Points (X:=Fin n)→z.2.key.Points (X:=Fin n)→Bool×ℕ)
    (edge : z.2.key.Cells→z.2.key.Cells→Bool×ℕ)
    {M slots f y t k m : ℕ} (a : FinishArrays d.xs.data.length d.es.data.length f y t n)
    (rows : List (Fin (page.head.l+4)×SplitRows (z.2.key.Points (X:=Fin n)) M))
    (root : z.2.key.Points (X:=Fin n))
    (cmp : Fin (page.head.l+4)→Fin (page.head.l+4)→Bool×ℕ)
    (tag : Fin M×z.2.key.Points (X:=Fin n)→Fin M×z.2.key.Points (X:=Fin n)→Bool×ℕ)
    (index : Fin slots≃Slots d.xs.Id d.es.Id page.head.l M)
    (draw : Fin slots→Word×ℕ) (grid : Word×ℕ)
    (vertices : List d.xs.Id) (picks : List (Fin scr.1.val))
    (r : Report (z.2.key.Points (X:=Fin n)) z.2.key.Cells M m)
    (σ : Slots (z.2.key.Points (X:=Fin n)) z.2.key.Cells page.head.l M→Fin k)
    (J : Blueprint d.xs.Id d.es.Id (Fin scr.1.val) (Fin f) (Fin t))
    (b Δ : ℚ) (read : report.Reads eq edge r)
    (hblue : blue=panelTable (rebaseScript d.es scr))
    (hname : J.name=PanelForms.selector (rebaseScript d.es scr) (fun x=>(page.img.ordinalTag d x).1))
    (hport : ∀ e x,(planPort d.xs d.es page.img.width page.img.sockets e x).1=J.port e x)
    (hforbid : ∀ e x,(page.img.ordinalForbidden d e x).1=true↔d.xs.equiv x∈r.S.forbidden (d.es.equiv e))
    (hgrid : value grid.1=k)
    (hdraw : ∀ i,value (draw i).1=(Carrier.grid d.xs.equiv.symm d.es.equiv.symm σ (index i)).val)
    (hpicks : picks=J.picks)
    (hleft : ∀ i,(a.edge.atId page.img.width i).1.left=J.left i)
    (hright : ∀ i,(a.edge.atId page.img.width i).1.right=J.right i)
    (hclosed : ∀ i,(a.edge.atId page.img.width i).1.closed=J.closed i)
    (hdist : ∀ x y,(planDist d.xs page.img.width page.img.source x y).1=J.d x y)
    (hB : page.img.bRat.read=b) (hΔ : page.img.delta.read=Δ) :
    let s : Accepted (z.2.key.Points (X:=Fin n)) z.2.key.Cells M m page.head.l k :=
      ⟨r,fun j i x=>(paintCell rows root cmp tag j i x).1,σ⟩
    let A:=Carrier.accepted d.xs.equiv.symm d.es.equiv.symm s
    ∀ i,(pageOrder page d blue report eq edge a rows root cmp tag index draw grid vertices picks i).1=
      Carrier.orders J A vertices (10*b^2*r.S.amp*(ampScale Δ M)) i := by
  dsimp only
  intro i
  let w:=page.img.width
  let s : Accepted (z.2.key.Points (X:=Fin n)) z.2.key.Cells M m page.head.l k :=
      ⟨r,fun j i x=>(paintCell rows root cmp tag j i x).1,σ⟩
  let A:=Carrier.accepted d.xs.equiv.symm d.es.equiv.symm s
  let rat:=fun f:Fraction=>normalizedRead (f,f.width+3)
  have Dread:=report.ordinalDist_reads d.xs d.es w eq edge r read
  have Sread:=report.ordinalSignal_record d.xs d.es w eq edge r read
  have hD : A.report.d=fun x y=>(report.ordinalDist d.xs w eq x y).1.read:=funext fun x=>funext fun y=>(Dread x y).2.symm
  have R:=report.ordinalSignal_reads d.xs d.es w eq edge r read
  have amp : report.ordinalAmp.1.read=r.S.amp:=R.2.2.1
  have scale : (terminalOrderScale (rat page.img.bRat) report.ordinalAmp (rat page.img.delta) M).1.read=10*b^2*r.S.amp*(ampScale Δ M):=by
    rw [terminalOrderScale_read,(normalizedRead_spec _).2,amp,(normalizedRead_spec _).2,hB,hΔ]
  have F : (fun e x=>(planPort d.xs d.es w page.img.sockets e x).1)=J.port :=funext fun e=>funext (hport e)
  have G : (fun x y=>(planDist d.xs w page.img.source x y).1)=J.d :=funext fun x=>funext (hdist x)
  have P := scriptOrder_exact (rebaseScript d.es scr) w (page.img.ordinalTag d)
    (report.ordinalLength d.es w edge) (report.ordinalScore d.xs d.es w eq edge) report.ordinalAmp report.ordinalLong
    (report.ordinalDist d.xs w eq) (ordinalPaint d.xs w rows root cmp tag) (page.img.ordinalForbidden d)
    (planPort d.xs d.es w page.img.sockets) index draw grid A vertices picks i
    (a.edge.atId w i).1.left (a.edge.atId w i).1.right (a.edge.atId w i).1.closed
    (planDist d.xs w page.img.source) (terminalOrderScale (rat page.img.bRat) report.ordinalAmp (rat page.img.delta) M)
    (normalizedRead_spec _).1 (fun x y=>(Dread x y).1)
    (ordinalPaint_value d.xs w rows root cmp tag)
    (fun e x=>(hforbid e x).trans (by change _↔x∈(r.S.forbidden (d.es.equiv e)).map d.xs.equiv.symm.toEmbedding; simp))
    hgrid hdraw Sread hD
  have B := congrArg (fun q : List (Fin scr.1.val×Option (z.2.key.Palette×FormBox d.es.Id))=>
    (scriptOrder vertices q w (page.img.ordinalTag d)
      (report.ordinalLength d.es w edge) (report.ordinalScore d.xs d.es w eq edge) report.ordinalAmp report.ordinalLong
      (report.ordinalDist d.xs w eq) (ordinalPaint d.xs w rows root cmp tag) (page.img.ordinalForbidden d)
      (planPort d.xs d.es w page.img.sockets) index draw grid (terminalOrderScale (rat page.img.bRat) report.ordinalAmp (rat page.img.delta) M) picks i
      (a.edge.atId w i).1.left (a.edge.atId w i).1.right (a.edge.atId w i).1.closed (planDist d.xs w page.img.source)).1) hblue
  refine B.trans (P.trans ?_)
  rw [F,←hname,hpicks,hleft,hright,hclosed,G,scale]
  rfl

#print axioms pageOrder_reads
end
end KiwiLean.R412.BitWork
