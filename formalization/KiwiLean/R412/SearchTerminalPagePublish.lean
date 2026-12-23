import KiwiLean.R412.SearchTerminalPageOrder
import KiwiLean.R412.SearchMetadataPublishDense
import KiwiLean.R412.SearchMetadataMeterDraw
import KiwiLean.R412.SearchMetadataWireCount

/-! Single physical terminal run on an emitted page. The source and
original edge lists, chart desks, static placement arrays and already
parsed common grid are all consumed exactly once at the outer boundary.
The nominal publisher's dense-read overhead is proved separately. -/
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

def pageExtra (page : PageMeta H z scr) : Bool×ℕ :=
  let v:=wireLength page.img.guards.aux
  let c:=Fintype.card z.2.key.Nodes
  (decide (c=v.1),v.2+c+4)

def pageTerminal (page : PageMeta H z scr)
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
    (draw : sb.Id→Word×ℕ) (grid : Word×ℕ) (bits : List Bool) :
    Guarded (DiskFrame×Fraction)×ℕ :=
  let w:=page.img.width
  let desk:=page.img.testDesk d (page.head.l+1)
  let blue:=page.img.ordinalForms d
  let verts:=physicalRange d.xs.data.length
  let edges:=planRows d.es w page.tile.edges
  let index:=fun i=>(slotOut d.xs d.es sb w i).1
  let paidDraw:=slotMeterDraw d.xs d.es sb w draw
  let guard:=pageGuard page d desk.1 report eq edge rows root cmp tag index paidDraw grid
  let order:=pageOrder page d blue.1 report eq edge a rows root cmp tag index paidDraw grid verts.1 page.tile.picks
  let result:=publishDense a w edges.1 order (planDist d.xs w page.img.source)
    n bits (pageExtra page) guard.1 guard.2
  (result.1,desk.2+blue.2+verts.2+edges.2+result.2+9)

end
end KiwiLean.R412.BitWork
