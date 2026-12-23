import KiwiLean.R412.SearchTerminalScriptOrders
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

def pageOrder (page : PageMeta H z scr) (d : OrdinalPage (z.2.key.Points (X:=Fin n)) page.I z.2.key.Cells)
    (blue : List (Fin scr.1.val×Option (z.2.key.Palette×FormBox d.es.Id)))
    (report : ReportStore (z.2.key.Points (X:=Fin n)) z.2.key.Cells)
    (eq : z.2.key.Points (X:=Fin n)→z.2.key.Points (X:=Fin n)→Bool×ℕ)
    (edge : z.2.key.Cells→z.2.key.Cells→Bool×ℕ)
    {M slots f y t : ℕ} (a : FinishArrays d.xs.data.length d.es.data.length f y t n)
    (rows : List (Fin (page.head.l+4)×SplitRows (z.2.key.Points (X:=Fin n)) M))
    (root : z.2.key.Points (X:=Fin n))
    (cmp : Fin (page.head.l+4)→Fin (page.head.l+4)→Bool×ℕ)
    (tag : Fin M×z.2.key.Points (X:=Fin n)→Fin M×z.2.key.Points (X:=Fin n)→Bool×ℕ)
    (index : Fin slots→Slots d.xs.Id d.es.Id page.head.l M)
    (draw : Fin slots→Word×ℕ) (grid : Word×ℕ)
    (vertices : List d.xs.Id) (picks : List (Fin scr.1.val)) (i : d.es.Id) : List d.xs.Id×ℕ :=
  let w:=page.img.width
  let rat:=fun f:Fraction=>normalizedRead (f,f.width+3)
  let cell:=a.edge.atId w i
  let output:=scriptOrder vertices blue w (page.img.ordinalTag d)
    (report.ordinalLength d.es w edge) (report.ordinalScore d.xs d.es w eq edge)
    report.ordinalAmp report.ordinalLong (report.ordinalDist d.xs w eq)
    (ordinalPaint d.xs w rows root cmp tag) (page.img.ordinalForbidden d)
    (planPort d.xs d.es w page.img.sockets) index draw grid
    (terminalOrderScale (rat page.img.bRat) report.ordinalAmp (rat page.img.delta) M) picks i
    cell.1.left cell.1.right cell.1.closed (planDist d.xs w page.img.source)
  (output.1,cell.2+output.2+4)

end
end KiwiLean.R412.BitWork
