import KiwiLean.R412.SearchTerminalScriptGuard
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

def pageGuard (page : PageMeta H z scr) (d : OrdinalPage (z.2.key.Points (X:=Fin n)) page.I z.2.key.Cells)
    (desk : TestDesk z.2.key.Palette d.es.Id scr.1.val (page.head.l+1))
    (report : ReportStore (z.2.key.Points (X:=Fin n)) z.2.key.Cells)
    (eq : z.2.key.Points (X:=Fin n)→z.2.key.Points (X:=Fin n)→Bool×ℕ)
    (edge : z.2.key.Cells→z.2.key.Cells→Bool×ℕ)
    {M slots : ℕ}
    (rows : List (Fin (page.head.l+4)×SplitRows (z.2.key.Points (X:=Fin n)) M))
    (root : z.2.key.Points (X:=Fin n))
    (cmp : Fin (page.head.l+4)→Fin (page.head.l+4)→Bool×ℕ)
    (tag : Fin M×z.2.key.Points (X:=Fin n)→Fin M×z.2.key.Points (X:=Fin n)→Bool×ℕ)
    (index : Fin slots→Slots d.xs.Id d.es.Id page.head.l M)
    (draw : Fin slots→Word×ℕ) (grid : Word×ℕ) : (Bool×ℕ)×(Bool×ℕ) :=
  let w:=page.img.width
  let rat:=fun f:Fraction=>normalizedRead (f,f.width+3)
  scriptGuard desk.cells w (page.img.ordinalTag d)
    (report.ordinalLength d.es w edge) (report.ordinalScore d.xs d.es w eq edge)
    report.ordinalAmp report.ordinalLong (report.ordinalDist d.xs w eq)
    (fun i=>normalizedRead (pairWidth desk.names w i))
    (page.img.ordinalPoint page.keys d) (page.img.ordinalActive page.keys d) (page.img.ordinalAnchor page.keys d)
    (fun _=>normalizedRead ((page.img.density,page.img.density.width+3)))
    (rat page.img.bRat) (rat page.img.delta) (rat page.img.K) page.head.N
    (Fintype.card z.2.key.Nodes)
    (ordinalPaint d.xs w rows root cmp tag) (page.img.ordinalForbidden d) (page.img.ordinalAux d)
    index draw grid

end
end KiwiLean.R412.BitWork
