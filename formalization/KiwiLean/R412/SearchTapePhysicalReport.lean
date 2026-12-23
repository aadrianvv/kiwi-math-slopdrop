import KiwiLean.R412.SearchTapeReportModelTransfer
import KiwiLean.R412.SearchTapeReportDevice
import KiwiLean.R412.SearchMetadataFaceCharges
import KiwiLean.R412.SearchMetadataPublishedCart

/-! Specialize the report device to one actually emitted immutable page.
Only stored rows, static shape/host data, and the original source index
are read by the construction; a prepared row is not a runtime argument. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork Bump.Exact Adaptive
namespace PriceCase
open Markers Stretch.Cone.Run Stretch Spread
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (scr:a.z.2.key.Script)
set_option quotPrecheck false
local notation "S" => (a.currentImage p scr).1
local notation "K" => a.pageKeys p scr
variable [Nonempty a.z.2.key.Cells]
local notation "TB" => a.w.rawTables a.z.2.key.standardWords (Route.candidates a.z.2.key.RawRays)
  a.o (a.w.listing a.z.2.key.standardPrint List.mem_finRange).column.toEmbedding
attribute [local irreducible] Shape.rowSteps Shape.ruledAt Shape.siteAt Shape.PreparedRow.rawTables Shape.PreparedRow.renderMenu Shape.PreparedRow.listing FinBook.sameKey
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
def publishedReport_fields :=
  let book:=((S).ordinals K).1.es
  let G:=snapshot_board a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits
  let X:=snapshot_columns a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits
  let Q:=snapshot_scalars a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits
    a.G a.graph a.conn a.two a.trees
  let F:=a.all_scalars_fit p scr 0
  let rail:=fun (e:a.z.2.key.Cells) (x:a.z.2.key.Points (X:=Fin a.n))=>
    snapshot_rail a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits e x (Fin.last _)
  let dims:=a.pageDims p scr
  (S).reportAt_models (N:=Shape.PreparedRow.levelCount (b:=a.z.2.key) (X:=Fin a.n)) (m:=a.w.numCols)
    (r:=a.z.2.key.rowSteps (edgeVal (rowEdge a.rows)) (clues a.o a.z.2) a.z.1.val a.w.tag)
    K a.o book dims.1 dims.2.1 dims.2.2 TB (a.w.renderMenu scr)
    (fun y _=>a.publishedFace_reads p scr y) G.1 X.1 ⟨F.2.2.2.1.1,Q.2.2.2.1⟩
    ⟨F.2.2.2.2.1.1,Q.2.2.2.2.1⟩ (fun e x=>⟨(halfWire_bounds (savedRad (S).axes (S).width e x).1 _ le_rfl).1,(rail e x).1⟩)
    (fun e=>(rail e (.inl a.o)).2.2.2.1)
#print axioms publishedReport_fields
end PriceCase
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
end
