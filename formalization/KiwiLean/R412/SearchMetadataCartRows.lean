import KiwiLean.R412.SearchMetadataPublishedCart
import KiwiLean.R412.SearchMetadataCartTransfer
import KiwiLean.R412.SearchMetadataClockPort
import KiwiLean.R412.SearchMetadataClockBoardRead
import KiwiLean.R412.SearchMetadataPublicClock
import KiwiLean.R412.SearchMetadataFaceBinding
import KiwiLean.R412.SearchMetadataSnapshotBoard
/-! Bind the graph-free, physical clock cart to the entire original kit
on every parsed candidate LP point. No validity of a guessed drawing,
oracle for profile/mask, feasible program, or successful sample is assumed. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork Bump.Exact BoardMeter
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (scr:a.z.2.key.Script)
set_option quotPrecheck false
local notation "S" => (a.currentImage p scr).1
local notation "K" => a.pageKeys p scr
variable [Nonempty a.z.2.key.Cells]
local notation "T" => a.w.rawTables a.z.2.key.standardWords (Route.candidates a.z.2.key.RawRays) a.o (a.w.listing a.z.2.key.standardPrint List.mem_finRange).column.toEmbedding
attribute [local irreducible] Shape.rowSteps Shape.ruledAt Shape.siteAt
set_option linter.unusedSectionVars false in
theorem publishedCart_rows (M:ℕ) (y:TapeRow a.w.numCols) (ok:y.ok) :
    (a.publishedCart p scr M).Reads y ((T).kit M y.point) := by
  let dims:=a.pageDims p scr
  have B:=snapshot_board a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits
  have L:=a.labelCells_for_buckets p scr
  have X:=(snapshot_columns a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits).1
  exact (S).cartAt_reads K a.o M dims.1 dims.2.1 dims.2.2 y ok T
    (a.publishedFace_reads p scr y) X L.2.1 L.1 (fun i=>⟨L.2.2.2.2.1,L.2.2.2.1 i⟩)
    L.2.2.1 (a.published_clock p scr) _ _ B.1 B.2
#print axioms publishedCart_rows
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
