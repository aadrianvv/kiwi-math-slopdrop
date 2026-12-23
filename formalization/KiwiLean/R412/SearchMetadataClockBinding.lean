import KiwiLean.R412.SearchMetadataCartRows
import KiwiLean.R412.SearchTapeClockTopology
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
theorem publishedCart_topology (M:ℕ): (a.publishedCart p scr M).Topology T M :=
  ⟨a.publishedCart_rows p scr M,(snapshot_columns a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps p scr a.hits).1⟩
#print axioms publishedCart_public
#print axioms publishedCart_rows
#print axioms publishedCart_topology
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
