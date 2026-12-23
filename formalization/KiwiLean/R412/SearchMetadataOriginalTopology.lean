import KiwiLean.R412.SearchTapeChosenTables
import KiwiLean.R412.SearchMetadataClockBinding
/-! Bind the actual immutable clock topology to the original Code's own finite
source dictionaries. No new table is constructed or a winning schema assumed. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 260000
set_option quotPrecheck false
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork Bump Bump.Exact BoardMeter
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (scr:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]
local notation "C" => (a.w.toCode p scr a.o List.mem_finRange)
local notation "XX" => a.z.2.key.Points (X:=Fin a.n)
local notation "M" => 4096*(C).j
local notation "TB" => a.w.rawTables a.z.2.key.standardWords (Route.candidates a.z.2.key.RawRays) a.o
  (a.w.listing a.z.2.key.standardPrint List.mem_finRange).column.toEmbedding
attribute [local irreducible] Shape.PreparedRow.rawTables Shape.PreparedRow.listing Shape.rowSteps Shape.ruledAt Shape.siteAt Fintype.card
theorem originalTopology : SourceTopology C (a.publishedCart p scr M):=by
  let f:Fintype XX:=inferInstance
  let d:DecidableEq XX:=inferInstance
  have E:=a.w.source_table_projection p scr a.o List.mem_finRange
  have Q:=a.publishedCart_topology p scr M
  have Z:=from_source_topology (n:=a.n) (H:=H) C (a.publishedCart p scr M) TB f d E Q
  exact Z
#print axioms originalTopology
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
