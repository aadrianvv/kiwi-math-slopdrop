import KiwiLean.R412.SearchForestPolynomial
import KiwiLean.R412.SearchTapeReportPorts
import KiwiLean.R412.SearchMetadataExpectedPage
import KiwiLean.R412.SearchMetadataPublishedCart
import KiwiLean.R412.SearchRawDeck
/-! Read back the source origin and equality wire, without loading
the full random-program or optimization proof. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 480000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (scr:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]
set_option quotPrecheck false
local notation "C" => (a.w.toCode p scr a.o List.mem_finRange)
local notation "P" => (a.expectedPage H scr p)
local notation "M" => (4096*(C).j)
local notation "X" => a.z.2.key.Points (X:=Fin a.n)
local notation "books" => ((P).img.ordinals (P).keys).1
local notation "cart" => a.publishedCart p scr M
local notation "dev" => a.publishedReport p scr
attribute [local irreducible] Fintype.card Snapshot.ordinals
theorem originPointCount : (P).img.points.length=@Fintype.card X (C).xFin :=
  @ForestMeter.listing_size X (C).xDec (C).xFin (P).img.points (P).keys.points.2 (P).keys.points.1
theorem originEdgeCount : (books).es.data.length=@Fintype.card a.z.2.key.Cells (C).eFin :=
  @ForestMeter.listing_size a.z.2.key.Cells (C).eDec (C).eFin (books).es.data (books).es.total (books).es.unique
#print axioms originPointCount
#print axioms originEdgeCount
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
