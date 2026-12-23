import KiwiLean.R412.SearchMetadataReplayAtCode
import KiwiLean.R412.SearchMetadataObservedPair
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork Bump.Exact ForestMeter PrivateGrid
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (s:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]
set_option quotPrecheck false
local notation "C" => a.w.toCode p s a.o List.mem_finRange
local notation "P" => a.expectedPage H s p
local notation "book" => (((P).img.ordinals (P).keys).1.es)
local notation "M" => 4096*(C).j
local notation "A" => namedCut C
attribute [local irreducible] Shape.rowSteps Shape.ruledAt Shape.siteAt
  Fintype.card codeSheet Snapshot.ordinals PageMeta.receiveReal
attribute [local irreducible] namedAttempt offerView PageMeta.storedSubmit
  senderForCode publishedCart publishedReport
theorem originalNamedPair (placed:placementBook H a.z.2.key=some p) (bits word:Word) (raw:List RawLine) :
    a.replayAtCode p s placed bits word raw = namedAttempt C (a.publishedCart p s M) (a.publishedReport p s)
      (P).img.points (book).data word raw (a.senderForCode p s placed bits word) := rfl
#print axioms originalNamedPair
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
