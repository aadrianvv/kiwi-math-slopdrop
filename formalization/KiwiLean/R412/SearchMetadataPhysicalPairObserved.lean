import KiwiLean.R412.SearchMetadataTryObservation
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
  Fintype.card codeSheet Snapshot.ordinals PageMeta.receiveReal readSupplyRegisters
attribute [local irreducible] namedAttempt offerView PageMeta.tryPositive PageMeta.storedSubmit
  senderForCode publishedCart publishedReport
attribute [local irreducible] replayAtCode expectedPage
theorem originalTryPair (placed:placementBook H a.z.2.key=some p) (bits word:Word) (raw:List RawLine) :
    ObservedPair a.n ((P).tryPositive raw word ((P).storedSubmit bits)) (a.replayAtCode p s placed bits word raw) := by
  exact a.originalTryObservation p s placed bits word raw
#print axioms originalTryPair
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
