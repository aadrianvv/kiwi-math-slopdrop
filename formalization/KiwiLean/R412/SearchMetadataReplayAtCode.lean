import KiwiLean.R412.SearchMetadataCodeAttempt
import KiwiLean.R412.SearchTapeOriginalSender
import KiwiLean.R412.SearchTapeGraphRounds
import KiwiLean.R412.SearchMetadataPublishedCart
import KiwiLean.R412.SearchTapePageReindex
/-! Remove every finite-dimension cast between the actual executable
positive page and its true row interpretation. Both run the same real
LP/clock, retained report, terminal sampling and binary frame publisher;
even their metered inner costs coincide. -/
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
local notation "A" => cutBound (C).N (Fintype.card (C).X)
attribute [local irreducible] Fintype.card codeSheet senderForCode PageMeta.receiveReal Snapshot.ordinals publishedCart publishedReport
def replayAtCode (placed:placementBook H a.z.2.key=some p) (bits word:Word) (raw:List RawLine):Guarded (DiskFrame×Fraction)×ℕ:=
  namedAttempt C (a.publishedCart p s M) (a.publishedReport p s)
    (P).img.points (book).data word raw (a.senderForCode p s placed bits word)
#print axioms replayAtCode
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
