import KiwiLean.R412.SearchTapeExpectedPacket
import KiwiLean.R412.SearchTapeStoredSender
import KiwiLean.R412.SearchTapeSenderCastBase

/-! Transport the actual data-bearing terminal continuation; this does not depend on solving its LP. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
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
def senderForCode (placed:placementBook H a.z.2.key=some p) (bits word:Word):
    Sender (C).X (C).E (DiskFrame×Fraction) M (C).l:=
  let F:=a.expectedRegisters p s placed
  senderAt (((P).storedSubmit bits) ((P).receiveReal word).1) F.width (congrArg SweepSource.paint F.src)
#print axioms senderForCode
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
