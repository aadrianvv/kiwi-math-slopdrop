import KiwiLean.R412.SearchMetadataFinishView
import KiwiLean.R412.SearchMetadataActualPageJoin
import KiwiLean.R412.SearchTapeSenderPresent
import KiwiLean.R412.SearchTapeExpectedReceipt
import KiwiLean.R412.SearchTerminalPageJoin
import KiwiLean.R412.SearchTerminalExtraRead
/-! Full guarded physical proposal semantics on a real host-admitted
source, for every input tape, measured rows and LP state. No expected
winning LP, geometry check or external score is an assumption. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 260000
set_option quotPrecheck false
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Adaptive.ExactLP Markers Stretch.Cone.Run Stretch Spread BitWork Bump Bump.Exact PrivateGrid Perturbation.Exact ForestMeter
/- The source dimension is an unevaluated cardinal of the full LP alphabet. -/
attribute [local irreducible] Fintype.card
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (s:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]
local notation "C" => a.w.toCode p s a.o List.mem_finRange
local notation "PG" => a.originalPage p s
local notation "D" => ((PG).img.ordinals (PG).keys).1
local notation "VB" => verifierBooks p
local notation "M" => 4096*(C).j
local notation "cart" => a.publishedCart p s M
local notation "dev" => a.publishedReport p s
local notation "u" => (PG).img.width
local notation "ARR" => (setupFinish VB (D).xs (D).es u (PG).img.rulers (PG).img.sockets (PG).origin).1
local notation "SB" => (slotBook (D).xs (D).es (C).l M u).1

local notation "XX" => a.z.2.key.Points (X:=Fin a.n)
local notation "EE" => a.z.2.key.Cells
attribute [local irreducible] pageTerminal expectedLottery slotBook slotIndex Carrier.grid submittedDraw
attribute [local irreducible] measuredFinish setupFinish
set_option linter.defProp false in
def senderOffer (placed:placementBook H a.z.2.key=some p) (bits:Word) (b:CoinField (C).words)
    (q:ReportStore (C).X (C).E) (rows:List (Fin ((C).l+4)×SplitRows (C).X M)) :=
  let sent:=a.senderForCode_present p s placed bits b q rows
  let value:=congrArg (fun z:Guarded (DiskFrame×Fraction)×ℕ=>offerView a.n z.1) sent
  let finish:=a.measuredPageValue p s bits b q rows
  value.trans (congrArg (offerView a.n) finish)
#print axioms senderOffer
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
end
