import KiwiLean.R412.SearchTapeCoinAlign
import KiwiLean.R412.SearchTapeExpectedPacket
/-! Bind the actual charged Boolean field to its original random tape. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork ForestMeter PrivateGrid
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (scr:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]
set_option quotPrecheck false
local notation "C" => (a.w.toCode p scr a.o List.mem_finRange)
local notation "P" => (a.expectedPage H scr p)
def paidLottery (placed:placementBook H a.z.2.key=some p):CoinField (P).regs.fairBits≃(C).Tape:=
  (alignCoins (a.expectedRegisters p scr placed).words).trans (a.expectedLottery p scr)
#print axioms paidLottery
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
