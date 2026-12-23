import KiwiLean.R412.SearchMetadataLotteryTransport
import KiwiLean.R412.SearchMetadataSubmittedControl
import KiwiLean.R412.SearchTapeReachedBasis
import KiwiLean.R412.SearchMetadataActualReceipt
/-! Remove raw LP width, LP order and systematic dimensions at the actual
printed positive entry. The genuine tape experiment is a bijection of
its own declared number of fair bits, rather than a new independent
formal schedule for each property. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork ForestMeter PrivateGrid
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (scr:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]
set_option quotPrecheck false
local notation "C" => (a.w.toCode p scr a.o List.mem_finRange)
local notation "P" => (a.expectedPage H scr p)
attribute [local irreducible] Fintype.card CodeView PageMeta.tryPositive expectedLottery paidLottery
theorem pointwise_winner (placed:placementBook H a.z.2.key=some p) (bits:Word)
    (terminal:∀b:CoinField (C).words,a.TerminalReceipt p scr placed bits b) (v:CoinField (P).regs.fairBits):
    offerView a.n ((P).tryPositive a.charge.1 (List.ofFn v) ((P).storedSubmit bits)).1=
      CodeView C (a.resultVertices p scr) (a.resultPieces p) (flatAdj bits) (a.paidLottery p scr placed v):=by
  have K:=fun u:CoinField (C).words=>a.submitted_control p scr placed bits u (terminal u)
  exact a.paidLottery_transport p scr placed bits K v
/-- No hypothesis about the submitter or the graph bits: instantiate only the literal slots and report. -/
theorem actual_pointwise_winner (placed:placementBook H a.z.2.key=some p) (bits:Word) (v:CoinField (P).regs.fairBits):
    offerView a.n ((P).tryPositive a.charge.1 (List.ofFn v) ((P).storedSubmit bits)).1=
      CodeView C (a.resultVertices p scr) (a.resultPieces p) (flatAdj bits) (a.paidLottery p scr placed v):=
  a.pointwise_winner p scr placed bits (a.actualTerminalReceipt p scr placed bits) v
#print axioms pointwise_winner
#print axioms actual_pointwise_winner
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
