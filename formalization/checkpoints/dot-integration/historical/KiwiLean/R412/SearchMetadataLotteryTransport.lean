import KiwiLean.R412.SearchMetadataLotteryCast
import KiwiLean.R412.SearchMetadataPaidLottery
import KiwiLean.R412.SearchTapeExpectedReceipt
import KiwiLean.R412.SearchTapePositiveRunner
import KiwiLean.R412.SearchTapePagePrize
/-! An arbitrary bit string and its cardinality transport run the same literal
binary sender. No change of the underlying sample in comparing winner laws. -/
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
attribute [local irreducible] Fintype.card codeSheet PageMeta.receiveReal PageMeta.tryPositive expectedLottery alignCoins CodeView
theorem paidLottery_transport (placed:placementBook H a.z.2.key=some p) (bits:Word)
    (control:∀u:CoinField (C).words,
      offerView a.n ((P).tryPositive a.charge.1 (List.ofFn u) ((P).storedSubmit bits)).1=
        CodeView C (a.resultVertices p scr) (a.resultPieces p) (flatAdj bits) (a.expectedLottery p scr u))
    (v:CoinField (P).regs.fairBits):
    offerView a.n ((P).tryPositive a.charge.1 (List.ofFn v) ((P).storedSubmit bits)).1=
      CodeView C (a.resultVertices p scr) (a.resultPieces p) (flatAdj bits) (a.paidLottery p scr placed v):=by
  let src:=fun w:Word=>offerView a.n ((P).tryPositive a.charge.1 w ((P).storedSubmit bits)).1
  let dst:=CodeView C (a.resultVertices p scr) (a.resultPieces p) (flatAdj bits)
  have receipt:=play_align_roll (n:=(P).regs.fairBits) (m:=(C).words) (a.expectedRegisters p scr placed).words (a.expectedLottery p scr) src dst control v
  exact receipt
#print axioms paidLottery_transport
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
