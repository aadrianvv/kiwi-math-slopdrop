import KiwiLean.R412.SearchTapeExpectedControl
import KiwiLean.R412.SearchTapeReachedBasis
/-! Remove the LP shape, signed-word, and width input hypotheses on the genuine matrix. -/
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
attribute [local irreducible] Fintype.card CodeView PageMeta.tryPositive PageMeta.storedSubmit
theorem submitted_control (placed:placementBook H a.z.2.key=some p) (bits:Word) (u:CoinField (C).words)
    (terminal:a.TerminalReceipt p scr placed bits u):
    offerView a.n ((P).tryPositive a.charge.1 (List.ofFn u) ((P).storedSubmit bits)).1=
      CodeView C (a.resultVertices p scr) (a.resultPieces p) (flatAdj bits) (a.expectedLottery p scr u):=by
  have V:=a.trueSignedLines p scr
  have q:=a.expected_control p scr placed bits u a.charge.1 V.1 a.w.numCols a.rowW (Nat.le_add_right 1 _) V.2 terminal
  exact q
#print axioms submitted_control
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
