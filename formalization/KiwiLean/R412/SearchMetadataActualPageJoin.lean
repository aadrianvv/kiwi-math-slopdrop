import KiwiLean.R412.SearchMetadataPagePhysicsJoin
import KiwiLean.R412.SearchMetadataWireSizes
import KiwiLean.R412.SearchMetadataSubmittedReports
import KiwiLean.R412.SearchTapeExpectedReceipt
import KiwiLean.R412.SearchTerminalPageJoin
import KiwiLean.R412.SearchTerminalExtraRead
/-! Join the actual geometry, gate and proposed edges on a real host-admitted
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
theorem submittedPageJoin (placed:placementBook H a.z.2.key=some p) (bits:Word) (b:CoinField (C).words)
    (r:Report XX EE M a.w.numCols) (mask:r.S.forbidden=(a.w.renderMenu s).forbidden) (q:ReportStore XX EE)
    (rd:q.Reads (cart).eq (dev).edge r)
    (rows:List (Fin ((C).l+4)×SplitRows XX M)):
    offerView a.n (a.literalTerminal p s bits b q rows).1=
      mapPublic ((C).namedBox (a.resultVertices p s) (a.resultPieces p))
        ((C).print.finalAnswer (C).chart (C).scales (C).aux (C).diagram (C).vertex (flatAdj bits) (C).includeV
          (some r) (some (fun j i x=>(paintCell rows (cart).root ordinalTest ((cart).tag M) j i x).1))
          (a.expectedLottery p s b).2.2):=by
  have F:=a.literalJoinKernel p s bits b r q rows
  exact F (a.submittedGate p s placed b r mask q rd rows) (a.submittedLane p s placed b r mask q rd rows)
#print axioms submittedPageJoin
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
end
