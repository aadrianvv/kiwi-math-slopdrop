import KiwiLean.R412.SearchMetadataProgramLottery
import KiwiLean.R412.SearchMetadataClaimsFromRun
import KiwiLean.R412.SearchMetadataPaidLottery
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
attribute [local irreducible] Fintype.card PageMeta.tryPositive
theorem original_counted_claims (placed:placementBook H a.z.2.key=some p) (bits:Word)
    (matchRun:∀q:CoinField (C).words,
      offerView a.n ((P).tryPositive a.charge.1 (List.ofFn q) ((P).storedSubmit bits)).1=
        CodeView C (a.resultVertices p scr) (a.resultPieces p) (flatAdj bits) (a.expectedLottery p scr q)):
    PageClaims bits P a.charge.1 C :=
  claims_from_original_count (b:=(C).words) bits P a.charge.1 C (a.resultVertices p scr) (a.resultPieces p)
    (a.expectedRegisters p scr placed).words (a.expectedLottery p scr) matchRun
#print axioms original_counted_claims
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
