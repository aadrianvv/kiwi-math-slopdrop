import KiwiLean.R412.SearchMetadataRollReadback
import KiwiLean.R412.SearchMetadataRollCongr
import KiwiLean.R412.SearchTapeExpectedReceipt
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 260000
set_option quotPrecheck false
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork ForestMeter
variable {h k:ℕ} (a:PriceCase h k) {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (p:Placement H a.z.2.key) (scr:a.z.2.key.Script) [Nonempty a.z.2.key.Cells]
local notation "C" => (a.w.toCode p scr a.o List.mem_finRange)
local notation "P" => (a.expectedPage H scr p)
local notation "XX" => a.z.2.key.Points (X:=Fin a.n)
local notation "EE" => a.z.2.key.Cells
local notation "xs₀" => (P).img.points
local notation "es₀" => ((P).img.ordinals (P).keys).1.es
local notation "xxN" => @listing_size XX (C).xDec (C).xFin xs₀ (P).keys.points.2 (P).keys.points.1
local notation "eeN" => @listing_size EE (C).eDec (C).eFin (es₀).data (es₀).total (es₀).unique
attribute [local irreducible] Fintype.card rollCode expectedLottery Snapshot.ordinals CodeView
theorem originalRollCodeView (bits:Word) (b:CoinField (C).words):
    CodeView C (a.resultVertices p scr) (a.resultPieces p) (flatAdj bits)
      (rollCode C xs₀ (es₀).data (P).keys.points.2 (es₀).total xxN eeN b)=
    CodeView C (a.resultVertices p scr) (a.resultPieces p) (flatAdj bits) (a.expectedLottery p scr b):=by
  let src:=rollCode C xs₀ (es₀).data (P).keys.points.2 (es₀).total xxN eeN
  let dst:=a.expectedLottery p scr
  have K:=codeView_roll_congr (n:=a.n) (w:=(C).words) C (a.resultVertices p scr) (a.resultPieces p)
    (flatAdj bits) src dst (a.originalRollLists p scr) b
  exact K
#print axioms originalRollCodeView
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
