import KiwiLean.R412.SearchTapeFeeRegisterNames
import KiwiLean.R412.SearchStaticPricedQuality
import KiwiLean.R412.SearchTapePhysicalRatePower
import KiwiLean.R412.SearchTapeGrowthGame
import KiwiLean.R412.SearchTapeSupplyRows

/-! All fixed-host size functions used by the dynamic loop are evaluated
on the genuine printer. No polynomial depending on the in-flight random
word or on the choice of placement/script is permitted. -/
set_option autoImplicit false
set_option synthInstance.maxSize 6144
set_option maxHeartbeats 260000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive BitWork FeeBounds ForestMeter
variable {h k:ℕ}
set_option quotPrecheck false
local notation "A" => PriceCase h k
local notation "n" => srcSize h k
noncomputable def chargedGate (a:A):=pageGameBill a.m a.p.labels.length a.w.numCols a.charge.1.length a.w.numCols a.rowW
  a.sweepSource.bitHeader (a.sourceReg .A) (a.sourceReg .M) a.sweepSource.levels (a.sourceReg .T) a.clockCells
  (Classical.choose minCost_power) a.layerBudget a.layerBudget
theorem growChargedGate:Grow (fun a:A=>a.chargedGate):=
  g_pageGameBill (Classical.choose minCost_power) growM growLabelCount growDimension
    growMatrixRows growDimension growRowW growHeader (growReg .A) (growReg .M) growLevels (growReg .T)
    growClockCells growLayerBudget growLayerBudget
#print axioms growYWidth
#print axioms growChargedGate
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
