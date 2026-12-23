import KiwiLean.R412.SearchTapeFeeRegisterNames
import KiwiLean.R412.SearchTapePageGameCost
/-! Numerical live gate bill, independent of the growth proof for its arithmetic expression. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive BitWork
variable {h k:ℕ}
local notation "A" => PriceCase h k
noncomputable def chargedGate (a:A):=pageGameBill a.m a.p.labels.length a.w.numCols a.charge.1.length a.w.numCols a.rowW
  a.sweepSource.bitHeader (a.sourceReg .A) (a.sourceReg .M) a.sweepSource.levels (a.sourceReg .T) a.clockCells
  (Classical.choose minCost_power) a.layerBudget a.layerBudget

end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
