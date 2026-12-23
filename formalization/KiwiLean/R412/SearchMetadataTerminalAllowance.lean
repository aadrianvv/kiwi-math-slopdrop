import KiwiLean.R412.SearchMetadataTerminalInventory
set_option autoImplicit false
set_option maxHeartbeats 130000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
open Adaptive BitWork ForestMeter
variable {h k:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E} (a:PriceCase h k)
def terminalStaticFee (H:Diagram V E) :=let t:=a.terminalSize
  (t+1)+a.terminalTime+a.geometryAllowance H+a.ordinalBuildBudget+a.expandedBudget+terminalRangeBill t+fixBill t+
    slotCost t+t*((t+4)*(t*t))+(3*(t+1)+1)+bookSize H h+12
theorem terminalStatic_grows (H:Diagram V E):Grow (fun a:PriceCase h k=>a.terminalStaticFee H):=by
  let t:=growthOf (@terminalSize_grows h k)
  have f:=terminalExtraGrowth t
  let shelf:Growing (srcSize h k):=⟨fun _=>bookSize H h,VisitGrowth.const _⟩
  exact ((t+1)+growthOf terminalTime_grows+growthOf (growGeometry H)+growthOf growOrdinalBuild+growthOf growExpandedBudget+
    growthOf f.2.1+growthOf f.1+growthOf (slotCostG t)+t*((t+4)*(t*t))+(3*(t+1)+1)+shelf+12).bound
theorem static_fee_components (H:Diagram V E) :
    let t:=a.terminalSize;let u:=a.terminalStaticFee H
    t+1≤u ∧ a.terminalTime≤u ∧ a.geometryAllowance H≤u ∧ a.ordinalBuildBudget≤u ∧
    a.expandedBudget≤u ∧ terminalRangeBill t≤u ∧ fixBill t≤u ∧ slotCost t≤u ∧
    t*((t+4)*(t*t))≤u ∧ 3*(t+1)+1≤u ∧ bookSize H h≤u:=by dsimp only [terminalStaticFee];omega
theorem all_static_terminal_receipts (H:Diagram V E):
    ∃j,∀a:PriceCase h k, a.terminalStaticFee H≤(a.n+2)^j := terminalStatic_grows H
#print axioms terminalStatic_grows
#print axioms all_static_terminal_receipts
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter.PriceCase
end
