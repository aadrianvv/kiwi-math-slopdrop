import KiwiLean.R412.SearchTerminalScriptDisplayUniform
import KiwiLean.R412.SearchTerminalOrderScaleCost

/-! The occupied-bin count is bounded by the real original vertex
list length; the tariff never depends on a coordinate magnitude. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open Routing
theorem binStepBill_mono (n P Q W K D : ℕ) (h : P≤Q) :
    binStepBill n P W K D≤binStepBill n Q W K D := by
  have H:=pickFee_mono P Q D h
  have G : groupBill n P W K≤groupBill n Q W K := by unfold groupBill;gcongr
  unfold binStepBill
  gcongr

theorem laneBill_mono_rows (n P Q Q' W K D : ℕ) (h : Q≤Q') :
    laneBill n P Q W K D≤laneBill n P Q' W K D := by
  unfold laneBill
  dsimp only
  have H:=binStepBill_mono n Q Q' (indexWidth W+4)
    (indexBill W K+25*(indexWidth W+4)+(indexWidth W+2)+4) D h
  gcongr

#print axioms laneBill_mono_rows
end KiwiLean.R412.BitWork
