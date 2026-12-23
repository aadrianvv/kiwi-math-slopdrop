import KiwiLean.S0047.DirectRimNode
import KiwiLean.S0047.FiniteDag12Nodes001
namespace KiwiLean.S0047
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem rc12_31_26 : directRimChar [1,1,1,1,1] [2,2,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([1,1,1],-1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_7_6,by simp⟩
theorem rc12_32_63 : directRimChar [6] [1,1,1,1,1,1] = (1:ℤ) := by
  decide
theorem rc12_36_63 : directRimChar [3,3] [1,1,1,1,1,1] = (5:ℤ) := by
  decide
theorem rc12_40_63 : directRimChar [4,2] [1,1,1,1,1,1] = (9:ℤ) := by
  decide
theorem rc12_42_63 : directRimChar [2,2,2] [1,1,1,1,1,1] = (5:ℤ) := by
  decide
theorem rc12_48_63 : directRimChar [5,1] [1,1,1,1,1,1] = (5:ℤ) := by
  decide
theorem rc12_52_63 : directRimChar [3,2,1] [1,1,1,1,1,1] = (16:ℤ) := by
  decide
theorem rc12_56_63 : directRimChar [4,1,1] [1,1,1,1,1,1] = (10:ℤ) := by
  decide
theorem rc12_58_63 : directRimChar [2,2,1,1] [1,1,1,1,1,1] = (9:ℤ) := by
  decide
theorem rc12_60_63 : directRimChar [3,1,1,1] [1,1,1,1,1,1] = (10:ℤ) := by
  decide
theorem rc12_62_63 : directRimChar [2,1,1,1,1] [1,1,1,1,1,1] = (5:ℤ) := by
  decide
theorem rc12_63_63 : directRimChar [1,1,1,1,1,1] [1,1,1,1,1,1] = (1:ℤ) := by
  decide
end
end KiwiLean.S0047
