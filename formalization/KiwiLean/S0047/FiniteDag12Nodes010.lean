import KiwiLean.S0047.DirectRimNode
import KiwiLean.S0047.FiniteDag12Nodes004
import KiwiLean.S0047.FiniteDag12Nodes003
namespace KiwiLean.S0047
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem rc12_124_106 : directRimChar [3,1,1,1,1] [2,2,2,1] = (3:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1,1],1),([3,1,1],-2)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_31_26,rc12_28_26,by simp⟩
theorem rc12_126_106 : directRimChar [2,1,1,1,1,1] [2,2,2,1] = (0:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1],0)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_30_26,by simp⟩
theorem rc12_127_106 : directRimChar [1,1,1,1,1,1,1] [2,2,2,1] = (-1:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1,1],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_31_26,by simp⟩
theorem rc12_128_255 : directRimChar [8] [1,1,1,1,1,1,1,1] = (1:ℤ) := by
  decide
theorem rc12_136_255 : directRimChar [4,4] [1,1,1,1,1,1,1,1] = (14:ℤ) := by
  decide
theorem rc12_144_255 : directRimChar [5,3] [1,1,1,1,1,1,1,1] = (28:ℤ) := by
  decide
theorem rc12_160_255 : directRimChar [6,2] [1,1,1,1,1,1,1,1] = (20:ℤ) := by
  decide
theorem rc12_164_255 : directRimChar [3,3,2] [1,1,1,1,1,1,1,1] = (42:ℤ) := by
  decide
theorem rc12_168_255 : directRimChar [4,2,2] [1,1,1,1,1,1,1,1] = (56:ℤ) := by
  decide
theorem rc12_170_255 : directRimChar [2,2,2,2] [1,1,1,1,1,1,1,1] = (14:ℤ) := by
  decide
theorem rc12_192_255 : directRimChar [7,1] [1,1,1,1,1,1,1,1] = (7:ℤ) := by
  decide
theorem rc12_200_255 : directRimChar [4,3,1] [1,1,1,1,1,1,1,1] = (70:ℤ) := by
  decide
end
end KiwiLean.S0047
