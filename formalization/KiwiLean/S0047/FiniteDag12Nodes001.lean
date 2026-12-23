import KiwiLean.S0047.DirectRimNode
import KiwiLean.S0047.FiniteDag12Nodes000
namespace KiwiLean.S0047
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem rc12_7_6 : directRimChar [1,1,1] [2,1] = (-1:ℤ) := by
  refine directRimNode (by decide) [([1],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_1_1,by simp⟩
theorem rc12_8_15 : directRimChar [4] [1,1,1,1] = (1:ℤ) := by
  decide
theorem rc12_10_15 : directRimChar [2,2] [1,1,1,1] = (2:ℤ) := by
  decide
theorem rc12_12_15 : directRimChar [3,1] [1,1,1,1] = (3:ℤ) := by
  decide
theorem rc12_14_15 : directRimChar [2,1,1] [1,1,1,1] = (3:ℤ) := by
  decide
theorem rc12_15_15 : directRimChar [1,1,1,1] [1,1,1,1] = (1:ℤ) := by
  decide
theorem rc12_8_14 : directRimChar [4] [2,1,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([2],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_2_3,by simp⟩
theorem rc12_10_8 : directRimChar [2,2] [4] = (0:ℤ) := by
  refine directRimNode (by decide) [] _ (by decide) ?_
  simp
theorem rc12_10_12 : directRimChar [2,2] [3,1] = (-1:ℤ) := by
  refine directRimNode (by decide) [([1],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_1_1,by simp⟩
theorem rc12_10_14 : directRimChar [2,2] [2,1,1] = (0:ℤ) := by
  refine directRimNode (by decide) [([1,1],1),([2],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_3_3,rc12_2_3,by simp⟩
theorem rc12_12_14 : directRimChar [3,1] [2,1,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([1,1],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_3_3,by simp⟩
theorem rc12_14_8 : directRimChar [2,1,1] [4] = (1:ℤ) := by
  refine directRimNode (by decide) [([],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_0_0,by simp⟩
end
end KiwiLean.S0047
