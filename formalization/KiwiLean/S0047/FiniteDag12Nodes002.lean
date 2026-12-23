import KiwiLean.S0047.DirectRimNode
import KiwiLean.S0047.FiniteDag12Nodes000
namespace KiwiLean.S0047
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem rc12_14_12 : directRimChar [2,1,1] [3,1] = (0:ℤ) := by
  refine directRimNode (by decide) [] _ (by decide) ?_
  simp
theorem rc12_14_14 : directRimChar [2,1,1] [2,1,1] = (-1:ℤ) := by
  refine directRimNode (by decide) [([2],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_2_3,by simp⟩
theorem rc12_15_14 : directRimChar [1,1,1,1] [2,1,1] = (-1:ℤ) := by
  refine directRimNode (by decide) [([1,1],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_3_3,by simp⟩
theorem rc12_8_10 : directRimChar [4] [2,2] = (1:ℤ) := by
  refine directRimNode (by decide) [([2],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_2_2,by simp⟩
theorem rc12_10_10 : directRimChar [2,2] [2,2] = (2:ℤ) := by
  refine directRimNode (by decide) [([1,1],-1),([2],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_3_2,rc12_2_2,by simp⟩
theorem rc12_12_10 : directRimChar [3,1] [2,2] = (-1:ℤ) := by
  refine directRimNode (by decide) [([1,1],-1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_3_2,by simp⟩
theorem rc12_14_10 : directRimChar [2,1,1] [2,2] = (-1:ℤ) := by
  refine directRimNode (by decide) [([2],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_2_2,by simp⟩
theorem rc12_15_10 : directRimChar [1,1,1,1] [2,2] = (1:ℤ) := by
  refine directRimNode (by decide) [([1,1],-1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_3_2,by simp⟩
theorem rc12_16_31 : directRimChar [5] [1,1,1,1,1] = (1:ℤ) := by
  decide
theorem rc12_24_31 : directRimChar [4,1] [1,1,1,1,1] = (4:ℤ) := by
  decide
theorem rc12_28_31 : directRimChar [3,1,1] [1,1,1,1,1] = (6:ℤ) := by
  decide
theorem rc12_30_31 : directRimChar [2,1,1,1] [1,1,1,1,1] = (4:ℤ) := by
  decide
end
end KiwiLean.S0047
