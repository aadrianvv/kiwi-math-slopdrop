import KiwiLean.S0047.DirectRimNode
import KiwiLean.S0047.FiniteDag12Nodes002
namespace KiwiLean.S0047
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem rc12_32_42 : directRimChar [6] [2,2,2] = (1:ℤ) := by
  refine directRimNode (by decide) [([4],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_8_10,by simp⟩
theorem rc12_36_42 : directRimChar [3,3] [2,2,2] = (-3:ℤ) := by
  refine directRimNode (by decide) [([2,2],2),([3,1],-1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_10_10,rc12_12_10,by simp⟩
theorem rc12_40_42 : directRimChar [4,2] [2,2,2] = (3:ℤ) := by
  refine directRimNode (by decide) [([2,2],2),([4],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_10_10,rc12_8_10,by simp⟩
theorem rc12_42_42 : directRimChar [2,2,2] [2,2,2] = (3:ℤ) := by
  refine directRimNode (by decide) [([2,1,1],-1),([2,2],2)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_14_10,rc12_10_10,by simp⟩
theorem rc12_48_42 : directRimChar [5,1] [2,2,2] = (-1:ℤ) := by
  refine directRimNode (by decide) [([3,1],-1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_12_10,by simp⟩
theorem rc12_56_42 : directRimChar [4,1,1] [2,2,2] = (-2:ℤ) := by
  refine directRimNode (by decide) [([2,1,1],-1),([4],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_14_10,rc12_8_10,by simp⟩
theorem rc12_58_42 : directRimChar [2,2,1,1] [2,2,2] = (-3:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1],1),([2,2],2)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_15_10,rc12_10_10,by simp⟩
theorem rc12_60_42 : directRimChar [3,1,1,1] [2,2,2] = (2:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1],1),([3,1],-1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_15_10,rc12_12_10,by simp⟩
theorem rc12_62_42 : directRimChar [2,1,1,1,1] [2,2,2] = (1:ℤ) := by
  refine directRimNode (by decide) [([2,1,1],-1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_14_10,by simp⟩
theorem rc12_63_42 : directRimChar [1,1,1,1,1,1] [2,2,2] = (-1:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_15_10,by simp⟩
theorem rc12_112_127 : directRimChar [5,1,1] [1,1,1,1,1,1,1] = (15:ℤ) := by
  decide
theorem rc12_124_127 : directRimChar [3,1,1,1,1] [1,1,1,1,1,1,1] = (15:ℤ) := by
  decide
end
end KiwiLean.S0047
