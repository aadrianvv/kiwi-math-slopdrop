import KiwiLean.S0047.DirectRimNode
import KiwiLean.S0047.FiniteDag12Nodes000
import KiwiLean.S0047.FiniteDag12Nodes001
import KiwiLean.S0047.FiniteDag12Nodes002
namespace KiwiLean.S0047
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem rc12_48_40 : directRimChar [5,1] [4,2] = (-1:ℤ) := by
  refine directRimNode (by decide) [([1,1],-1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_3_2,by simp⟩
theorem rc12_48_52 : directRimChar [5,1] [3,2,1] = (0:ℤ) := by
  refine directRimNode (by decide) [([2,1],0)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_6_6,by simp⟩
theorem rc12_48_58 : directRimChar [5,1] [2,2,1,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([3,1],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_12_14,by simp⟩
theorem rc12_52_58 : directRimChar [3,2,1] [2,2,1,1] = (0:ℤ) := by
  refine directRimNode (by decide) [] _ (by decide) ?_
  simp
theorem rc12_56_58 : directRimChar [4,1,1] [2,2,1,1] = (-2:ℤ) := by
  refine directRimNode (by decide) [([2,1,1],-1),([4],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_14_14,rc12_8_14,by simp⟩
theorem rc12_58_58 : directRimChar [2,2,1,1] [2,2,1,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1],-1),([2,2],0)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_15_14,rc12_10_14,by simp⟩
theorem rc12_60_58 : directRimChar [3,1,1,1] [2,2,1,1] = (-2:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1],-1),([3,1],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_15_14,rc12_12_14,by simp⟩
theorem rc12_62_36 : directRimChar [2,1,1,1,1] [3,3] = (-1:ℤ) := by
  refine directRimNode (by decide) [([2,1],-1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_6_4,by simp⟩
theorem rc12_62_40 : directRimChar [2,1,1,1,1] [4,2] = (-1:ℤ) := by
  refine directRimNode (by decide) [([2],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_2_2,by simp⟩
theorem rc12_62_52 : directRimChar [2,1,1,1,1] [3,2,1] = (0:ℤ) := by
  refine directRimNode (by decide) [([2,1],0)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_6_6,by simp⟩
theorem rc12_62_58 : directRimChar [2,1,1,1,1] [2,2,1,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([2,1,1],-1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_14_14,by simp⟩
theorem rc12_63_58 : directRimChar [1,1,1,1,1,1] [2,2,1,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1],-1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_15_14,by simp⟩
end
end KiwiLean.S0047
