import KiwiLean.S0047.DirectRimNode
import KiwiLean.S0047.FiniteDag12Nodes001
import KiwiLean.S0047.FiniteDag12Nodes000
import KiwiLean.S0047.FiniteDag12Nodes002
namespace KiwiLean.S0047
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem rc12_60_62 : directRimChar [3,1,1,1] [2,1,1,1,1] = (-2:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1],1),([3,1],3)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_15_15,rc12_12_15,by simp⟩
theorem rc12_62_32 : directRimChar [2,1,1,1,1] [6] = (1:ℤ) := by
  refine directRimNode (by decide) [([],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_0_0,by simp⟩
theorem rc12_62_48 : directRimChar [2,1,1,1,1] [5,1] = (0:ℤ) := by
  refine directRimNode (by decide) [] _ (by decide) ?_
  simp
theorem rc12_62_56 : directRimChar [2,1,1,1,1] [4,1,1] = (-1:ℤ) := by
  refine directRimNode (by decide) [([2],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_2_3,by simp⟩
theorem rc12_62_60 : directRimChar [2,1,1,1,1] [3,1,1,1] = (2:ℤ) := by
  refine directRimNode (by decide) [([2,1],2)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_6_7,by simp⟩
theorem rc12_62_62 : directRimChar [2,1,1,1,1] [2,1,1,1,1] = (-3:ℤ) := by
  refine directRimNode (by decide) [([2,1,1],3)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_14_15,by simp⟩
theorem rc12_63_62 : directRimChar [1,1,1,1,1,1] [2,1,1,1,1] = (-1:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_15_15,by simp⟩
theorem rc12_32_58 : directRimChar [6] [2,2,1,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([4],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_8_14,by simp⟩
theorem rc12_36_58 : directRimChar [3,3] [2,2,1,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([2,2],0),([3,1],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_10_14,rc12_12_14,by simp⟩
theorem rc12_40_58 : directRimChar [4,2] [2,2,1,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([2,2],0),([4],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_10_14,rc12_8_14,by simp⟩
theorem rc12_42_58 : directRimChar [2,2,2] [2,2,1,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([2,1,1],-1),([2,2],0)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_14_14,rc12_10_14,by simp⟩
theorem rc12_48_36 : directRimChar [5,1] [3,3] = (-1:ℤ) := by
  refine directRimNode (by decide) [([2,1],-1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_6_4,by simp⟩
end
end KiwiLean.S0047
