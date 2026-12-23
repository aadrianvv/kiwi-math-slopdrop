import KiwiLean.S0047.DirectRimNode
import KiwiLean.S0047.FiniteDag12Nodes005
import KiwiLean.S0047.FiniteDag12Nodes006
import KiwiLean.S0047.FiniteDag12Nodes001
import KiwiLean.S0047.FiniteDag12Nodes003
namespace KiwiLean.S0047
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem rc12_168_250 : directRimChar [4,2,2] [2,2,1,1,1,1] = (0:ℤ) := by
  refine directRimNode (by decide) [([2,2,2],-1),([4,1,1],2),([4,2],3)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_42_62,rc12_56_62,rc12_40_62,by simp⟩
theorem rc12_170_250 : directRimChar [2,2,2,2] [2,2,1,1,1,1] = (2:ℤ) := by
  refine directRimNode (by decide) [([2,2,1,1],-3),([2,2,2],-1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_58_62,rc12_42_62,by simp⟩
theorem rc12_192_250 : directRimChar [7,1] [2,2,1,1,1,1] = (3:ℤ) := by
  refine directRimNode (by decide) [([5,1],3)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_48_62,by simp⟩
theorem rc12_200_250 : directRimChar [4,3,1] [2,2,1,1,1,1] = (2:ℤ) := by
  refine directRimNode (by decide) [([4,1,1],2)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_56_62,by simp⟩
theorem rc12_208_250 : directRimChar [5,2,1] [2,2,1,1,1,1] = (0:ℤ) := by
  refine directRimNode (by decide) [([3,2,1],0)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_52_62,by simp⟩
theorem rc12_212_250 : directRimChar [3,2,2,1] [2,2,1,1,1,1] = (2:ℤ) := by
  refine directRimNode (by decide) [([3,1,1,1],-2)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_60_62,by simp⟩
theorem rc12_224_250 : directRimChar [6,1,1] [2,2,1,1,1,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([4,1,1],2),([6],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_56_62,rc12_32_62,by simp⟩
theorem rc12_228_250 : directRimChar [3,3,1,1] [2,2,1,1,1,1] = (0:ℤ) := by
  refine directRimNode (by decide) [([2,2,1,1],-3),([3,1,1,1],-2),([3,3],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_58_62,rc12_60_62,rc12_36_62,by simp⟩
theorem rc12_234_136 : directRimChar [2,2,2,1,1] [4,4] = (0:ℤ) := by
  refine directRimNode (by decide) [([2,2],0)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_10_8,by simp⟩
theorem rc12_234_200 : directRimChar [2,2,2,1,1] [4,3,1] = (-1:ℤ) := by
  refine directRimNode (by decide) [([2,2],-1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_10_12,by simp⟩
theorem rc12_234_228 : directRimChar [2,2,2,1,1] [3,3,1,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1,1],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_31_28,by simp⟩
theorem rc12_234_232 : directRimChar [2,2,2,1,1] [4,2,1,1] = (0:ℤ) := by
  refine directRimNode (by decide) [([2,2],0)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_10_14,by simp⟩
end
end KiwiLean.S0047
