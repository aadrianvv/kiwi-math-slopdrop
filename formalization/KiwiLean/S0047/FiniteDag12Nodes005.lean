import KiwiLean.S0047.DirectRimNode
import KiwiLean.S0047.FiniteDag12Nodes001
import KiwiLean.S0047.FiniteDag12Nodes000
namespace KiwiLean.S0047
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem rc12_32_62 : directRimChar [6] [2,1,1,1,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([4],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_8_15,by simp⟩
theorem rc12_36_62 : directRimChar [3,3] [2,1,1,1,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([2,2],2),([3,1],3)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_10_15,rc12_12_15,by simp⟩
theorem rc12_40_62 : directRimChar [4,2] [2,1,1,1,1] = (3:ℤ) := by
  refine directRimNode (by decide) [([2,2],2),([4],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_10_15,rc12_8_15,by simp⟩
theorem rc12_42_62 : directRimChar [2,2,2] [2,1,1,1,1] = (-1:ℤ) := by
  refine directRimNode (by decide) [([2,1,1],3),([2,2],2)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_14_15,rc12_10_15,by simp⟩
theorem rc12_48_32 : directRimChar [5,1] [6] = (-1:ℤ) := by
  refine directRimNode (by decide) [([],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_0_0,by simp⟩
theorem rc12_48_48 : directRimChar [5,1] [5,1] = (0:ℤ) := by
  refine directRimNode (by decide) [] _ (by decide) ?_
  simp
theorem rc12_48_56 : directRimChar [5,1] [4,1,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([1,1],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_3_3,by simp⟩
theorem rc12_48_60 : directRimChar [5,1] [3,1,1,1] = (2:ℤ) := by
  refine directRimNode (by decide) [([2,1],2)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_6_7,by simp⟩
theorem rc12_48_62 : directRimChar [5,1] [2,1,1,1,1] = (3:ℤ) := by
  refine directRimNode (by decide) [([3,1],3)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_12_15,by simp⟩
theorem rc12_52_62 : directRimChar [3,2,1] [2,1,1,1,1] = (0:ℤ) := by
  refine directRimNode (by decide) [] _ (by decide) ?_
  simp
theorem rc12_56_62 : directRimChar [4,1,1] [2,1,1,1,1] = (2:ℤ) := by
  refine directRimNode (by decide) [([2,1,1],3),([4],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_14_15,rc12_8_15,by simp⟩
theorem rc12_58_62 : directRimChar [2,2,1,1] [2,1,1,1,1] = (-3:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1],1),([2,2],2)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_15_15,rc12_10_15,by simp⟩
end
end KiwiLean.S0047
