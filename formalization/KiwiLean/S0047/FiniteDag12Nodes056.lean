import KiwiLean.S0047.DirectRimNode
import KiwiLean.S0047.FiniteDag12Nodes030
import KiwiLean.S0047.FiniteDag12Nodes019
import KiwiLean.S0047.FiniteDag12Nodes022
namespace KiwiLean.S0047
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem rc12_4080_4010 : directRimChar [5,1,1,1,1,1,1,1] [2,2,2,2,1,1,1,1] = (-6:ℤ) := by
  refine directRimNode (by decide) [([3,1,1,1,1,1,1,1],0),([5,1,1,1,1,1],6)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_1020_1002,rc12_1008_1002,by simp⟩
theorem rc12_4084_4010 : directRimChar [3,2,1,1,1,1,1,1,1] [2,2,2,2,1,1,1,1] = (0:ℤ) := by
  refine directRimNode (by decide) [([3,2,1,1,1,1,1],0)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_1012_1002,by simp⟩
theorem rc12_4088_4010 : directRimChar [4,1,1,1,1,1,1,1,1] [2,2,2,2,1,1,1,1] = (-11:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1,1,1,1,1],-3),([4,1,1,1,1,1,1],8)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_1022_1002,rc12_1016_1002,by simp⟩
theorem rc12_4090_3752 : directRimChar [2,2,1,1,1,1,1,1,1,1] [4,2,2,2,1,1] = (2:ℤ) := by
  refine directRimNode (by decide) [([2,2,1,1,1,1],-2)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_250_234,by simp⟩
theorem rc12_4090_4010 : directRimChar [2,2,1,1,1,1,1,1,1,1] [2,2,2,2,1,1,1,1] = (6:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1,1,1,1,1,1,1],-1),([2,2,1,1,1,1,1,1],-5)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_1023_1002,rc12_1018_1002,by simp⟩
theorem rc12_4092_3752 : directRimChar [3,1,1,1,1,1,1,1,1,1] [4,2,2,2,1,1] = (-3:ℤ) := by
  refine directRimNode (by decide) [([3,1,1,1,1,1],3)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_252_234,by simp⟩
theorem rc12_4092_4010 : directRimChar [3,1,1,1,1,1,1,1,1,1] [2,2,2,2,1,1,1,1] = (-1:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1,1,1,1,1,1,1],-1),([3,1,1,1,1,1,1,1],0)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_1023_1002,rc12_1020_1002,by simp⟩
theorem rc12_4094_2696 : directRimChar [2,1,1,1,1,1,1,1,1,1,1] [4,4,2,2] = (-1:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1,1,1],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_254_168,by simp⟩
theorem rc12_4094_3400 : directRimChar [2,1,1,1,1,1,1,1,1,1,1] [4,3,2,2,1] = (0:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1,1,1],0)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_254_212,by simp⟩
theorem rc12_4094_3752 : directRimChar [2,1,1,1,1,1,1,1,1,1,1] [4,2,2,2,1,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1,1,1],-1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_254_234,by simp⟩
theorem rc12_4094_3924 : directRimChar [2,1,1,1,1,1,1,1,1,1,1] [3,2,2,2,1,1,1] = (-2:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1,1,1,1],-2)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_510_490,by simp⟩
theorem rc12_4094_4010 : directRimChar [2,1,1,1,1,1,1,1,1,1,1] [2,2,2,2,1,1,1,1] = (3:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1,1,1,1,1],-3)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_1022_1002,by simp⟩
end
end KiwiLean.S0047
