import KiwiLean.S0047.DirectRimNode
import KiwiLean.S0047.FiniteDag12Nodes003
import KiwiLean.S0047.FiniteDag12Nodes006
import KiwiLean.S0047.FiniteDag12Nodes005
import KiwiLean.S0047.FiniteDag12Nodes001
import KiwiLean.S0047.FiniteDag12Nodes002
namespace KiwiLean.S0047
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem rc12_234_244 : directRimChar [2,2,2,1,1] [3,2,1,1,1] = (-1:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1,1],-1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_31_30,by simp⟩
theorem rc12_234_250 : directRimChar [2,2,2,1,1] [2,2,1,1,1,1] = (4:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1],-3),([2,2,2],-1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_62_62,rc12_42_62,by simp⟩
theorem rc12_240_250 : directRimChar [5,1,1,1] [2,2,1,1,1,1] = (-5:ℤ) := by
  refine directRimNode (by decide) [([3,1,1,1],-2),([5,1],3)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_60_62,rc12_48_62,by simp⟩
theorem rc12_244_250 : directRimChar [3,2,1,1,1] [2,2,1,1,1,1] = (0:ℤ) := by
  refine directRimNode (by decide) [([3,2,1],0)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_52_62,by simp⟩
theorem rc12_248_250 : directRimChar [4,1,1,1,1] [2,2,1,1,1,1] = (-5:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1],-3),([4,1,1],2)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_62_62,rc12_56_62,by simp⟩
theorem rc12_250_250 : directRimChar [2,2,1,1,1,1] [2,2,1,1,1,1] = (4:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1,1,1],-1),([2,2,1,1],-3)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_63_62,rc12_58_62,by simp⟩
theorem rc12_252_250 : directRimChar [3,1,1,1,1,1] [2,2,1,1,1,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1,1,1],-1),([3,1,1,1],-2)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_63_62,rc12_60_62,by simp⟩
theorem rc12_254_136 : directRimChar [2,1,1,1,1,1,1] [4,4] = (-1:ℤ) := by
  refine directRimNode (by decide) [([2,1,1],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_14_8,by simp⟩
theorem rc12_254_200 : directRimChar [2,1,1,1,1,1,1] [4,3,1] = (0:ℤ) := by
  refine directRimNode (by decide) [([2,1,1],0)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_14_12,by simp⟩
theorem rc12_254_232 : directRimChar [2,1,1,1,1,1,1] [4,2,1,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([2,1,1],-1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_14_14,by simp⟩
theorem rc12_254_244 : directRimChar [2,1,1,1,1,1,1] [3,2,1,1,1] = (-2:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1],-2)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_30_30,by simp⟩
theorem rc12_254_250 : directRimChar [2,1,1,1,1,1,1] [2,2,1,1,1,1] = (3:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1],-3)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_62_62,by simp⟩
end
end KiwiLean.S0047
