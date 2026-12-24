import KiwiLean.S0047.DirectRimNode
import KiwiLean.S0047.FiniteDag12Nodes008
namespace KiwiLean.S0047
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem rc12_170_170 : directRimChar [2,2,2,2] [2,2,2,2] = (6:ℤ) := by
  refine directRimNode (by decide) [([2,2,1,1],-3),([2,2,2],3)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_58_42,rc12_42_42,by simp⟩
theorem rc12_192_170 : directRimChar [7,1] [2,2,2,2] = (-1:ℤ) := by
  refine directRimNode (by decide) [([5,1],-1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_48_42,by simp⟩
theorem rc12_224_170 : directRimChar [6,1,1] [2,2,2,2] = (-3:ℤ) := by
  refine directRimNode (by decide) [([4,1,1],-2),([6],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_56_42,rc12_32_42,by simp⟩
theorem rc12_234_170 : directRimChar [2,2,2,1,1] [2,2,2,2] = (-4:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1],1),([2,2,2],3)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_62_42,rc12_42_42,by simp⟩
theorem rc12_240_170 : directRimChar [5,1,1,1] [2,2,2,2] = (3:ℤ) := by
  refine directRimNode (by decide) [([3,1,1,1],2),([5,1],-1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_60_42,rc12_48_42,by simp⟩
theorem rc12_248_170 : directRimChar [4,1,1,1,1] [2,2,2,2] = (3:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1],1),([4,1,1],-2)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_62_42,rc12_56_42,by simp⟩
theorem rc12_250_170 : directRimChar [2,2,1,1,1,1] [2,2,2,2] = (4:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1,1,1],-1),([2,2,1,1],-3)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_63_42,rc12_58_42,by simp⟩
theorem rc12_252_170 : directRimChar [3,1,1,1,1,1] [2,2,2,2] = (-3:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1,1,1],-1),([3,1,1,1],2)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_63_42,rc12_60_42,by simp⟩
theorem rc12_254_170 : directRimChar [2,1,1,1,1,1,1] [2,2,2,2] = (-1:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_62_42,by simp⟩
theorem rc12_255_170 : directRimChar [1,1,1,1,1,1,1,1] [2,2,2,2] = (1:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1,1,1],-1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_63_42,by simp⟩
theorem rc12_256_511 : directRimChar [9] [1,1,1,1,1,1,1,1,1] = (1:ℤ) := by
  decide
theorem rc12_272_511 : directRimChar [5,4] [1,1,1,1,1,1,1,1,1] = (42:ℤ) := by
  decide
end
end KiwiLean.S0047
