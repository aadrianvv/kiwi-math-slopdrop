import KiwiLean.S0047.DirectRimNode
import KiwiLean.S0047.FiniteDag12Nodes020
import KiwiLean.S0047.FiniteDag12Nodes019
namespace KiwiLean.S0047
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem rc12_768_682 : directRimChar [9,1] [2,2,2,2,2] = (-1:ℤ) := by
  refine directRimNode (by decide) [([7,1],-1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_192_170,by simp⟩
theorem rc12_896_682 : directRimChar [8,1,1] [2,2,2,2,2] = (-4:ℤ) := by
  refine directRimNode (by decide) [([6,1,1],-3),([8],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_224_170,rc12_128_170,by simp⟩
theorem rc12_932_682 : directRimChar [3,3,2,1,1] [2,2,2,2,2] = (10:ℤ) := by
  refine directRimNode (by decide) [([2,2,2,1,1],-4),([3,3,2],-6)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_234_170,rc12_164_170,by simp⟩
theorem rc12_938_682 : directRimChar [2,2,2,2,1,1] [2,2,2,2,2] = (-10:ℤ) := by
  refine directRimNode (by decide) [([2,2,1,1,1,1],4),([2,2,2,2],6)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_250_170,rc12_170_170,by simp⟩
theorem rc12_960_682 : directRimChar [7,1,1,1] [2,2,2,2,2] = (4:ℤ) := by
  refine directRimNode (by decide) [([5,1,1,1],3),([7,1],-1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_240_170,rc12_192_170,by simp⟩
theorem rc12_1002_682 : directRimChar [2,2,2,1,1,1,1] [2,2,2,2,2] = (5:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1,1,1],-1),([2,2,2,1,1],-4)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_254_170,rc12_234_170,by simp⟩
theorem rc12_1008_682 : directRimChar [5,1,1,1,1,1] [2,2,2,2,2] = (-6:ℤ) := by
  refine directRimNode (by decide) [([3,1,1,1,1,1],-3),([5,1,1,1],3)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_252_170,rc12_240_170,by simp⟩
theorem rc12_1016_682 : directRimChar [4,1,1,1,1,1,1] [2,2,2,2,2] = (-4:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1,1,1],-1),([4,1,1,1,1],3)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_254_170,rc12_248_170,by simp⟩
theorem rc12_1018_682 : directRimChar [2,2,1,1,1,1,1,1] [2,2,2,2,2] = (-5:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1,1,1,1,1],1),([2,2,1,1,1,1],4)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_255_170,rc12_250_170,by simp⟩
theorem rc12_1020_682 : directRimChar [3,1,1,1,1,1,1,1] [2,2,2,2,2] = (4:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1,1,1,1,1],1),([3,1,1,1,1,1],-3)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_255_170,rc12_252_170,by simp⟩
theorem rc12_1022_682 : directRimChar [2,1,1,1,1,1,1,1,1] [2,2,2,2,2] = (1:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1,1,1],-1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_254_170,by simp⟩
theorem rc12_1023_682 : directRimChar [1,1,1,1,1,1,1,1,1,1] [2,2,2,2,2] = (-1:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1,1,1,1,1],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_255_170,by simp⟩
end
end KiwiLean.S0047
