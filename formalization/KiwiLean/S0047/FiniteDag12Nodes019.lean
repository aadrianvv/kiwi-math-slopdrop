import KiwiLean.S0047.DirectRimNode
import KiwiLean.S0047.FiniteDag12Nodes007
import KiwiLean.S0047.FiniteDag12Nodes002
import KiwiLean.S0047.FiniteDag12Nodes003
import KiwiLean.S0047.FiniteDag12Nodes008
namespace KiwiLean.S0047
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem rc12_248_234 : directRimChar [4,1,1,1,1] [2,2,2,1,1] = (3:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1],1),([4,1,1],-2)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_62_58,rc12_56_58,by simp⟩
theorem rc12_250_234 : directRimChar [2,2,1,1,1,1] [2,2,2,1,1] = (-2:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1,1,1],1),([2,2,1,1],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_63_58,rc12_58_58,by simp⟩
theorem rc12_252_234 : directRimChar [3,1,1,1,1,1] [2,2,2,1,1] = (3:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1,1,1],1),([3,1,1,1],-2)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_63_58,rc12_60_58,by simp⟩
theorem rc12_254_168 : directRimChar [2,1,1,1,1,1,1] [4,2,2] = (1:ℤ) := by
  refine directRimNode (by decide) [([2,1,1],-1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_14_10,by simp⟩
theorem rc12_254_212 : directRimChar [2,1,1,1,1,1,1] [3,2,2,1] = (0:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1],0)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_30_26,by simp⟩
theorem rc12_254_234 : directRimChar [2,1,1,1,1,1,1] [2,2,2,1,1] = (-1:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_62_58,by simp⟩
theorem rc12_255_234 : directRimChar [1,1,1,1,1,1,1,1] [2,2,2,1,1] = (-1:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1,1,1],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_63_58,by simp⟩
theorem rc12_128_170 : directRimChar [8] [2,2,2,2] = (1:ℤ) := by
  refine directRimNode (by decide) [([6],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_32_42,by simp⟩
theorem rc12_136_170 : directRimChar [4,4] [2,2,2,2] = (6:ℤ) := by
  refine directRimNode (by decide) [([3,3],-3),([4,2],3)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_36_42,rc12_40_42,by simp⟩
theorem rc12_144_170 : directRimChar [5,3] [2,2,2,2] = (-4:ℤ) := by
  refine directRimNode (by decide) [([3,3],-3),([5,1],-1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_36_42,rc12_48_42,by simp⟩
theorem rc12_160_170 : directRimChar [6,2] [2,2,2,2] = (4:ℤ) := by
  refine directRimNode (by decide) [([4,2],3),([6],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_40_42,rc12_32_42,by simp⟩
theorem rc12_164_170 : directRimChar [3,3,2] [2,2,2,2] = (-6:ℤ) := by
  refine directRimNode (by decide) [([2,2,2],3),([3,3],-3)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_42_42,rc12_36_42,by simp⟩
end
end KiwiLean.S0047
