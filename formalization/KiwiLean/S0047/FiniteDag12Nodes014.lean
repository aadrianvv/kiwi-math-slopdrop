import KiwiLean.S0047.DirectRimNode
import KiwiLean.S0047.FiniteDag12Nodes004
import KiwiLean.S0047.FiniteDag12Nodes005
import KiwiLean.S0047.FiniteDag12Nodes001
import KiwiLean.S0047.FiniteDag12Nodes003
namespace KiwiLean.S0047
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem rc12_254_254 : directRimChar [2,1,1,1,1,1,1] [2,1,1,1,1,1,1] = (-5:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1],5)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_62_63,by simp⟩
theorem rc12_255_254 : directRimChar [1,1,1,1,1,1,1,1] [2,1,1,1,1,1,1] = (-1:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1,1,1],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_63_63,by simp⟩
theorem rc12_128_250 : directRimChar [8] [2,2,1,1,1,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([6],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_32_62,by simp⟩
theorem rc12_136_250 : directRimChar [4,4] [2,2,1,1,1,1] = (2:ℤ) := by
  refine directRimNode (by decide) [([3,3],1),([4,2],3)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_36_62,rc12_40_62,by simp⟩
theorem rc12_144_136 : directRimChar [5,3] [4,4] = (0:ℤ) := by
  refine directRimNode (by decide) [([2,2],0)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_10_8,by simp⟩
theorem rc12_144_200 : directRimChar [5,3] [4,3,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([2,2],-1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_10_12,by simp⟩
theorem rc12_144_228 : directRimChar [5,3] [3,3,1,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([5],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_16_28,by simp⟩
theorem rc12_144_232 : directRimChar [5,3] [4,2,1,1] = (0:ℤ) := by
  refine directRimNode (by decide) [([2,2],0)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_10_14,by simp⟩
theorem rc12_144_244 : directRimChar [5,3] [3,2,1,1,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([5],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_16_30,by simp⟩
theorem rc12_144_250 : directRimChar [5,3] [2,2,1,1,1,1] = (4:ℤ) := by
  refine directRimNode (by decide) [([3,3],1),([5,1],3)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_36_62,rc12_48_62,by simp⟩
theorem rc12_160_250 : directRimChar [6,2] [2,2,1,1,1,1] = (4:ℤ) := by
  refine directRimNode (by decide) [([4,2],3),([6],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_40_62,rc12_32_62,by simp⟩
theorem rc12_164_250 : directRimChar [3,3,2] [2,2,1,1,1,1] = (2:ℤ) := by
  refine directRimNode (by decide) [([2,2,2],-1),([3,3],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_42_62,rc12_36_62,by simp⟩
end
end KiwiLean.S0047
