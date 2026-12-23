import KiwiLean.S0047.DirectRimNode
import KiwiLean.S0047.FiniteDag12Nodes004
import KiwiLean.S0047.FiniteDag12Nodes001
import KiwiLean.S0047.FiniteDag12Nodes002
namespace KiwiLean.S0047
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem rc12_128_254 : directRimChar [8] [2,1,1,1,1,1,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([6],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_32_63,by simp⟩
theorem rc12_136_254 : directRimChar [4,4] [2,1,1,1,1,1,1] = (4:ℤ) := by
  refine directRimNode (by decide) [([3,3],5),([4,2],9)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_36_63,rc12_40_63,by simp⟩
theorem rc12_144_248 : directRimChar [5,3] [4,1,1,1,1] = (-2:ℤ) := by
  refine directRimNode (by decide) [([2,2],2)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_10_15,by simp⟩
theorem rc12_144_252 : directRimChar [5,3] [3,1,1,1,1,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([5],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_16_31,by simp⟩
theorem rc12_144_254 : directRimChar [5,3] [2,1,1,1,1,1,1] = (10:ℤ) := by
  refine directRimNode (by decide) [([3,3],5),([5,1],5)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_36_63,rc12_48_63,by simp⟩
theorem rc12_160_254 : directRimChar [6,2] [2,1,1,1,1,1,1] = (10:ℤ) := by
  refine directRimNode (by decide) [([4,2],9),([6],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_40_63,rc12_32_63,by simp⟩
theorem rc12_164_254 : directRimChar [3,3,2] [2,1,1,1,1,1,1] = (0:ℤ) := by
  refine directRimNode (by decide) [([2,2,2],5),([3,3],5)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_42_63,rc12_36_63,by simp⟩
theorem rc12_168_254 : directRimChar [4,2,2] [2,1,1,1,1,1,1] = (4:ℤ) := by
  refine directRimNode (by decide) [([2,2,2],5),([4,1,1],10),([4,2],9)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_42_63,rc12_56_63,rc12_40_63,by simp⟩
theorem rc12_170_254 : directRimChar [2,2,2,2] [2,1,1,1,1,1,1] = (-4:ℤ) := by
  refine directRimNode (by decide) [([2,2,1,1],9),([2,2,2],5)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_58_63,rc12_42_63,by simp⟩
theorem rc12_192_254 : directRimChar [7,1] [2,1,1,1,1,1,1] = (5:ℤ) := by
  refine directRimNode (by decide) [([5,1],5)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_48_63,by simp⟩
theorem rc12_200_254 : directRimChar [4,3,1] [2,1,1,1,1,1,1] = (10:ℤ) := by
  refine directRimNode (by decide) [([4,1,1],10)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_56_63,by simp⟩
theorem rc12_208_254 : directRimChar [5,2,1] [2,1,1,1,1,1,1] = (16:ℤ) := by
  refine directRimNode (by decide) [([3,2,1],16)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_52_63,by simp⟩
end
end KiwiLean.S0047
