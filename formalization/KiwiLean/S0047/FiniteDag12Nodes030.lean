import KiwiLean.S0047.DirectRimNode
import KiwiLean.S0047.FiniteDag12Nodes016
import KiwiLean.S0047.FiniteDag12Nodes015
import KiwiLean.S0047.FiniteDag12Nodes017
namespace KiwiLean.S0047
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem rc12_996_1002 : directRimChar [3,3,1,1,1,1] [2,2,2,1,1,1,1] = (-3:ℤ) := by
  refine directRimNode (by decide) [([2,2,1,1,1,1],4),([3,1,1,1,1,1],1),([3,3,1,1],0)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_250_250,rc12_252_250,rc12_228_250,by simp⟩
theorem rc12_1002_1002 : directRimChar [2,2,2,1,1,1,1] [2,2,2,1,1,1,1] = (-7:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1,1,1],3),([2,2,2,1,1],4)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_254_250,rc12_234_250,by simp⟩
theorem rc12_1008_1002 : directRimChar [5,1,1,1,1,1] [2,2,2,1,1,1,1] = (6:ℤ) := by
  refine directRimNode (by decide) [([3,1,1,1,1,1],1),([5,1,1,1],-5)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_252_250,rc12_240_250,by simp⟩
theorem rc12_1012_1002 : directRimChar [3,2,1,1,1,1,1] [2,2,2,1,1,1,1] = (0:ℤ) := by
  refine directRimNode (by decide) [([3,2,1,1,1],0)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_244_250,by simp⟩
theorem rc12_1016_1002 : directRimChar [4,1,1,1,1,1,1] [2,2,2,1,1,1,1] = (8:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1,1,1],3),([4,1,1,1,1],-5)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_254_250,rc12_248_250,by simp⟩
theorem rc12_1018_1002 : directRimChar [2,2,1,1,1,1,1,1] [2,2,2,1,1,1,1] = (-5:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1,1,1,1,1],1),([2,2,1,1,1,1],4)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_255_250,rc12_250_250,by simp⟩
theorem rc12_1020_1002 : directRimChar [3,1,1,1,1,1,1,1] [2,2,2,1,1,1,1] = (0:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1,1,1,1,1],1),([3,1,1,1,1,1],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_255_250,rc12_252_250,by simp⟩
theorem rc12_1022_1002 : directRimChar [2,1,1,1,1,1,1,1,1] [2,2,2,1,1,1,1] = (-3:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1,1,1],3)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_254_250,by simp⟩
theorem rc12_1023_1002 : directRimChar [1,1,1,1,1,1,1,1,1,1] [2,2,2,1,1,1,1] = (-1:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1,1,1,1,1],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_255_250,by simp⟩
theorem rc12_512_938 : directRimChar [10] [2,2,2,2,1,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([8],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_128_234,by simp⟩
theorem rc12_528_938 : directRimChar [5,5] [2,2,2,2,1,1] = (2:ℤ) := by
  refine directRimNode (by decide) [([4,4],0),([5,3],2)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_136_234,rc12_144_234,by simp⟩
theorem rc12_544_938 : directRimChar [6,4] [2,2,2,2,1,1] = (2:ℤ) := by
  refine directRimNode (by decide) [([4,4],0),([6,2],2)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_136_234,rc12_160_234,by simp⟩
end
end KiwiLean.S0047
