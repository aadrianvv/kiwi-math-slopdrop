import KiwiLean.S0047.DirectRimNode
import KiwiLean.S0047.FiniteDag12Nodes011
import KiwiLean.S0047.FiniteDag12Nodes012
import KiwiLean.S0047.FiniteDag12Nodes013
namespace KiwiLean.S0047
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem rc12_1022_1022 : directRimChar [2,1,1,1,1,1,1,1,1] [2,1,1,1,1,1,1,1,1] = (-7:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1,1,1],7)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_254_255,by simp⟩
theorem rc12_1023_1022 : directRimChar [1,1,1,1,1,1,1,1,1,1] [2,1,1,1,1,1,1,1,1] = (-1:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1,1,1,1,1],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_255_255,by simp⟩
theorem rc12_512_1018 : directRimChar [10] [2,2,1,1,1,1,1,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([8],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_128_254,by simp⟩
theorem rc12_528_1018 : directRimChar [5,5] [2,2,1,1,1,1,1,1] = (6:ℤ) := by
  refine directRimNode (by decide) [([4,4],4),([5,3],10)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_136_254,rc12_144_254,by simp⟩
theorem rc12_544_1018 : directRimChar [6,4] [2,2,1,1,1,1,1,1] = (14:ℤ) := by
  refine directRimNode (by decide) [([4,4],4),([6,2],10)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_136_254,rc12_160_254,by simp⟩
theorem rc12_576_1018 : directRimChar [7,3] [2,2,1,1,1,1,1,1] = (15:ℤ) := by
  refine directRimNode (by decide) [([5,3],10),([7,1],5)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_144_254,rc12_192_254,by simp⟩
theorem rc12_584_1018 : directRimChar [4,3,3] [2,2,1,1,1,1,1,1] = (6:ℤ) := by
  refine directRimNode (by decide) [([4,2,2],4),([4,3,1],10)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_168_254,rc12_200_254,by simp⟩
theorem rc12_640_1018 : directRimChar [8,2] [2,2,1,1,1,1,1,1] = (11:ℤ) := by
  refine directRimNode (by decide) [([6,2],10),([8],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_160_254,rc12_128_254,by simp⟩
theorem rc12_648_1018 : directRimChar [4,4,2] [2,2,1,1,1,1,1,1] = (8:ℤ) := by
  refine directRimNode (by decide) [([3,3,2],0),([4,2,2],4),([4,4],4)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_164_254,rc12_168_254,rc12_136_254,by simp⟩
theorem rc12_656_1018 : directRimChar [5,3,2] [2,2,1,1,1,1,1,1] = (10:ℤ) := by
  refine directRimNode (by decide) [([3,3,2],0),([5,3],10)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_164_254,rc12_144_254,by simp⟩
theorem rc12_676_1018 : directRimChar [3,3,2,2] [2,2,1,1,1,1,1,1] = (8:ℤ) := by
  refine directRimNode (by decide) [([2,2,2,2],-4),([3,3,1,1],-4),([3,3,2],0)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_170_254,rc12_228_254,rc12_164_254,by simp⟩
theorem rc12_682_1018 : directRimChar [2,2,2,2,2] [2,2,1,1,1,1,1,1] = (6:ℤ) := by
  refine directRimNode (by decide) [([2,2,2,1,1],-10),([2,2,2,2],-4)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_234_254,rc12_170_254,by simp⟩
end
end KiwiLean.S0047
