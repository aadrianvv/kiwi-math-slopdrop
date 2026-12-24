import KiwiLean.S0047.DirectRimNode
import KiwiLean.S0047.FiniteDag12Nodes019
import KiwiLean.S0047.FiniteDag12Nodes020
namespace KiwiLean.S0047
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem rc12_1016_938 : directRimChar [4,1,1,1,1,1,1] [2,2,2,2,1,1] = (-4:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1,1,1],-1),([4,1,1,1,1],3)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_254_234,rc12_248_234,by simp⟩
theorem rc12_1018_938 : directRimChar [2,2,1,1,1,1,1,1] [2,2,2,2,1,1] = (3:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1,1,1,1,1],-1),([2,2,1,1,1,1],-2)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_255_234,rc12_250_234,by simp⟩
theorem rc12_1020_938 : directRimChar [3,1,1,1,1,1,1,1] [2,2,2,2,1,1] = (-4:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1,1,1,1,1],-1),([3,1,1,1,1,1],3)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_255_234,rc12_252_234,by simp⟩
theorem rc12_1022_938 : directRimChar [2,1,1,1,1,1,1,1,1] [2,2,2,2,1,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1,1,1],-1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_254_234,by simp⟩
theorem rc12_1023_938 : directRimChar [1,1,1,1,1,1,1,1,1,1] [2,2,2,2,1,1] = (1:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1,1,1,1,1],-1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_255_234,by simp⟩
theorem rc12_512_682 : directRimChar [10] [2,2,2,2,2] = (1:ℤ) := by
  refine directRimNode (by decide) [([8],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_128_170,by simp⟩
theorem rc12_528_682 : directRimChar [5,5] [2,2,2,2,2] = (-10:ℤ) := by
  refine directRimNode (by decide) [([4,4],6),([5,3],-4)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_136_170,rc12_144_170,by simp⟩
theorem rc12_544_682 : directRimChar [6,4] [2,2,2,2,2] = (10:ℤ) := by
  refine directRimNode (by decide) [([4,4],6),([6,2],4)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_136_170,rc12_160_170,by simp⟩
theorem rc12_576_682 : directRimChar [7,3] [2,2,2,2,2] = (-5:ℤ) := by
  refine directRimNode (by decide) [([5,3],-4),([7,1],-1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_144_170,rc12_192_170,by simp⟩
theorem rc12_640_682 : directRimChar [8,2] [2,2,2,2,2] = (5:ℤ) := by
  refine directRimNode (by decide) [([6,2],4),([8],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_160_170,rc12_128_170,by simp⟩
theorem rc12_656_682 : directRimChar [5,3,2] [2,2,2,2,2] = (-10:ℤ) := by
  refine directRimNode (by decide) [([3,3,2],-6),([5,3],-4)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_164_170,rc12_144_170,by simp⟩
theorem rc12_682_682 : directRimChar [2,2,2,2,2] [2,2,2,2,2] = (10:ℤ) := by
  refine directRimNode (by decide) [([2,2,2,1,1],-4),([2,2,2,2],6)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_234_170,rc12_170_170,by simp⟩
end
end KiwiLean.S0047
