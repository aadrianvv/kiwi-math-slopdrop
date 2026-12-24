import KiwiLean.S0047.DirectRimNode
import KiwiLean.S0047.FiniteDag12Nodes010
import KiwiLean.S0047.FiniteDag12Nodes011
namespace KiwiLean.S0047
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem rc12_544_1022 : directRimChar [6,4] [2,1,1,1,1,1,1,1,1] = (34:ℤ) := by
  refine directRimNode (by decide) [([4,4],14),([6,2],20)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_136_255,rc12_160_255,by simp⟩
theorem rc12_576_1022 : directRimChar [7,3] [2,1,1,1,1,1,1,1,1] = (35:ℤ) := by
  refine directRimNode (by decide) [([5,3],28),([7,1],7)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_144_255,rc12_192_255,by simp⟩
theorem rc12_584_1022 : directRimChar [4,3,3] [2,1,1,1,1,1,1,1,1] = (14:ℤ) := by
  refine directRimNode (by decide) [([4,2,2],56),([4,3,1],70)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_168_255,rc12_200_255,by simp⟩
theorem rc12_640_1022 : directRimChar [8,2] [2,1,1,1,1,1,1,1,1] = (21:ℤ) := by
  refine directRimNode (by decide) [([6,2],20),([8],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_160_255,rc12_128_255,by simp⟩
theorem rc12_648_1022 : directRimChar [4,4,2] [2,1,1,1,1,1,1,1,1] = (28:ℤ) := by
  refine directRimNode (by decide) [([3,3,2],42),([4,2,2],56),([4,4],14)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_164_255,rc12_168_255,rc12_136_255,by simp⟩
theorem rc12_656_1022 : directRimChar [5,3,2] [2,1,1,1,1,1,1,1,1] = (70:ℤ) := by
  refine directRimNode (by decide) [([3,3,2],42),([5,3],28)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_164_255,rc12_144_255,by simp⟩
theorem rc12_672_1022 : directRimChar [6,2,2] [2,1,1,1,1,1,1,1,1] = (55:ℤ) := by
  refine directRimNode (by decide) [([4,2,2],56),([6,1,1],21),([6,2],20)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_168_255,rc12_224_255,rc12_160_255,by simp⟩
theorem rc12_676_1022 : directRimChar [3,3,2,2] [2,1,1,1,1,1,1,1,1] = (-28:ℤ) := by
  refine directRimNode (by decide) [([2,2,2,2],14),([3,3,1,1],56),([3,3,2],42)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_170_255,rc12_228_255,rc12_164_255,by simp⟩
theorem rc12_682_1022 : directRimChar [2,2,2,2,2] [2,1,1,1,1,1,1,1,1] = (-14:ℤ) := by
  refine directRimNode (by decide) [([2,2,2,1,1],28),([2,2,2,2],14)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_234_255,rc12_170_255,by simp⟩
theorem rc12_768_1022 : directRimChar [9,1] [2,1,1,1,1,1,1,1,1] = (7:ℤ) := by
  refine directRimNode (by decide) [([7,1],7)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_192_255,by simp⟩
theorem rc12_804_1022 : directRimChar [3,3,3,1] [2,1,1,1,1,1,1,1,1] = (-14:ℤ) := by
  refine directRimNode (by decide) [([3,2,2,1],70),([3,3,1,1],56)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_212_255,rc12_228_255,by simp⟩
theorem rc12_832_1022 : directRimChar [7,2,1] [2,1,1,1,1,1,1,1,1] = (64:ℤ) := by
  refine directRimNode (by decide) [([5,2,1],64)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_208_255,by simp⟩
end
end KiwiLean.S0047
