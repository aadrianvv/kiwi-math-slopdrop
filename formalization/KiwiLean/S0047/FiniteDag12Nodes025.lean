import KiwiLean.S0047.DirectRimNode
import KiwiLean.S0047.FiniteDag12Nodes011
import KiwiLean.S0047.FiniteDag12Nodes010
namespace KiwiLean.S0047
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem rc12_896_1022 : directRimChar [8,1,1] [2,1,1,1,1,1,1,1,1] = (20:ℤ) := by
  refine directRimNode (by decide) [([6,1,1],21),([8],1)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_224_255,rc12_128_255,by simp⟩
theorem rc12_932_1022 : directRimChar [3,3,2,1,1] [2,1,1,1,1,1,1,1,1] = (-70:ℤ) := by
  refine directRimNode (by decide) [([2,2,2,1,1],28),([3,3,2],42)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_234_255,rc12_164_255,by simp⟩
theorem rc12_938_1022 : directRimChar [2,2,2,2,1,1] [2,1,1,1,1,1,1,1,1] = (-34:ℤ) := by
  refine directRimNode (by decide) [([2,2,1,1,1,1],20),([2,2,2,2],14)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_250_255,rc12_170_255,by simp⟩
theorem rc12_960_1022 : directRimChar [7,1,1,1] [2,1,1,1,1,1,1,1,1] = (28:ℤ) := by
  refine directRimNode (by decide) [([5,1,1,1],35),([7,1],7)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_240_255,rc12_192_255,by simp⟩
theorem rc12_992_1022 : directRimChar [6,1,1,1,1] [2,1,1,1,1,1,1,1,1] = (14:ℤ) := by
  refine directRimNode (by decide) [([4,1,1,1,1],35),([6,1,1],21)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_248_255,rc12_224_255,by simp⟩
theorem rc12_996_1022 : directRimChar [3,3,1,1,1,1] [2,1,1,1,1,1,1,1,1] = (-55:ℤ) := by
  refine directRimNode (by decide) [([2,2,1,1,1,1],20),([3,1,1,1,1,1],21),([3,3,1,1],56)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_250_255,rc12_252_255,rc12_228_255,by simp⟩
theorem rc12_1002_1022 : directRimChar [2,2,2,1,1,1,1] [2,1,1,1,1,1,1,1,1] = (-35:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1,1,1],7),([2,2,2,1,1],28)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_254_255,rc12_234_255,by simp⟩
theorem rc12_1008_1022 : directRimChar [5,1,1,1,1,1] [2,1,1,1,1,1,1,1,1] = (-14:ℤ) := by
  refine directRimNode (by decide) [([3,1,1,1,1,1],21),([5,1,1,1],35)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_252_255,rc12_240_255,by simp⟩
theorem rc12_1012_1022 : directRimChar [3,2,1,1,1,1,1] [2,1,1,1,1,1,1,1,1] = (-64:ℤ) := by
  refine directRimNode (by decide) [([3,2,1,1,1],64)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_244_255,by simp⟩
theorem rc12_1016_1022 : directRimChar [4,1,1,1,1,1,1] [2,1,1,1,1,1,1,1,1] = (-28:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1,1,1],7),([4,1,1,1,1],35)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_254_255,rc12_248_255,by simp⟩
theorem rc12_1018_1022 : directRimChar [2,2,1,1,1,1,1,1] [2,1,1,1,1,1,1,1,1] = (-21:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1,1,1,1,1],1),([2,2,1,1,1,1],20)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_255_255,rc12_250_255,by simp⟩
theorem rc12_1020_1022 : directRimChar [3,1,1,1,1,1,1,1] [2,1,1,1,1,1,1,1,1] = (-20:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1,1,1,1,1],1),([3,1,1,1,1,1],21)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_255_255,rc12_252_255,by simp⟩
end
end KiwiLean.S0047
