import KiwiLean.S0047.DirectRimNode
import KiwiLean.S0047.FiniteDag12Nodes011
import KiwiLean.S0047.FiniteDag12Nodes010
import KiwiLean.S0047.FiniteDag12Nodes021
import KiwiLean.S0047.FiniteDag12Nodes023
import KiwiLean.S0047.FiniteDag12Nodes012
import KiwiLean.S0047.FiniteDag12Nodes024
namespace KiwiLean.S0047
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
theorem rc12_3728_4080 : directRimChar [5,3,2,1,1] [5,1,1,1,1,1,1,1] = (0:ℤ) := by
  refine directRimNode (by decide) [] _ (by decide) ?_
  simp
theorem rc12_3728_4088 : directRimChar [5,3,2,1,1] [4,1,1,1,1,1,1,1,1] = (0:ℤ) := by
  refine directRimNode (by decide) [([2,2,2,1,1],28),([5,3],28)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_234_255,rc12_144_255,by simp⟩
theorem rc12_3728_4092 : directRimChar [5,3,2,1,1] [3,1,1,1,1,1,1,1,1,1] = (-70:ℤ) := by
  refine directRimNode (by decide) [([5,1,1,1,1],70)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_496_511,by simp⟩
theorem rc12_3728_4094 : directRimChar [5,3,2,1,1] [2,1,1,1,1,1,1,1,1,1,1] = (0:ℤ) := by
  refine directRimNode (by decide) [([3,3,2,1,1],450),([5,3,2],450)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_932_1023,rc12_656_1023,by simp⟩
theorem rc12_4090_4092 : directRimChar [2,2,1,1,1,1,1,1,1,1] [3,1,1,1,1,1,1,1,1,1] = (27:ℤ) := by
  refine directRimNode (by decide) [([2,2,1,1,1,1,1],27)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_506_511,by simp⟩
theorem rc12_4092_4092 : directRimChar [3,1,1,1,1,1,1,1,1,1] [3,1,1,1,1,1,1,1,1,1] = (28:ℤ) := by
  refine directRimNode (by decide) [([3,1,1,1,1,1,1],28)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_508_511,by simp⟩
theorem rc12_4092_4094 : directRimChar [3,1,1,1,1,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1] = (-35:ℤ) := by
  refine directRimNode (by decide) [([1,1,1,1,1,1,1,1,1,1],1),([3,1,1,1,1,1,1,1],36)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_1023_1023,rc12_1020_1023,by simp⟩
theorem rc12_4094_4092 : directRimChar [2,1,1,1,1,1,1,1,1,1,1] [3,1,1,1,1,1,1,1,1,1] = (8:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1,1,1,1],8)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_510_511,by simp⟩
theorem rc12_4094_4094 : directRimChar [2,1,1,1,1,1,1,1,1,1,1] [2,1,1,1,1,1,1,1,1,1,1] = (-9:ℤ) := by
  refine directRimNode (by decide) [([2,1,1,1,1,1,1,1,1],9)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_1022_1023,by simp⟩
theorem rc12_2080_4072 : directRimChar [6,6] [4,2,1,1,1,1,1,1] = (0:ℤ) := by
  refine directRimNode (by decide) [([5,3],10),([6,2],10)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_144_254,rc12_160_254,by simp⟩
theorem rc12_2080_4090 : directRimChar [6,6] [2,2,1,1,1,1,1,1,1,1] = (20:ℤ) := by
  refine directRimNode (by decide) [([5,5],14),([6,4],34)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_528_1022,rc12_544_1022,by simp⟩
theorem rc12_2112_4090 : directRimChar [7,5] [2,2,1,1,1,1,1,1,1,1] = (49:ℤ) := by
  refine directRimNode (by decide) [([5,5],14),([7,3],35)] _ (by decide) ?_
  simp only [List.forall_mem_cons]
  exact ⟨rc12_528_1022,rc12_576_1022,by simp⟩
end
end KiwiLean.S0047
