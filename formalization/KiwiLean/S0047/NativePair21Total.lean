import KiwiLean.S0047.NativePair21MemoCorrect
import KiwiLean.S0047.NativePair21Block0
import KiwiLean.S0047.NativePair21MemoBlock1
import KiwiLean.S0047.NativePair21MemoBlock2
import KiwiLean.S0047.NativePair21Block3
import KiwiLean.S0047.NativePair21Block4
import KiwiLean.S0047.NativePair21Block5
import KiwiLean.S0047.NativePair21MemoBlock6
import KiwiLean.S0047.NativePair21MemoBlock7
import KiwiLean.S0047.NativePair21MemoBlock8
import KiwiLean.S0047.NativePair21Block9
import KiwiLean.S0047.NativePair21Block10
import KiwiLean.S0047.NativePair21Block11
import KiwiLean.S0047.NativePair21Block12
import KiwiLean.S0047.NativePair21Block13
import KiwiLean.S0047.NativePair21Block14
import KiwiLean.S0047.NativePair21Block15
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem native_full_pair : ((NativeWeights.quickPartitionRows 21 21).map (portableTwoSigns 21 u v)).sum =
    (195473944748960317440000,197006673014111600640000) := by
  have E : NativeWeights.quickPartitionRows 21 21 = rows0++rows1++rows2++rows3++rows4++rows5++rows6++rows7++rows8++rows9++rows10++rows11++rows12++rows13++rows14++rows15 := by decide +kernel
  have p1 := mpair1; rw [memo_two_signs_eq] at p1
  have p2 := mpair2; rw [memo_two_signs_eq] at p2
  have p6 := mpair6; rw [memo_two_signs_eq] at p6
  have p7 := mpair7; rw [memo_two_signs_eq] at p7
  have p8 := mpair8; rw [memo_two_signs_eq] at p8
  rw [E]
  simp only [List.map_append,List.sum_append,pair0,p1,p2,pair3,pair4,pair5,p6,p7,p8,pair9,pair10,pair11,pair12,pair13,pair14,pair15]
  decide +kernel

#print axioms native_full_pair
end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
