import KiwiLean.S0047.NativePair21Block12Part0
import KiwiLean.S0047.NativePair21Block12Part1
import KiwiLean.S0047.NativePair21Block12Part2
import KiwiLean.S0047.NativePair21Block12Part3
import KiwiLean.S0047.NativePair21Block12Part4
import KiwiLean.S0047.NativePair21Block12Part5
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem pair12 : (rows12.map (portableTwoSigns 21 u v)).sum = (-395539181071017984000, -420341265432152064000) := by
  have E : rows12 = rows12part0++rows12part1++rows12part2++rows12part3++rows12part4++rows12part5 := by decide +kernel
  rw [E]
  simp only [List.map_append,List.sum_append,pair12part0,pair12part1,pair12part2,pair12part3,pair12part4,pair12part5]
  decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
