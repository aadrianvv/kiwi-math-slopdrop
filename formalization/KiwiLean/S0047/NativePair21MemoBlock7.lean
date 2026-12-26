import KiwiLean.S0047.NativePair21MemoBlock7Part0
import KiwiLean.S0047.NativePair21MemoBlock7Part1
import KiwiLean.S0047.NativePair21MemoBlock7Part2
import KiwiLean.S0047.NativePair21MemoBlock7Part3
namespace KiwiLean.S0047.FiniteAtlas26.NativePair21
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem mpair7 : (rows7.map (memoTwoSigns 21 u v)).sum = (-3312891250037346257280, -3806045476360767319680) := by
  have E : rows7 = mrows7part0++mrows7part1++mrows7part2++mrows7part3 := by decide +kernel
  rw [E]
  simp only [List.map_append,List.sum_append,mpair7part0,mpair7part1,mpair7part2,mpair7part3]
  decide +kernel

end
end KiwiLean.S0047.FiniteAtlas26.NativePair21
