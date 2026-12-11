import KiwiLean.WestDiagonal.WestSmallChunk

namespace KiwiLean.Wave56_7

set_option maxHeartbeats 0
set_option cbv.maxSteps 3000000
set_option maxRecDepth 8192

theorem westSevenChunk1 : westSevenSlice 1 = [0, 6, 132, 329, 133, 6, 0] := by cbv

#print axioms westSevenChunk1
end KiwiLean.Wave56_7
