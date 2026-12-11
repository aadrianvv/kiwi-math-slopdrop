import KiwiLean.WestDiagonal.WestSmallChunk

namespace KiwiLean.Wave56_7

set_option maxHeartbeats 0
set_option cbv.maxSteps 3000000
set_option maxRecDepth 8192

theorem westSevenChunk0 : westSevenSlice 0 = [1, 50, 252, 252, 50, 1, 0] := by cbv

#print axioms westSevenChunk0
end KiwiLean.Wave56_7
