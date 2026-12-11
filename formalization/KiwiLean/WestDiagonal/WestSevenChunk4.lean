import KiwiLean.WestDiagonal.WestSmallChunk

namespace KiwiLean.Wave56_7

set_option maxHeartbeats 0
set_option cbv.maxSteps 3000000
set_option maxRecDepth 8192

theorem westSevenChunk4 : westSevenSlice 4 = [0, 0, 105, 237, 138, 12, 0] := by cbv

#print axioms westSevenChunk4
end KiwiLean.Wave56_7
