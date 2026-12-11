import KiwiLean.WestDiagonal.WestSmallChunk

namespace KiwiLean.Wave56_7

set_option maxHeartbeats 0
set_option cbv.maxSteps 3000000
set_option maxRecDepth 8192

theorem westSevenChunk5 : westSevenSlice 5 = [0, 0, 42, 192, 120, 6, 0] := by cbv

#print axioms westSevenChunk5
end KiwiLean.Wave56_7
