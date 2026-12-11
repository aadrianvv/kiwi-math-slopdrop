import KiwiLean.WestDiagonal.WestSmallChunk

namespace KiwiLean.Wave56_7

set_option maxHeartbeats 0
set_option cbv.maxSteps 3000000
set_option maxRecDepth 8192

theorem westSevenChunk6 : westSevenSlice 6 = [0, 0, 5, 65, 112, 35, 1] := by cbv

#print axioms westSevenChunk6
end KiwiLean.Wave56_7
