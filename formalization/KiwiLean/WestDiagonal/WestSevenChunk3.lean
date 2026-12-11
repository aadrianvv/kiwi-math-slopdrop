import KiwiLean.WestDiagonal.WestSmallChunk

namespace KiwiLean.Wave56_7

set_option maxHeartbeats 0
set_option cbv.maxSteps 3000000
set_option maxRecDepth 8192

theorem westSevenChunk3 : westSevenSlice 3 = [0, 20, 146, 296, 128, 16, 0] := by cbv

#print axioms westSevenChunk3
end KiwiLean.Wave56_7
