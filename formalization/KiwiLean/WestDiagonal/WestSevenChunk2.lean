import KiwiLean.WestDiagonal.WestSmallChunk

namespace KiwiLean.Wave56_7

set_option maxHeartbeats 0
set_option cbv.maxSteps 3000000
set_option maxRecDepth 8192

theorem westSevenChunk2 : westSevenSlice 2 = [0, 15, 151, 273, 152, 15, 0] := by cbv

#print axioms westSevenChunk2
end KiwiLean.Wave56_7
