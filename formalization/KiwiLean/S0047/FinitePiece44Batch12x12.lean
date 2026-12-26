import KiwiLean.S0047.FinitePiece44Batch

namespace KiwiLean.S0047.FiniteCore.Pieces.FortyFour
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plans12x12 : List Recipe := [
  .link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.link 4 (.leaf 100) (.leaf 37)) (.leaf 40)) (.leaf 16)) (.leaf 4)) (.leaf 5)) (.leaf 1)]

theorem plans12x12_pass : batch 12 12 plans12x12 = true := by decide +kernel

#print axioms plans12x12_pass
end
end KiwiLean.S0047.FiniteCore.Pieces.FortyFour
