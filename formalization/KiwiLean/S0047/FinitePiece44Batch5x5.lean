import KiwiLean.S0047.FinitePiece44Batch

namespace KiwiLean.S0047.FiniteCore.Pieces.FortyFour
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plans5x5 : List Recipe := [
  .link 0 (.link 7 (.leaf 189) (.leaf 92)) (.link 4 (.leaf 92) (.leaf 92)),
  .link 0 (.link 7 (.leaf 188) (.leaf 92)) (.link 4 (.leaf 92) (.leaf 92)),
  .link 0 (.link 7 (.leaf 187) (.leaf 92)) (.link 4 (.leaf 92) (.leaf 92)),
  .link 0 (.link 6 (.leaf 194) (.leaf 109)) (.link 5 (.leaf 47) (.leaf 109)),
  .link 0 (.link 7 (.leaf 186) (.leaf 92)) (.link 4 (.leaf 92) (.leaf 92)),
  .link 0 (.link 6 (.leaf 193) (.leaf 109)) (.link 5 (.leaf 47) (.leaf 109)),
  .link 0 (.link 6 (.leaf 196) (.leaf 59)) (.link 5 (.leaf 47) (.leaf 109)),
  .link 0 (.link 7 (.leaf 197) (.leaf 92)) (.link 4 (.leaf 32) (.leaf 92)),
  .link 0 (.link 6 (.leaf 195) (.leaf 59)) (.link 5 (.leaf 47) (.leaf 109)),
  .link 0 (.link 7 (.leaf 199) (.leaf 198)) (.leaf 32)]

theorem plans5x5_pass : batch 5 5 plans5x5 = true := by decide +kernel

#print axioms plans5x5_pass
end
end KiwiLean.S0047.FiniteCore.Pieces.FortyFour
