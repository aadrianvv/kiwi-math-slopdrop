import KiwiLean.S0047.FinitePiece44Batch

namespace KiwiLean.S0047.FiniteCore.Pieces.FortyFour
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plans6x5 : List Recipe := [
  .link 0 (.link 0 (.link 6 (.leaf 167) (.leaf 92)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 0),
  .link 0 (.link 0 (.link 6 (.leaf 166) (.leaf 92)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 0),
  .link 0 (.link 0 (.link 5 (.leaf 175) (.leaf 109)) (.link 5 (.leaf 47) (.leaf 109))) (.leaf 0),
  .link 0 (.link 0 (.link 6 (.leaf 165) (.leaf 92)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 0),
  .link 0 (.link 0 (.link 5 (.leaf 174) (.leaf 109)) (.link 5 (.leaf 47) (.leaf 109))) (.leaf 0),
  .link 0 (.link 0 (.link 5 (.leaf 191) (.leaf 59)) (.link 5 (.leaf 47) (.leaf 109))) (.leaf 0),
  .link 0 (.link 0 (.link 5 (.leaf 173) (.leaf 109)) (.link 5 (.leaf 47) (.leaf 109))) (.leaf 0),
  .link 0 (.link 0 (.link 6 (.leaf 192) (.leaf 92)) (.link 4 (.leaf 32) (.leaf 92))) (.leaf 0),
  .link 0 (.link 0 (.link 5 (.leaf 190) (.leaf 59)) (.link 5 (.leaf 47) (.leaf 109))) (.leaf 0),
  .link 0 (.leaf 31) (.link 7 (.leaf 199) (.leaf 198)),
  .link 0 (.link 6 (.link 0 (.leaf 108) (.link 3 (.leaf 27) (.leaf 27))) (.leaf 27)) (.leaf 109),
  .link 0 (.link 5 (.leaf 108) (.leaf 47)) (.link 6 (.leaf 195) (.leaf 59)),
  .link 0 (.link 0 (.link 6 (.leaf 168) (.leaf 92)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 0)]

theorem plans6x5_pass : batch 6 5 plans6x5 = true := by decide +kernel

#print axioms plans6x5_pass
end
end KiwiLean.S0047.FiniteCore.Pieces.FortyFour
