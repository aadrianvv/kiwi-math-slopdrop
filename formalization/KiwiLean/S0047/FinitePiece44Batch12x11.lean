import KiwiLean.S0047.FinitePiece44Batch

namespace KiwiLean.S0047.FiniteCore.Pieces.FortyFour
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plans12x11 : List Recipe := [
  .link 0 (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 142) (.link 4 (.leaf 37) (.leaf 25))) (.leaf 40)) (.leaf 4)) (.leaf 5)) (.leaf 0),
  .link 0 (.link 0 (.link 0 (.link 6 (.link 0 (.link 0 (.leaf 154) (.link 2 (.leaf 4) (.leaf 19))) (.leaf 38)) (.leaf 4)) (.leaf 5)) (.leaf 1)) (.leaf 0),
  .link 0 (.link 0 (.link 0 (.link 6 (.link 0 (.link 6 (.leaf 158) (.leaf 37)) (.link 3 (.leaf 4) (.leaf 21))) (.leaf 4)) (.leaf 5)) (.leaf 1)) (.leaf 0),
  .link 0 (.link 0 (.link 0 (.link 6 (.link 0 (.link 5 (.leaf 121) (.link 3 (.leaf 4) (.leaf 47))) (.leaf 38)) (.leaf 4)) (.leaf 4)) (.leaf 5)) (.leaf 0),
  .link 0 (.link 0 (.link 0 (.link 6 (.link 0 (.link 5 (.leaf 154) (.link 3 (.leaf 4) (.leaf 13))) (.leaf 38)) (.leaf 4)) (.leaf 4)) (.leaf 5)) (.leaf 0),
  .link 0 (.link 0 (.link 0 (.link 6 (.link 0 (.link 5 (.leaf 56) (.leaf 123)) (.link 4 (.leaf 4) (.leaf 33))) (.leaf 4)) (.leaf 4)) (.leaf 5)) (.leaf 0),
  .link 0 (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 64) (.link 6 (.link 4 (.leaf 56) (.leaf 6)) (.leaf 37))) (.leaf 4)) (.leaf 4)) (.leaf 5)) (.leaf 0),
  .link 0 (.link 0 (.link 0 (.link 6 (.link 0 (.link 5 (.leaf 150) (.leaf 37)) (.link 4 (.leaf 4) (.leaf 33))) (.leaf 4)) (.leaf 5)) (.leaf 1)) (.leaf 0),
  .link 0 (.link 0 (.link 0 (.link 6 (.link 0 (.link 0 (.leaf 121) (.link 3 (.leaf 25) (.leaf 47))) (.leaf 6)) (.leaf 4)) (.leaf 5)) (.leaf 1)) (.leaf 0),
  .link 0 (.link 0 (.link 0 (.link 6 (.link 0 (.link 0 (.leaf 154) (.link 2 (.leaf 4) (.leaf 19))) (.leaf 39)) (.leaf 4)) (.leaf 5)) (.leaf 1)) (.leaf 0),
  .link 0 (.link 0 (.link 0 (.link 6 (.link 0 (.link 6 (.leaf 100) (.leaf 184)) (.leaf 35)) (.leaf 4)) (.leaf 5)) (.leaf 1)) (.leaf 0),
  .link 0 (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 64) (.link 6 (.leaf 100) (.link 3 (.leaf 6) (.leaf 27)))) (.leaf 4)) (.leaf 5)) (.leaf 1)) (.leaf 0),
  .link 0 (.link 0 (.link 0 (.link 6 (.link 0 (.link 6 (.leaf 56) (.link 3 (.leaf 6) (.leaf 25))) (.leaf 123)) (.leaf 4)) (.leaf 5)) (.leaf 1)) (.leaf 0),
  .link 0 (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 64) (.link 6 (.leaf 55) (.link 3 (.leaf 6) (.leaf 46)))) (.leaf 4)) (.leaf 5)) (.leaf 1)) (.leaf 0)]

theorem plans12x11_pass : batch 12 11 plans12x11 = true := by decide +kernel

#print axioms plans12x11_pass
end
end KiwiLean.S0047.FiniteCore.Pieces.FortyFour
