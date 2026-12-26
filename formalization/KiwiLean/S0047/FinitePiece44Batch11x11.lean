import KiwiLean.S0047.FinitePiece44Batch

namespace KiwiLean.S0047.FiniteCore.Pieces.FortyFour
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plans11x11 : List Recipe := [
  .link 0 (.link 9 (.link 0 (.link 6 (.link 0 (.leaf 142) (.link 3 (.leaf 4) (.leaf 25))) (.leaf 37)) (.leaf 10)) (.leaf 4)) (.leaf 1),
  .link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 154) (.link 4 (.leaf 4) (.leaf 33))) (.leaf 38)) (.leaf 4)) (.leaf 4)) (.leaf 5),
  .link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 132) (.leaf 4)) (.link 3 (.leaf 25) (.leaf 23))) (.leaf 6)) (.leaf 4)) (.leaf 5),
  .link 0 (.link 0 (.link 7 (.link 0 (.link 6 (.leaf 169) (.leaf 37)) (.link 3 (.leaf 4) (.leaf 21))) (.leaf 4)) (.leaf 5)) (.leaf 1),
  .link 0 (.link 0 (.link 7 (.link 0 (.link 6 (.link 5 (.leaf 154) (.leaf 6)) (.leaf 37)) (.leaf 35)) (.leaf 4)) (.leaf 5)) (.leaf 1),
  .link 0 (.link 0 (.link 7 (.link 0 (.link 6 (.leaf 142) (.leaf 102)) (.link 3 (.leaf 4) (.leaf 21))) (.leaf 4)) (.leaf 5)) (.leaf 1),
  .link 0 (.link 0 (.link 7 (.link 0 (.leaf 142) (.link 5 (.leaf 6) (.link 4 (.leaf 37) (.leaf 57)))) (.leaf 4)) (.leaf 5)) (.leaf 1),
  .link 0 (.link 0 (.link 7 (.link 0 (.leaf 83) (.link 4 (.leaf 172) (.leaf 37))) (.leaf 4)) (.leaf 4)) (.leaf 5),
  .link 0 (.link 0 (.link 7 (.link 0 (.link 0 (.leaf 121) (.link 3 (.leaf 23) (.leaf 47))) (.leaf 6)) (.leaf 4)) (.leaf 4)) (.leaf 5),
  .link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 154) (.link 4 (.leaf 4) (.leaf 33))) (.leaf 39)) (.leaf 4)) (.leaf 4)) (.leaf 5),
  .link 0 (.link 0 (.link 7 (.link 0 (.link 6 (.link 4 (.leaf 28) (.leaf 4)) (.leaf 178)) (.leaf 10)) (.leaf 4)) (.leaf 4)) (.leaf 5),
  .link 0 (.link 0 (.link 7 (.link 0 (.leaf 64) (.link 6 (.leaf 97) (.link 3 (.leaf 6) (.leaf 27)))) (.leaf 4)) (.leaf 4)) (.leaf 5),
  .link 0 (.link 0 (.link 7 (.link 0 (.link 6 (.link 4 (.leaf 53) (.leaf 37)) (.leaf 6)) (.leaf 123)) (.leaf 4)) (.leaf 4)) (.leaf 5),
  .link 0 (.link 0 (.link 7 (.link 0 (.leaf 64) (.link 6 (.link 4 (.leaf 56) (.leaf 6)) (.leaf 57))) (.leaf 4)) (.leaf 4)) (.leaf 5),
  .link 0 (.link 0 (.link 7 (.link 0 (.leaf 121) (.link 6 (.leaf 92) (.link 3 (.leaf 6) (.leaf 25)))) (.leaf 4)) (.leaf 5)) (.leaf 1),
  .link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 36) (.link 4 (.leaf 37) (.leaf 47))) (.leaf 38)) (.leaf 4)) (.leaf 5)) (.leaf 1),
  .link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 121) (.link 4 (.leaf 37) (.leaf 27))) (.leaf 16)) (.leaf 4)) (.leaf 5)) (.leaf 1),
  .link 0 (.link 0 (.link 7 (.link 0 (.link 0 (.leaf 121) (.link 3 (.leaf 44) (.leaf 47))) (.leaf 6)) (.leaf 4)) (.leaf 5)) (.leaf 1),
  .link 0 (.link 0 (.link 7 (.link 0 (.link 0 (.link 3 (.leaf 72) (.leaf 27)) (.leaf 123)) (.leaf 6)) (.leaf 4)) (.leaf 5)) (.leaf 1),
  .link 0 (.link 0 (.link 7 (.link 0 (.link 0 (.link 3 (.leaf 65) (.leaf 4)) (.leaf 178)) (.leaf 6)) (.leaf 4)) (.leaf 5)) (.leaf 1),
  .link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.link 4 (.leaf 26) (.leaf 37)) (.leaf 123)) (.leaf 16)) (.leaf 4)) (.leaf 5)) (.leaf 1),
  .link 0 (.link 0 (.link 7 (.link 0 (.link 0 (.link 3 (.leaf 72) (.leaf 27)) (.leaf 122)) (.leaf 6)) (.leaf 4)) (.leaf 5)) (.leaf 1),
  .link 0 (.link 0 (.link 7 (.link 0 (.link 0 (.link 3 (.leaf 44) (.leaf 46)) (.leaf 123)) (.leaf 6)) (.leaf 4)) (.leaf 5)) (.leaf 1),
  .link 0 (.link 0 (.link 7 (.link 0 (.link 0 (.link 3 (.leaf 44) (.leaf 46)) (.leaf 122)) (.leaf 6)) (.leaf 4)) (.leaf 5)) (.leaf 1)]

theorem plans11x11_pass : batch 11 11 plans11x11 = true := by decide +kernel

#print axioms plans11x11_pass
end
end KiwiLean.S0047.FiniteCore.Pieces.FortyFour
