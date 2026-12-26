import KiwiLean.S0047.FinitePrefix48Book

namespace KiwiLean.S0047.FiniteCore.Prefix.FortyEight
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan11x10 : Plan :=
  .fork [.fork [.fork [.short,.short,.fork [.short,.route 5],.fork [.short,.route 5,.route 5],.route 201,
  .route 201,.route 201],.fork [.short,.short,.route 4,.route 4,.route 4,.route 4,.route 4,.route 4],
  .fork [.short,.fork [.short,.route 29],.route 3,.route 3,.route 3,.route 3,.route 3,.route 3],
  .fork [.fork [.short,.fork [.route 34],.fork [.fork [.route 46]]],.route 20,.route 3,.route 3,.route 3,
  .route 3,.route 3],.fork [.fork [.short,.route 59,.route 59,.route 59,.route 59],.route 20,.route 3,.route 3,
  .route 3,.route 3],.route 21,.route 21,.route 21,.route 21,.route 21],.fork [.fork [.short,.short,
  .fork [.short,.route 5],.route 24,.route 24,.route 24,.route 24,.route 24,.route 24],.fork [.fork [.short,
  .fork [.route 41]],.route 1,.route 1,.route 1,.route 1,.route 1,.route 1,.route 1],.fork [.fork [.short,
  .fork [.route 7],.fork [.route 41,.route 34],.fork [.fork [.fork [.route 229]]]],.route 1,.route 1,.route 1,
  .route 1,.route 1,.route 1],.fork [.fork [.short,.fork [.route 7],.fork [.route 7,.route 7],.fork [.route 37,
  .route 34,.route 7],.fork [.fork [.route 46,.route 37],.route 34],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 7 (.link 4 (.leaf 18) (.leaf 276)) (.link 4 (.leaf 101) (.leaf 80))) (.leaf 1)) (.leaf 1)) (.leaf 1)) (.leaf 0))]]]]]],
  .route 1,.route 1,.route 1,.route 1,.route 1],.route 19,.route 19,.route 19,.route 19,.route 19],
  .fork [.fork [.fork [.short,.fork [.route 43],.fork [.fork [.route 47]]],.fork [.short,.route 28,.route 28,
  .route 28],.fork [.short,.route 5,.route 5,.route 5,.route 5],.route 24,.route 24,.route 24,.route 24,
  .route 24],.fork [.fork [.short,.route 63,.route 63,.route 63,.route 63],.route 1,.route 1,.route 1,.route 1,
  .route 1,.route 1],.route 0,.route 0,.route 0,.route 0,.route 0,.route 0],.fork [.fork [.fork [.short,
  .fork [.route 68],.fork [.route 68,.route 68],.fork [.route 10,.route 68,.route 68],.fork [.fork [.route 47,
  .route 40],.route 68],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 18) (.leaf 84)) (.link 4 (.leaf 88) (.leaf 276))) (.leaf 6)) (.leaf 5)) (.leaf 0))]]]]]],
  .fork [.fork [.route 43],.fork [.route 35,.route 35],.route 28,.route 28,.route 28,.route 28],.route 58,
  .route 24,.route 24,.route 24,.route 24],.route 15,.route 0,.route 0,.route 0,.route 0,.route 0],
  .fork [.fork [.fork [.fork [.route 10,.route 257,.route 257],.fork [.route 68,.route 68,.route 68,.route 68],
  .route 62,.route 62,.route 62,.route 62],.fork [.fork [.route 10,.fork [.route 10],.fork [.route 43,.route 10],
  .fork [.fork [.route 126],.route 43],.route 257],.route 112,.route 28,.route 28,.route 28],.route 58,.route 24,
  .route 24,.route 24],.route 15,.route 0,.route 0,.route 0,.route 0],
  .fork [.fork [.fork [.fork [.fork [.route 10,.route 10],.fork [.route 43,.route 10,.route 10],
  .fork [.fork [.route 160],.route 43,.route 10],.fork [.fork [.fork [.route 198],.route 222],.route 43],
  .route 257],.fork [.fork [.route 47,.route 40,.route 10,.route 10],.route 68,.route 68,.route 68],.route 62,
  .route 62,.route 62],.route 110,.route 58,.route 24,.route 24],.route 15,.route 0,.route 0,.route 0],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 409) (.link 3 (.leaf 47) (.leaf 47))) (.leaf 2)) (.leaf 3)) (.leaf 5)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 153) (.link 4 (.leaf 47) (.leaf 96))) (.leaf 27)) (.leaf 3)) (.leaf 5)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 91) (.leaf 32)) (.link 5 (.leaf 112) (.leaf 276))) (.leaf 5)) (.leaf 5)) (.leaf 0))]]],
  .route 120,.route 10,.route 10],.fork [.fork [.fork [.route 198,.route 198],.route 197,.route 197],.route 43,
  .route 10],reserve0,reserve0],.route 187,.route 62,.route 62],.route 110,.route 58,.route 24],.route 15,
  .route 0,.route 0],.route 186,.route 186,
  .route 186]

theorem pass11x10 : start book 11 10 plan11x10 = true := by decide +kernel

#print axioms pass11x10
end
end KiwiLean.S0047.FiniteCore.Prefix.FortyEight
