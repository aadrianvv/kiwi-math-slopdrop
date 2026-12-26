import KiwiLean.S0047.FinitePrefix46Book

namespace KiwiLean.S0047.FiniteCore.Prefix.FortySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan10x8 : Plan :=
  .fork [.fork [.fork [.fork [.short,
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 151) (.leaf 158)) (.link 3 (.leaf 6) (.leaf 69))) (.leaf 6)) (.leaf 0)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 173) (.leaf 94)) (.link 3 (.leaf 6) (.leaf 67))) (.leaf 6)) (.leaf 0)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 170) (.link 4 (.leaf 101) (.leaf 94))) (.leaf 9)) (.leaf 6)) (.leaf 0)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 175) (.leaf 94)) (.link 3 (.leaf 6) (.leaf 67))) (.leaf 6)) (.leaf 0)) (.leaf 0))]]]],
  .fork [.short,.route 38,.route 38,.route 38,.route 38],.fork [.short,.fork [.route 11],.route 14,.route 14,
  .route 14,.route 14],.fork [.fork [.route 43,.route 43],.fork [.route 11,.route 11,.route 11],.route 14,
  .route 14,.route 14],.route 4,.route 4,.route 4,.route 4],.fork [.fork [.short,.fork [.route 13],
  .fork [.route 13,.route 13],
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 7 (.leaf 113) (.link 7 (.leaf 185) (.link 4 (.leaf 16) (.leaf 101)))) (.leaf 1)) (.leaf 0)) (.leaf 0)),
  .route 45,.route 13],.fork [.fork [.route 23,
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 7 (.link 6 (.leaf 158) (.leaf 6)) (.link 5 (.leaf 177) (.leaf 94))) (.leaf 1)) (.leaf 0)) (.leaf 0))]],
  .route 45],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 7 (.leaf 113) (.link 7 (.leaf 94) (.link 4 (.leaf 101) (.leaf 276)))) (.leaf 1)) (.leaf 0)) (.leaf 0))]]]]]],
  .fork [.fork [.route 13],.fork [.route 11,.route 11],.route 38,.route 38,.route 38,.route 38],
  .fork [.fork [.route 13,.route 13,.route 13],.route 5,.route 5,.route 5,.route 5],
  .fork [.fork [.fork [.route 60],.route 43,.route 13,.route 13],.route 5,.route 5,.route 5],.route 4,.route 4,
  .route 4],.route 2,.route 2,.route 2,.route 2,.route 2,.route 2],.fork [.fork [.fork [.short,.fork [.route 46],
  .fork [.route 46,.route 46],.fork [.route 57,.route 46,.route 46],.fork [.fork [.route 57],.fork [.route 23,
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 0 (.link 3 (.leaf 45) (.leaf 6)) (.link 3 (.leaf 47) (.leaf 67))) (.leaf 9)) (.leaf 6)) (.leaf 0)) (.leaf 0))]],
  .route 46],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 6 (.link 4 (.leaf 18) (.leaf 47)) (.leaf 69)) (.link 3 (.leaf 6) (.leaf 27))) (.leaf 6)) (.leaf 0)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 153) (.leaf 158)) (.link 3 (.leaf 6) (.leaf 69))) (.leaf 6)) (.leaf 0)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 6 (.link 4 (.leaf 36) (.leaf 94)) (.leaf 276)) (.leaf 118)) (.leaf 6)) (.leaf 0)) (.leaf 0))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 76) (.leaf 6)) (.link 4 (.leaf 309) (.leaf 322))) (.leaf 6)) (.leaf 0)) (.leaf 0))]]]]]]],
  .fork [.fork [.route 46,.route 46],.fork [.route 11,.route 11,.route 11],.route 7,.route 7,.route 7,.route 7],
  .fork [.fork [.route 9,.route 9,.route 9,.route 9],.route 35,.route 7,.route 7,.route 7],
  .fork [.fork [.fork [.route 51,.route 51],.route 9,.route 9,.route 9],.route 35,.route 7,.route 7],.route 4,
  .route 4,.route 4],.fork [.fork [.fork [.route 13,.route 13,.route 13],.fork [.route 10,.route 10,.route 10,
  .route 10],.route 37,.route 37,.route 37,.route 37],.fork [.fork [.route 57,.route 42,.route 13,.route 13,
  .route 13],.route 71,.route 7,.route 7,.route 7],.route 29,.route 29,.route 4,.route 4],.route 2,.route 2,
  .route 2,.route 2,.route 2],.fork [.fork [.fork [.fork [.route 12,.route 12,.route 12,.route 12],
  .fork [.route 19,.route 44,.route 12,.route 12,.route 12],.route 73,.route 73,.route 73,.route 73],
  .fork [.fork [.fork [.route 19],.route 75,.route 12,.route 12,.route 12],.fork [.fork [.route 17,.route 17,
  .route 17],.route 11,.route 11,.route 11],.route 7,.route 7,.route 7],.route 68,.route 31,.route 4,.route 4],
  .route 1,.route 1,.route 1,.route 1,.route 1],.route 24,.route 0,.route 0,.route 0,
  .route 0]

theorem pass10x8 : start book 10 8 plan10x8 = true := by decide +kernel

#print axioms pass10x8
end
end KiwiLean.S0047.FiniteCore.Prefix.FortySix
