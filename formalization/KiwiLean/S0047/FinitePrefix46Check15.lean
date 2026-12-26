import KiwiLean.S0047.FinitePrefix46Book

namespace KiwiLean.S0047.FiniteCore.Prefix.FortySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan10x7 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 145) (.leaf 9)) (.link 3 (.leaf 9) (.link 0 (.leaf 9) (.leaf 215)))) (.leaf 16)) (.leaf 0)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 7 (.link 6 (.leaf 151) (.leaf 185)) (.link 3 (.leaf 6) (.leaf 9))) (.leaf 9)) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 8 (.link 8 (.link 4 (.leaf 145) (.leaf 6)) (.link 4 (.leaf 27) (.leaf 147))) (.leaf 9)) (.leaf 0)) (.leaf 0)) (.leaf 0))]],
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 176) (.leaf 118)) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 16)) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .fork [.route 64],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 151) (.leaf 110)) (.link 3 (.leaf 9) (.leaf 47))) (.leaf 9)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]],
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 88) (.leaf 176)) (.leaf 185)) (.leaf 6)) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .fork [.route 64],.fork [.route 23,
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 8 (.link 8 (.link 4 (.leaf 145) (.leaf 47)) (.link 4 (.leaf 16) (.leaf 101))) (.leaf 6)) (.leaf 0)) (.leaf 0)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 145) (.leaf 9)) (.link 4 (.leaf 92) (.leaf 69))) (.leaf 6)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]],
  .fork [.fork [.route 23,
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 88) (.leaf 177)) (.leaf 185)) (.leaf 6)) (.leaf 0)) (.leaf 0)) (.leaf 0))]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 88) (.leaf 177)) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 6)) (.leaf 0)) (.leaf 0)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 0 (.link 4 (.leaf 88) (.leaf 16)) (.link 4 (.leaf 9) (.link 0 (.leaf 92) (.leaf 98)))) (.leaf 0)) (.leaf 0)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 265) (.leaf 6)) (.link 4 (.leaf 268) (.leaf 276))) (.leaf 6)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]],
  .fork [.fork [.fork [.route 114,
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 113) (.leaf 92)) (.link 3 (.leaf 27) (.leaf 66))) (.leaf 6)) (.leaf 0)) (.leaf 0)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 88) (.leaf 16)) (.link 4 (.leaf 69) (.leaf 276))) (.leaf 6)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 76) (.leaf 6)) (.link 4 (.leaf 271) (.leaf 322))) (.leaf 6)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 76) (.leaf 6)) (.link 4 (.leaf 88) (.leaf 361))) (.leaf 6)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 119) (.leaf 176)) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 16)) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .fork [.route 64],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 111) (.leaf 151)) (.link 3 (.leaf 9) (.leaf 47))) (.leaf 9)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]],
  .fork [.route 11,.route 11,.route 11,.route 11],.route 38,.route 38,.route 38,.route 38],
  .fork [.fork [.route 81,.route 43,.route 43,.route 43,.route 43],.route 72,.route 14,.route 14,.route 14],
  .fork [.fork [.fork [.route 81,.route 81,.route 81],.route 43,.route 43,.route 43],.route 72,.route 14,
  .route 14],.route 4,.route 4,.route 4],.fork [.fork [.fork [.route 13,.route 13,.route 13,.route 13],
  .fork [.route 83,.route 45,.route 13,.route 13,.route 13],.route 74,.route 74,.route 74,.route 74],
  .fork [.fork [.fork [.route 64],.route 76,.route 13,.route 13,.route 13],.fork [.fork [.route 54,.route 54,
  .route 54],.route 11,.route 11,.route 11],.route 38,.route 38,.route 38],.route 69,.route 69,.route 4,
  .route 4],.route 2,.route 2,.route 2,.route 2,.route 2],.fork [.fork [.fork [.fork [.route 57,.route 46,
  .route 46,.route 46,.route 46],.fork [.fork [.route 57],.route 77,.route 46,.route 46,.route 46],
  .fork [.fork [.route 22,.route 57,.route 57],.route 77,.route 46,.route 46],.fork [.fork [.fork [.route 88,
  .route 23],.fork [.fork [.route 118],.route 22],.route 57],.route 77,.route 46],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 15) (.leaf 92)) (.link 4 (.leaf 69) (.leaf 276))) (.leaf 6)) (.leaf 0)) (.leaf 0)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 76) (.leaf 6)) (.link 4 (.leaf 274) (.leaf 322))) (.leaf 6)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]],
  .route 88],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 338) (.leaf 381)) (.leaf 344)) (.leaf 6)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]]]],
  .route 77],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 8 (.link 0 (.leaf 88) (.link 4 (.leaf 314) (.leaf 404))) (.leaf 6)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]]]]]]]],
  .fork [.fork [.fork [.route 57,.route 57],.fork [.route 84,.route 57,.route 57],.route 46,.route 46,.route 46],
  .fork [.fork [.route 20,.route 17,.route 17,.route 17],.route 11,.route 11,.route 11],.route 7,.route 7,
  .route 7],.fork [.fork [.fork [.fork [.route 23],.route 51,.route 51,.route 51],.route 9,.route 9,.route 9],
  .route 35,.route 7,.route 7],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 0 (.link 5 (.link 0 (.leaf 153) (.leaf 109)) (.leaf 4)) (.link 3 (.leaf 20) (.leaf 47))) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .route 120],.route 60,.route 23],.route 51,.route 51],.route 9,.route 9],.route 35,.route 7],.route 4,
  .route 4],.route 25,.route 2,.route 2,.route 2,.route 2],.fork [.fork [.fork [.fork [.fork [.route 22,
  .route 19,.route 19,.route 19],.fork [.fork [.route 23],.route 55,.route 19,.route 19],.route 12,.route 12,
  .route 12],.fork [.fork [.fork [.route 23,.route 23],.route 82,.route 19,.route 19],.route 44,.route 12,
  .route 12],.route 73,.route 73,.route 73],.fork [.fork [.fork [.fork [.route 86,.route 23,.route 23],.route 96,
  .route 19,.route 19],.route 75,.route 12,.route 12],.route 91,.route 7,.route 7],.route 68,.route 31,.route 4],
  .route 1,.route 1,.route 1,.route 1],.route 24,.route 0,.route 0,
  .route 0]

theorem pass10x7 : start book 10 7 plan10x7 = true := by decide +kernel

#print axioms pass10x7
end
end KiwiLean.S0047.FiniteCore.Prefix.FortySix
