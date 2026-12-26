import KiwiLean.S0047.FinitePrefix46Book

namespace KiwiLean.S0047.FiniteCore.Prefix.FortySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan10x9 : Plan :=
  .fork [.fork [.fork [.short,.short,.fork [.short,.route 14],.fork [.short,.route 14,.route 14],.route 4,
  .route 4,.route 4,.route 4,.route 4],.fork [.fork [.short,
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 88) (.leaf 16)) (.link 4 (.leaf 69) (.leaf 94))) (.leaf 6)) (.leaf 1)) (.leaf 0))]],
  .fork [.short,.fork [.route 11],.fork [.fork [.route 20]]],.fork [.short,.route 5,.route 5,.route 5],
  .fork [.short,.route 5,.route 5,.route 5,.route 5],.route 4,.route 4,.route 4,.route 4],.fork [.fork [.short,
  .route 6,.route 6,.route 6],.fork [.short,.route 6,.route 6,.route 6,.route 6],.route 3,.route 3,.route 3,
  .route 3,.route 3],.fork [.fork [.short,.fork [.route 13],.route 6,.route 6,.route 6,.route 6],.route 28,
  .route 3,.route 3,.route 3,.route 3],.fork [.fork [.fork [.route 13,.route 13,.route 13],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 6 (.link 5 (.leaf 120) (.leaf 103)) (.leaf 185)) (.leaf 6)) (.leaf 1)) (.leaf 1)) (.leaf 0)),
  .route 40,.route 13,.route 13],.route 6,.route 6,.route 6],.route 28,.route 3,.route 3,.route 3],
  .fork [.fork [.fork [.fork [.route 58,
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 9 (.link 5 (.leaf 257) (.link 6 (.leaf 1) (.leaf 184))) (.link 3 (.leaf 1) (.leaf 47))) (.leaf 1)) (.leaf 1)) (.leaf 0))]],
  .route 40,.route 13,.route 13],.fork [.fork [.fork [.route 58],.fork [.route 110,.route 58],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 6 (.link 4 (.leaf 103) (.leaf 257)) (.link 4 (.leaf 1) (.leaf 276))) (.leaf 6)) (.leaf 1)) (.leaf 1)) (.leaf 0))]]]],
  .route 40,.route 13],.route 6,.route 6],.route 28,.route 3,.route 3],
  .fork [.fork [.fork [.fork [.fork [.route 110,.route 58,.route 58],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.link 4 (.leaf 103) (.leaf 1)) (.leaf 92)) (.link 4 (.leaf 209) (.leaf 92))) (.leaf 1)) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 6 (.link 4 (.leaf 259) (.leaf 213)) (.leaf 276)) (.link 3 (.leaf 1) (.leaf 47))) (.leaf 1)) (.leaf 1)) (.leaf 0))]],
  .route 58],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 355) (.leaf 362)) (.leaf 363)) (.leaf 1)) (.leaf 1)) (.leaf 0))]]]]]],
  .route 40,.route 13],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 4 (.leaf 278) (.leaf 276)) (.link 4 (.leaf 1) (.leaf 276))) (.leaf 209)) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 332) (.leaf 322)) (.link 4 (.leaf 6) (.leaf 92))) (.leaf 1)) (.leaf 1)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 6 (.link 4 (.leaf 315) (.leaf 1)) (.link 4 (.leaf 213) (.leaf 361))) (.leaf 6)) (.leaf 1)) (.leaf 1)) (.leaf 0))]]]],
  .route 58],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 0 (.link 4 (.leaf 254) (.leaf 399)) (.leaf 250)) (.leaf 6)) (.leaf 1)) (.leaf 1)) (.leaf 0))]]]]]]]],
  .route 40],.route 6],.route 28,.route 3],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 238) (.leaf 322)) (.link 5 (.leaf 211) (.leaf 330))) (.leaf 1)) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 317) (.leaf 276)) (.link 5 (.leaf 1) (.leaf 363))) (.leaf 1)) (.leaf 1)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 354) (.leaf 1)) (.link 5 (.leaf 242) (.leaf 381))) (.leaf 1)) (.leaf 1)) (.leaf 0))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 0 (.link 4 (.leaf 327) (.leaf 399)) (.leaf 212)) (.leaf 211)) (.leaf 1)) (.leaf 1)) (.leaf 0))]]]]]],
  .route 58],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 7 (.leaf 370) (.link 5 (.leaf 1) (.leaf 410))) (.leaf 211)) (.leaf 1)) (.leaf 1)) (.leaf 0))]]]]]]]]]],
  .route 40],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 9 (.link 5 (.leaf 248) (.leaf 420)) (.leaf 302)) (.leaf 1)) (.leaf 1)) (.leaf 0))]]]]]]]]]]]]]],
  .route 28],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.leaf 426) (.leaf 250)) (.leaf 211))]]]]]]]]]]]]]]]]]],
  .fork [.fork [.fork [.short,
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 51) (.leaf 9)) (.link 4 (.leaf 88) (.leaf 101))) (.leaf 6)) (.leaf 6)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 91) (.leaf 101)) (.link 4 (.leaf 6) (.leaf 80))) (.leaf 6)) (.leaf 6)) (.leaf 0))]]],
  .fork [.short,.route 7,.route 7,.route 7],.fork [.short,.route 7,.route 7,.route 7,.route 7],
  .fork [.fork [.route 9],.route 35,.route 7,.route 7,.route 7],.route 4,.route 4,.route 4,.route 4],
  .fork [.fork [.short,.route 37,.route 37,.route 37,.route 37],.fork [.short,.fork [.route 10],.route 7,
  .route 7,.route 7,.route 7],.route 29,.route 29,.route 4,.route 4,.route 4],.fork [.fork [.fork [.route 13],
  .fork [.route 10,.route 10],.route 6,.route 6,.route 6,.route 6],.fork [.fork [.route 8,.route 8,.route 8],
  .route 34,.route 6,.route 6,.route 6],.route 3,.route 3,.route 3,.route 3],.fork [.fork [.fork [.route 40,
  .route 13,.route 13,.route 13],.route 32,.route 6,.route 6,.route 6],.route 28,.route 3,.route 3,.route 3],
  .route 26,.route 26,.route 26,.route 26],.fork [.fork [.fork [.short,.fork [.route 12],.fork [.route 12,
  .route 12],.fork [.route 19,.route 44,.route 12],.fork [.fork [.route 61,
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 88) (.leaf 16)) (.link 4 (.leaf 88) (.leaf 47))) (.leaf 6)) (.leaf 5)) (.leaf 0))]],
  .route 44],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 76) (.leaf 6)) (.link 4 (.leaf 101) (.leaf 276))) (.leaf 6)) (.leaf 5)) (.leaf 0))]]]]]],
  .fork [.fork [.route 12],.fork [.route 11,.route 11],.route 7,.route 7,.route 7,.route 7],
  .fork [.fork [.route 9,.route 9,.route 9],.route 35,.route 7,.route 7,.route 7],.route 31,.route 4,.route 4,
  .route 4],.route 1,.route 1,.route 1,.route 1,.route 1,.route 1],.fork [.fork [.fork [.fork [.route 12,
  .route 12,.route 12],.fork [.route 44,.route 12,.route 12,.route 12],.route 36,.route 36,.route 36,.route 36],
  .fork [.fork [.route 19,.route 41,.route 12,.route 12,.route 12],.route 70,.route 7,.route 7,.route 7],
  .fork [.fork [.fork [.route 51,.route 19,.route 19],.route 9,.route 9,.route 9],.route 35,.route 7,.route 7],
  .route 31,.route 4,.route 4],.route 1,.route 1,.route 1,.route 1,.route 1],.route 0,.route 0,.route 0,.route 0,
  .route 0]

theorem pass10x9 : start book 10 9 plan10x9 = true := by decide +kernel

#print axioms pass10x9
end
end KiwiLean.S0047.FiniteCore.Prefix.FortySix
