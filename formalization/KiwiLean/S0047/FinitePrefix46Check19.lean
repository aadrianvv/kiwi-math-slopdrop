import KiwiLean.S0047.FinitePrefix46Book

namespace KiwiLean.S0047.FiniteCore.Prefix.FortySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan11x7 : Plan :=
  .fork [.fork [.fork [.fork [.short,.fork [.route 78],.fork [.route 78,.route 78],.fork [.route 85,.route 78,
  .route 78],.fork [.fork [.route 85],.fork [.route 23,
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 8 (.link 0 (.link 6 (.leaf 177) (.link 4 (.leaf 6) (.leaf 101))) (.link 4 (.leaf 9) (.leaf 16))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))]],
  .route 78],.fork [.fork [.fork [.route 119],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 88) (.leaf 16)) (.link 6 (.leaf 92) (.link 4 (.leaf 6) (.leaf 101)))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 8 (.link 0 (.link 0 (.link 4 (.leaf 268) (.leaf 276)) (.link 3 (.leaf 6) (.leaf 67))) (.leaf 6)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 8 (.link 0 (.link 0 (.link 4 (.leaf 88) (.leaf 322)) (.link 3 (.leaf 6) (.leaf 66))) (.leaf 6)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]]]],
  .fork [.fork [.route 78,.route 78],.fork [.route 11,.route 11,.route 11],.route 38,.route 38,.route 38,
  .route 38],.fork [.fork [.route 43,.route 43,.route 43,.route 43],.route 72,.route 14,.route 14,.route 14],
  .fork [.fork [.fork [.route 81,.route 81],.route 43,.route 43,.route 43],.route 72,.route 14,.route 14],
  .route 4,.route 4,.route 4],.fork [.fork [.fork [.route 13,.route 13,.route 13],.fork [.route 45,.route 13,
  .route 13,.route 13],.route 74,.route 74,.route 74,.route 74],.fork [.fork [.route 85,.route 76,.route 13,
  .route 13,.route 13],.route 92,.route 38,.route 38,.route 38],.route 69,.route 69,.route 4,.route 4],.route 2,
  .route 2,.route 2,.route 2,.route 2],.fork [.fork [.fork [.fork [.route 46,.route 46,.route 46,.route 46],
  .fork [.route 57,.route 77,.route 46,.route 46,.route 46],.route 93,.route 93,.route 93,.route 93],
  .fork [.fork [.fork [.route 57],.route 94,.route 46,.route 46,.route 46],.fork [.fork [.route 17,.route 17,
  .route 17],.route 11,.route 11,.route 11],.route 7,.route 7,.route 7],.route 90,.route 90,.route 4,.route 4],
  .route 25,.route 2,.route 2,.route 2,.route 2],.route 66,.route 24,.route 0,.route 0,
  .route 0]

theorem pass11x7 : start book 11 7 plan11x7 = true := by decide +kernel

def plan11x8 : Plan :=
  .fork [.fork [.fork [.fork [.short,
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 88) (.leaf 69)) (.link 4 (.leaf 16) (.leaf 69))) (.leaf 9)) (.leaf 0)) (.leaf 0)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 104) (.leaf 94)) (.link 3 (.leaf 27) (.leaf 66))) (.leaf 6)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]],
  .fork [.short,.route 38,.route 38,.route 38],.fork [.short,.route 14,.route 14,.route 14,.route 14],
  .fork [.fork [.route 43],.route 72,.route 14,.route 14,.route 14],.route 4,.route 4,.route 4,.route 4],
  .fork [.fork [.short,.route 74,.route 74,.route 74,.route 74],.fork [.short,.fork [.route 11],.route 38,
  .route 38,.route 38,.route 38],.route 69,.route 69,.route 4,.route 4,.route 4],.route 2,.route 2,.route 2,
  .route 2,.route 2,.route 2],.fork [.fork [.fork [.short,.fork [.route 46],.fork [.route 46,.route 46],
  .fork [.route 57,.route 77,.route 46],.fork [.fork [.route 23,.fork [.route 118]],.route 77],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 18) (.leaf 84)) (.link 4 (.leaf 69) (.leaf 276))) (.leaf 6)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]]],
  .fork [.fork [.route 46],.fork [.route 11,.route 11],.route 7,.route 7,.route 7,.route 7],
  .fork [.fork [.route 9,.route 9,.route 9],.route 35,.route 7,.route 7,.route 7],
  .fork [.fork [.fork [.route 51],.route 9,.route 9,.route 9],.route 35,.route 7,.route 7],.route 4,.route 4,
  .route 4],.route 25,.route 2,.route 2,.route 2,.route 2,.route 2],.fork [.fork [.fork [.fork [.route 12,
  .route 12,.route 12],.fork [.route 44,.route 12,.route 12,.route 12],.route 73,.route 73,.route 73,.route 73],
  .fork [.fork [.route 19,.route 75,.route 12,.route 12,.route 12],.route 91,.route 7,.route 7,.route 7],
  .route 68,.route 31,.route 4,.route 4],.route 1,.route 1,.route 1,.route 1,.route 1],.route 24,.route 0,
  .route 0,.route 0,
  .route 0]

theorem pass11x8 : start book 11 8 plan11x8 = true := by decide +kernel

def plan11x9 : Plan :=
  .fork [.fork [.fork [.short,.short,.fork [.short,.route 14],.route 4,.route 4,.route 4,.route 4,.route 4],
  .fork [.short,.fork [.short,.route 38],.fork [.short,.route 5,.route 5],.fork [.short,.route 5,.route 5,
  .route 5],.route 4,.route 4,.route 4,.route 4],.route 2,.route 2,.route 2,.route 2,.route 2,.route 2,.route 2],
  .fork [.fork [.fork [.short,
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.leaf 18) (.link 6 (.leaf 158) (.link 4 (.leaf 101) (.leaf 101)))) (.leaf 6)) (.leaf 0)) (.leaf 0))]],
  .fork [.short,.route 7,.route 7],.fork [.short,.route 7,.route 7,.route 7],.fork [.short,.route 35,.route 7,
  .route 7,.route 7],.route 4,.route 4,.route 4,.route 4],.fork [.fork [.short,.route 37,.route 37,.route 37],
  .fork [.short,.route 7,.route 7,.route 7,.route 7],.route 29,.route 29,.route 4,.route 4,.route 4],.route 2,
  .route 2,.route 2,.route 2,.route 2,.route 2],.fork [.fork [.fork [.short,.route 73,.route 73,.route 73,
  .route 73],.fork [.short,.fork [.route 11],.route 7,.route 7,.route 7,.route 7],.route 68,.route 31,.route 4,
  .route 4,.route 4],.route 1,.route 1,.route 1,.route 1,.route 1,.route 1],.route 24,.route 0,.route 0,.route 0,
  .route 0,
  .route 0]

theorem pass11x9 : start book 11 9 plan11x9 = true := by decide +kernel

def plan11x10 : Plan :=
  .fork [.fork [.fork [.short,.short,.route 4,.route 4,.route 4],.fork [.short,.short,.route 4,.route 4,.route 4,
  .route 4],.fork [.short,.short,.route 3,.route 3,.route 3,.route 3,.route 3],.fork [.short,.route 28,.route 3,
  .route 3,.route 3,.route 3,.route 3],.fork [.fork [.short,.route 6,.route 6],.route 28,.route 3,.route 3,
  .route 3,.route 3],.fork [.fork [.short,.fork [.route 13],.route 6,.route 6,.route 6],.route 28,.route 3,
  .route 3,.route 3],.fork [.fork [.fork [.route 40,.route 13,.route 13],.fork [.fork [.route 58],.route 40,
  .route 13],.route 6,.route 6],.route 28,.route 3,.route 3],.fork [.fork [.fork [.fork [.route 58,
  .fork [.route 58],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.link 0 (.leaf 120) (.leaf 103)) (.leaf 1)) (.link 4 (.leaf 209) (.leaf 92))) (.leaf 1)) (.leaf 1)) (.leaf 0))]]],
  .route 40,.route 13],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.leaf 227) (.link 6 (.link 3 (.leaf 1) (.leaf 47)) (.link 5 (.leaf 250) (.leaf 92)))) (.leaf 1)) (.leaf 1)) (.leaf 0))],
  .route 58],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 0 (.link 4 (.leaf 257) (.leaf 322)) (.leaf 353)) (.leaf 6)) (.leaf 1)) (.leaf 1)) (.leaf 0))]]]]],
  .route 40],.route 6],.route 28,.route 3],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 240) (.link 7 (.leaf 276) (.link 4 (.leaf 92) (.link 3 (.leaf 211) (.leaf 211))))) (.leaf 1)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 7 (.leaf 334) (.link 4 (.leaf 212) (.leaf 322))) (.leaf 250)) (.leaf 1)) (.leaf 1)) (.leaf 0))]]],
  .route 58],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 7 (.leaf 120) (.link 5 (.leaf 1) (.leaf 381))) (.leaf 352)) (.leaf 1)) (.leaf 1)) (.leaf 0))]]]]]]],
  .route 40],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 6 (.leaf 332) (.link 4 (.leaf 211) (.leaf 404))) (.leaf 6)) (.leaf 1)) (.leaf 1)) (.leaf 0))]]]]]]]]]]],
  .route 28],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.leaf 332) (.link 5 (.leaf 235) (.leaf 414))) (.leaf 1)) (.leaf 1)) (.leaf 0))]]]]]]]]]]]]]]],
  .fork [.fork [.short,.short,.route 4,.route 4,.route 4,.route 4,.route 4],.fork [.short,.short,.route 29,
  .route 29,.route 4,.route 4,.route 4,.route 4],.fork [.fork [.short,.route 6],.fork [.short,.route 6,.route 6],
  .route 3,.route 3,.route 3,.route 3,.route 3],.fork [.fork [.short,.route 6,.route 6,.route 6],.route 28,
  .route 3,.route 3,.route 3,.route 3],.route 26,.route 26,.route 26,.route 26,.route 26],.fork [.fork [.short,
  .fork [.short,.route 7],.fork [.short,.route 7,.route 7],.route 31,.route 4,.route 4,.route 4,.route 4],
  .route 1,.route 1,.route 1,.route 1,.route 1,.route 1,.route 1],.fork [.fork [.fork [.short,.route 36,
  .route 36,.route 36],.fork [.short,.route 7,.route 7,.route 7,.route 7],.fork [.fork [.route 9],.route 35,
  .route 7,.route 7,.route 7],.route 31,.route 4,.route 4,.route 4],.route 1,.route 1,.route 1,.route 1,.route 1,
  .route 1],.route 0,.route 0,.route 0,.route 0,.route 0,
  .route 0]

theorem pass11x10 : start book 11 10 plan11x10 = true := by decide +kernel

#print axioms pass11x10
end
end KiwiLean.S0047.FiniteCore.Prefix.FortySix
