import KiwiLean.S0047.FinitePrefix46Book

namespace KiwiLean.S0047.FiniteCore.Prefix.FortySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan10x10 : Plan :=
  .fork [.fork [.fork [.short,.short,.route 4,.route 4,.route 4,.route 4],.fork [.short,.short,.route 4,.route 4,
  .route 4,.route 4,.route 4],.fork [.short,.short,.route 3,.route 3,.route 3,.route 3,.route 3,.route 3],
  .fork [.fork [.short,.route 6],.fork [.short,.route 6,.route 6],.route 3,.route 3,.route 3,.route 3,.route 3],
  .fork [.fork [.short,.route 6,.route 6,.route 6],.route 30,.route 3,.route 3,.route 3,.route 3],
  .fork [.fork [.fork [.route 16],.fork [.route 16,.route 16],.route 6,.route 6,.route 6],.route 30,.route 3,
  .route 3,.route 3],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 7 (.leaf 257) (.link 6 (.leaf 259) (.leaf 184))) (.leaf 211)) (.leaf 1)) (.leaf 1)),
  .route 48,.route 16,.route 16],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.link 0 (.link 4 (.leaf 82) (.leaf 1)) (.link 3 (.leaf 27) (.leaf 27))) (.leaf 211)) (.leaf 6)) (.leaf 1)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.leaf 240) (.link 5 (.link 3 (.leaf 1) (.leaf 47)) (.leaf 178))) (.leaf 6)) (.leaf 1)) (.leaf 1))]],
  .route 48,.route 16],.route 6,.route 6],.route 30,.route 3,.route 3],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.leaf 195) (.leaf 244)) (.link 3 (.leaf 1) (.link 0 (.leaf 1) (.leaf 47)))) (.leaf 1)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 7 (.link 6 (.leaf 259) (.link 3 (.leaf 47) (.leaf 47))) (.leaf 212)) (.leaf 211)) (.leaf 1)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.link 0 (.link 3 (.leaf 254) (.leaf 1)) (.leaf 92)) (.leaf 1)) (.link 3 (.leaf 208) (.leaf 27))) (.leaf 1)) (.leaf 1))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.link 5 (.leaf 120) (.leaf 103)) (.link 4 (.leaf 1) (.leaf 276))) (.leaf 212)) (.leaf 1)) (.leaf 1))]]]],
  .route 48,.route 16],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.link 0 (.leaf 227) (.leaf 92)) (.leaf 213)) (.link 5 (.leaf 211) (.leaf 109))) (.leaf 1)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 7 (.link 6 (.leaf 227) (.link 4 (.leaf 1) (.leaf 276))) (.link 3 (.leaf 1) (.leaf 47))) (.leaf 211)) (.leaf 1)) (.leaf 1))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 0 (.link 4 (.leaf 267) (.leaf 322)) (.leaf 352)) (.leaf 6)) (.leaf 1)) (.leaf 1))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 0 (.link 4 (.leaf 78) (.leaf 361)) (.leaf 352)) (.leaf 6)) (.leaf 1)) (.leaf 1))]]]]]],
  .route 48],.route 6],.route 30,.route 3],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.leaf 248) (.link 7 (.leaf 276) (.link 5 (.leaf 276) (.link 3 (.leaf 1) (.leaf 235))))) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 329) (.leaf 322)) (.link 4 (.leaf 209) (.leaf 92))) (.leaf 1)) (.leaf 1))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 7 (.link 4 (.leaf 327) (.leaf 244)) (.leaf 363)) (.leaf 211)) (.leaf 1)) (.leaf 1))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 7 (.leaf 291) (.link 5 (.leaf 1) (.leaf 381))) (.leaf 352)) (.leaf 1)) (.leaf 1))]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 0 (.link 4 (.leaf 356) (.leaf 399)) (.leaf 212)) (.leaf 211)) (.leaf 1)) (.leaf 1))]]]]]]]],
  .route 48],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 7 (.leaf 384) (.link 5 (.leaf 1) (.leaf 410))) (.leaf 211)) (.leaf 1)) (.leaf 1))]]]]]]]]]]]],
  .route 30],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 348) (.link 5 (.leaf 248) (.leaf 420))) (.leaf 1)) (.leaf 1))]]]]]]]]]]]]]]]],
  .fork [.fork [.short,.short,.fork [.short,.route 7],.route 4,.route 4,.route 4,.route 4,.route 4],
  .fork [.short,.fork [.short,.route 7],.fork [.short,.route 5,.route 5],.fork [.short,.route 5,.route 5,
  .route 5],.route 4,.route 4,.route 4,.route 4],.fork [.fork [.short,.route 6,.route 6],.fork [.short,.route 6,
  .route 6,.route 6],.route 3,.route 3,.route 3,.route 3,.route 3],.fork [.fork [.short,.route 6,.route 6,
  .route 6,.route 6],.fork [.fork [.route 8],.route 32,.route 6,.route 6,.route 6],.route 3,.route 3,.route 3,
  .route 3],.route 26,.route 26,.route 26,.route 26,.route 26],.fork [.fork [.fork [.short,
  .fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 158) (.link 7 (.leaf 122) (.link 3 (.leaf 6) (.leaf 69)))) (.leaf 6)) (.leaf 5))]],
  .fork [.short,.route 7,.route 7],.fork [.short,.route 7,.route 7,.route 7],.route 31,.route 4,.route 4,
  .route 4,.route 4],.fork [.fork [.short,.fork [.route 10],.fork [.route 19,.route 10],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 88) (.leaf 47)) (.link 4 (.leaf 6) (.leaf 101))) (.leaf 6)) (.leaf 5)) (.leaf 1))]]]],
  .fork [.short,.route 7,.route 7,.route 7,.route 7],.fork [.fork [.route 9],.route 5,.route 5,.route 5,
  .route 5],.route 31,.route 4,.route 4,.route 4],.fork [.fork [.short,.fork [.route 10],.route 6,.route 6,
  .route 6,.route 6],.route 27,.route 3,.route 3,.route 3,.route 3],.fork [.fork [.fork [.route 12,.route 12,
  .route 12],.route 32,.route 6,.route 6,.route 6],.route 27,.route 3,.route 3,.route 3],.route 26,.route 26,
  .route 26,.route 26],.fork [.fork [.fork [.short,.route 36,.route 36,.route 36,.route 36],.fork [.short,
  .fork [.route 12],.route 7,.route 7,.route 7,.route 7],.fork [.fork [.route 9,.route 9],.fork [.route 9,
  .route 9,.route 9],.route 7,.route 7,.route 7],.route 31,.route 4,.route 4,.route 4],
  .fork [.fork [.fork [.route 12],.fork [.route 10,.route 10],.route 36,.route 36,.route 36,.route 36],
  .fork [.fork [.route 12,.route 12,.route 12],.route 33,.route 7,.route 7,.route 7],
  .fork [.fork [.fork [.route 19],.route 9,.route 9,.route 9],.route 5,.route 5,.route 5],.route 31,.route 4,
  .route 4],.fork [.fork [.fork [.route 39,.route 12,.route 12,.route 12],.fork [.fork [.route 19],.route 10,
  .route 10,.route 10],.route 6,.route 6,.route 6],.route 27,.route 3,.route 3,.route 3],
  .fork [.fork [.fork [.fork [.route 49,.route 19,.route 19],.route 39,.route 12,.route 12],.route 32,.route 6,
  .route 6],.route 27,.route 3,.route 3],.route 26,.route 26,.route 26],.route 0,.route 0,.route 0,.route 0,
  .route 0,
  .route 0]

theorem pass10x10 : start book 10 10 plan10x10 = true := by decide +kernel

def plan11x6 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.route 85,.route 78,.route 78,.route 78,.route 78],.fork [.fork [.route 85],
  .route 95,.route 78,.route 78,.route 78],.fork [.fork [.route 23,.route 85,.route 85],.route 95,.route 78,
  .route 78],.fork [.fork [.fork [.route 101,.route 23],.fork [.fork [.route 121],.route 64],.route 85],
  .route 95,.route 78],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 286) (.leaf 276)) (.link 5 (.leaf 109) (.leaf 101))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 8 (.link 0 (.link 0 (.link 4 (.leaf 256) (.leaf 322)) (.link 3 (.leaf 6) (.leaf 66))) (.leaf 6)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]],
  .route 101],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 8 (.link 0 (.link 0 (.link 5 (.leaf 338) (.leaf 381)) (.link 4 (.leaf 6) (.leaf 84))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]]]],
  .route 95],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 8 (.link 0 (.link 0 (.leaf 403) (.link 5 (.leaf 118) (.leaf 407))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]]]]]]]],
  .fork [.fork [.fork [.route 85,.route 85],.fork [.route 99,.route 85,.route 85],.route 78,.route 78,.route 78],
  .fork [.fork [.route 20,.route 54,.route 54,.route 54],.route 11,.route 11,.route 11],.route 38,.route 38,
  .route 38],.fork [.fork [.fork [.fork [.route 23],.route 81,.route 81,.route 81],.route 43,.route 43,
  .route 43],.route 72,.route 14,.route 14],.fork [.fork [.fork [.fork [.fork [.route 102,.route 102],.route 60,
  .route 23],.route 81,.route 81],.route 43,.route 43],.route 72,.route 14],.route 4,.route 4],.route 67,
  .route 2,.route 2,.route 2,.route 2],.fork [.fork [.fork [.fork [.fork [.route 22,.route 57,.route 57,
  .route 57],.fork [.fork [.route 23],.route 84,.route 57,.route 57],.route 46,.route 46,.route 46],
  .fork [.fork [.fork [.route 23,.route 23],.route 98,.route 57,.route 57],.route 77,.route 46,.route 46],
  .route 93,.route 93,.route 93],.fork [.fork [.fork [.fork [.route 100,.route 23,.route 23],.route 116,
  .route 57,.route 57],.route 94,.route 46,.route 46],.route 115,.route 7,.route 7],.route 90,.route 90,
  .route 4],.route 25,.route 2,.route 2,.route 2],.route 66,.route 24,.route 0,
  .route 0]

theorem pass11x6 : start book 11 6 plan11x6 = true := by decide +kernel

#print axioms pass11x6
end
end KiwiLean.S0047.FiniteCore.Prefix.FortySix
