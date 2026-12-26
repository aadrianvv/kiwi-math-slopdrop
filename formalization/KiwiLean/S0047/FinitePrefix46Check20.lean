import KiwiLean.S0047.FinitePrefix46Book

namespace KiwiLean.S0047.FiniteCore.Prefix.FortySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan11x11 : Plan :=
  .fork [.fork [.short,.fork [.short,.short,.route 4],.fork [.short,.short,.route 3,.route 3],.fork [.short,
  .short,.route 3,.route 3,.route 3],.fork [.short,.short,.route 3,.route 3,.route 3,.route 3],.fork [.short,
  .route 30,.route 3,.route 3,.route 3,.route 3],.fork [.fork [.short,.route 6,.route 6],.route 30,.route 3,
  .route 3,.route 3],.fork [.fork [.fork [.route 16],.fork [.route 48,.route 16],.route 6,.route 6],.route 30,
  .route 3,.route 3],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 7 (.leaf 115) (.link 5 (.leaf 115) (.link 3 (.leaf 211) (.leaf 27)))) (.leaf 211)) (.leaf 1)) (.leaf 1))],
  .route 48,.route 16],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.link 0 (.link 4 (.leaf 238) (.leaf 1)) (.link 3 (.leaf 27) (.leaf 47))) (.leaf 211)) (.leaf 6)) (.leaf 1)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 0 (.link 4 (.link 0 (.leaf 103) (.leaf 92)) (.leaf 1)) (.link 2 (.leaf 1) (.leaf 229))) (.leaf 6)) (.leaf 1)) (.leaf 1))]]],
  .route 48],.route 6],.route 30,.route 3],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 236) (.leaf 1)) (.link 5 (.leaf 1) (.link 0 (.leaf 92) (.link 3 (.leaf 211) (.leaf 47))))) (.leaf 1)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.link 5 (.leaf 270) (.leaf 250)) (.link 4 (.leaf 1) (.leaf 276))) (.leaf 212)) (.leaf 1)) (.leaf 1))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 0 (.link 5 (.leaf 71) (.leaf 330)) (.leaf 352)) (.leaf 211)) (.leaf 1)) (.leaf 1))]]]]],
  .route 48],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.link 4 (.leaf 313) (.leaf 1)) (.leaf 381)) (.leaf 302)) (.leaf 1)) (.leaf 1))]]]]]]]]],
  .route 30],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 0 (.link 4 (.leaf 308) (.leaf 404)) (.leaf 212)) (.leaf 211)) (.leaf 1)) (.leaf 1))]]]]]]]]]]]]],
  .fork [.fork [.short,.short,.route 4,.route 4],.fork [.short,.short,.route 4,.route 4,.route 4],.fork [.short,
  .short,.route 3,.route 3,.route 3,.route 3],.fork [.short,.short,.route 3,.route 3,.route 3,.route 3,.route 3],
  .route 26,.route 26,.route 26,.route 26,.route 26,.route 26],.fork [.fork [.short,.short,.route 4,.route 4,
  .route 4,.route 4],.fork [.short,.short,.route 31,.route 4,.route 4,.route 4,.route 4],.fork [.short,.route 27,
  .route 3,.route 3,.route 3,.route 3,.route 3],.fork [.fork [.short,.route 6,.route 6],.route 27,.route 3,
  .route 3,.route 3,.route 3],.route 26,.route 26,.route 26,.route 26,.route 26],.fork [.fork [.short,.short,
  .fork [.short,.route 7],.route 31,.route 4,.route 4,.route 4,.route 4],.fork [.fork [.short,.route 36],
  .fork [.short,.route 7,.route 7],.fork [.short,.route 5,.route 5,.route 5],.route 31,.route 4,.route 4,
  .route 4],.fork [.fork [.short,.route 6,.route 6,.route 6],.route 27,.route 3,.route 3,.route 3,.route 3],
  .fork [.fork [.fork [.route 12],.route 32,.route 6,.route 6,.route 6],.route 27,.route 3,.route 3,.route 3],
  .route 26,.route 26,.route 26,.route 26],.route 0,.route 0,.route 0,.route 0,.route 0,.route 0,
  .route 0]

theorem pass11x11 : start book 11 11 plan11x11 = true := by decide +kernel

def plan12x7 : Plan :=
  .fork [.fork [.fork [.fork [.short,.fork [.route 78],.fork [.route 78,.route 78],.fork [.route 85,.route 95,
  .route 78],.fork [.fork [.route 23,.fork [.route 121]],.route 95],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 8 (.link 0 (.link 0 (.link 5 (.leaf 104) (.leaf 122)) (.link 4 (.leaf 69) (.leaf 276))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]]],
  .fork [.fork [.route 78],.fork [.route 11,.route 11],.route 38,.route 38,.route 38,.route 38],
  .fork [.fork [.route 43,.route 43,.route 43],.route 72,.route 14,.route 14,.route 14],
  .fork [.fork [.fork [.route 81],.route 43,.route 43,.route 43],.route 72,.route 14,.route 14],.route 4,
  .route 4,.route 4],.route 67,.route 2,.route 2,.route 2,.route 2,.route 2],
  .fork [.fork [.fork [.fork [.route 46,.route 46,.route 46],.fork [.route 77,.route 46,.route 46,.route 46],
  .route 93,.route 93,.route 93,.route 93],.fork [.fork [.route 57,.route 94,.route 46,.route 46,.route 46],
  .route 115,.route 7,.route 7,.route 7],.route 90,.route 90,.route 4,.route 4],.route 25,.route 2,.route 2,
  .route 2,.route 2],.route 66,.route 24,.route 0,.route 0,
  .route 0]

theorem pass12x7 : start book 12 7 plan12x7 = true := by decide +kernel

def plan12x8 : Plan :=
  .fork [.fork [.fork [.fork [.short,
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 8 (.link 0 (.link 0 (.link 4 (.leaf 88) (.leaf 16)) (.link 3 (.leaf 69) (.leaf 73))) (.leaf 6)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))]],
  .fork [.short,.route 38,.route 38],.fork [.short,.route 14,.route 14,.route 14],.fork [.short,.route 72,
  .route 14,.route 14,.route 14],.route 4,.route 4,.route 4,.route 4],.fork [.fork [.short,.route 74,.route 74,
  .route 74],.fork [.short,.route 38,.route 38,.route 38,.route 38],.route 69,.route 69,.route 4,.route 4,
  .route 4],.route 2,.route 2,.route 2,.route 2,.route 2,.route 2],.fork [.fork [.fork [.short,.route 93,
  .route 93,.route 93,.route 93],.fork [.short,.fork [.route 11],.route 7,.route 7,.route 7,.route 7],.route 90,
  .route 90,.route 4,.route 4,.route 4],.route 25,.route 2,.route 2,.route 2,.route 2,.route 2],.route 66,
  .route 24,.route 0,.route 0,.route 0,
  .route 0]

theorem pass12x8 : start book 12 8 plan12x8 = true := by decide +kernel

def plan12x9 : Plan :=
  .fork [.fork [.fork [.short,.short,.route 4,.route 4,.route 4,.route 4,.route 4],.fork [.short,.short,
  .route 69,.route 69,.route 4,.route 4,.route 4,.route 4],.route 2,.route 2,.route 2,.route 2,.route 2,.route 2,
  .route 2],.fork [.fork [.short,.fork [.short,.route 7],.fork [.short,.route 7,.route 7],.fork [.short,.route 7,
  .route 7,.route 7],.route 4,.route 4,.route 4,.route 4],.route 25,.route 2,.route 2,.route 2,.route 2,.route 2,
  .route 2],.fork [.fork [.fork [.short,.route 73,.route 73,.route 73],.fork [.short,.route 7,.route 7,.route 7,
  .route 7],.route 68,.route 31,.route 4,.route 4,.route 4],.route 1,.route 1,.route 1,.route 1,.route 1,
  .route 1],.route 24,.route 0,.route 0,.route 0,.route 0,
  .route 0]

theorem pass12x9 : start book 12 9 plan12x9 = true := by decide +kernel

def plan12x10 : Plan :=
  .fork [.fork [.fork [.short,.short,.route 4,.route 4],.fork [.short,.short,.route 4,.route 4,.route 4],
  .route 2,.route 2,.route 2,.route 2,.route 2,.route 2,.route 2,.route 2],.fork [.fork [.short,.short,.route 4,
  .route 4,.route 4,.route 4],.fork [.short,.short,.route 29,.route 4,.route 4,.route 4,.route 4],.route 2,
  .route 2,.route 2,.route 2,.route 2,.route 2,.route 2],.fork [.fork [.short,.short,.route 68,.route 31,
  .route 4,.route 4,.route 4,.route 4],.route 1,.route 1,.route 1,.route 1,.route 1,.route 1,.route 1],.route 24,
  .route 0,.route 0,.route 0,.route 0,.route 0,
  .route 0]

theorem pass12x10 : start book 12 10 plan12x10 = true := by decide +kernel

def plan12x11 : Plan :=
  .fork [.fork [.short,.short,.fork [.short,.short,.route 3],.fork [.short,.short,.route 3,.route 3],
  .fork [.short,.short,.route 3,.route 3,.route 3],.fork [.short,.short,.route 3,.route 3,.route 3,.route 3],
  .fork [.fork [.short,.route 6],.route 28,.route 3,.route 3,.route 3],.fork [.fork [.short,.fork [.route 13],
  .route 6,.route 6],.route 28,.route 3,.route 3],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 7 (.link 6 (.link 4 (.leaf 82) (.leaf 1)) (.leaf 178)) (.leaf 211)) (.leaf 211)) (.leaf 1)) (.leaf 1)) (.leaf 0)),
  .route 40,.route 13],.fork [.fork [.route 58,
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 6 (.link 0 (.link 4 (.leaf 257) (.leaf 47)) (.leaf 250)) (.leaf 211)) (.leaf 6)) (.leaf 1)) (.leaf 1)) (.leaf 0))]],
  .route 40],.route 6],.route 28,.route 3],.fork [.fork [.fork [.fork [.fork [.route 110,.route 58],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 7 (.link 4 (.leaf 259) (.link 3 (.leaf 211) (.leaf 211))) (.leaf 276)) (.leaf 211)) (.leaf 1)) (.leaf 1)) (.leaf 0))]]]],
  .route 40],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 0 (.link 4 (.leaf 238) (.leaf 361)) (.leaf 352)) (.leaf 6)) (.leaf 1)) (.leaf 1)) (.leaf 0))]]]]]]]],
  .route 28],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 0 (.link 4 (.leaf 323) (.leaf 399)) (.leaf 212)) (.leaf 211)) (.leaf 1)) (.leaf 1)) (.leaf 0))]]]]]]]]]]]],
  .fork [.fork [.short,.short,.route 4],.fork [.short,.short,.route 4,.route 4],.fork [.short,.short,.route 3,
  .route 3,.route 3],.fork [.short,.short,.route 3,.route 3,.route 3,.route 3],.route 26,.route 26,.route 26,
  .route 26,.route 26,.route 26],.fork [.fork [.short,.short,.route 4,.route 4,.route 4],.route 1,.route 1,
  .route 1,.route 1,.route 1,.route 1,.route 1,.route 1],.fork [.fork [.short,.short,.route 31,.route 4,.route 4,
  .route 4,.route 4],.route 1,.route 1,.route 1,.route 1,.route 1,.route 1,.route 1],.route 0,.route 0,.route 0,
  .route 0,.route 0,.route 0,
  .route 0]

theorem pass12x11 : start book 12 11 plan12x11 = true := by decide +kernel

#print axioms pass12x11
end
end KiwiLean.S0047.FiniteCore.Prefix.FortySix
