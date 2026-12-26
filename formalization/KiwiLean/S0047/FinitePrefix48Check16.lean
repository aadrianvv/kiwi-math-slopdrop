import KiwiLean.S0047.FinitePrefix48Book

namespace KiwiLean.S0047.FiniteCore.Prefix.FortyEight
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan11x8 : Plan :=
  .fork [.fork [.fork [.fork [.short,
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 7 (.leaf 338) (.link 6 (.leaf 345) (.link 4 (.leaf 6) (.leaf 101)))) (.leaf 9)) (.leaf 0)) (.leaf 0)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 7 (.link 5 (.leaf 88) (.leaf 178)) (.link 4 (.leaf 6) (.leaf 98))) (.leaf 9)) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 7 (.link 6 (.leaf 297) (.link 4 (.leaf 101) (.leaf 94))) (.leaf 27)) (.leaf 9)) (.leaf 0)) (.leaf 0)) (.leaf 0))]],
  .fork [.fork [.route 50],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 7 (.link 5 (.leaf 177) (.leaf 94)) (.link 4 (.leaf 6) (.leaf 101))) (.leaf 9)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 7 (.link 6 (.leaf 401) (.leaf 128)) (.leaf 118)) (.leaf 118)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]],
  .fork [.short,.fork [.route 70],.fork [.route 70,.route 70],.fork [.route 42,.route 70,.route 70],
  .fork [.fork [.route 11,.route 42],.route 70],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 0 (.link 4 (.leaf 76) (.leaf 98)) (.link 4 (.leaf 66) (.leaf 276))) (.leaf 4)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]]],
  .route 2,.route 2,.route 2,.route 2,.route 2,.route 2],.fork [.fork [.short,.fork [.route 72],.fork [.route 72,
  .route 72],.fork [.route 44,.route 72,.route 72],.fork [.fork [.route 77],.fork [.route 12,.route 44],
  .route 72],.fork [.fork [.fork [.route 48],.route 77],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 0 (.link 4 (.leaf 76) (.leaf 98)) (.link 4 (.leaf 264) (.leaf 276))) (.leaf 1)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 0 (.link 4 (.leaf 88) (.leaf 84)) (.link 4 (.leaf 76) (.leaf 322))) (.leaf 1)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]]]],
  .route 18,.route 2,.route 2,.route 2,.route 2,.route 2],.fork [.fork [.fork [.route 7,.route 7,.route 7],
  .fork [.route 34,.route 7,.route 7,.route 7],.route 64,.route 64,.route 64,.route 64],.route 18,.route 2,
  .route 2,.route 2,.route 2],.fork [.fork [.fork [.fork [.route 74],.route 116,.route 7,.route 7,.route 7],
  .fork [.fork [.route 74,.route 74,.route 74],.route 34,.route 7,.route 7],.route 64,.route 64,.route 64],
  .route 18,.route 2,.route 2,.route 2],.route 56,.route 21,.route 21,.route 21],
  .fork [.fork [.fork [.fork [.route 78],.fork [.route 45,.fork [.route 49]],.fork [.route 45,.fork [.route 78],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 7 (.link 6 (.leaf 297) (.link 4 (.leaf 47) (.leaf 147))) (.leaf 13)) (.leaf 9)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]],
  .fork [.route 45,.fork [.route 45],.fork [.route 14,.route 78],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 7 (.leaf 350) (.link 6 (.leaf 401) (.link 3 (.leaf 9) (.leaf 9)))) (.leaf 9)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]],
  .fork [.fork [.route 13,.route 45],.fork [.fork [.route 49],.route 78],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 0 (.link 3 (.leaf 12) (.leaf 67)) (.link 4 (.leaf 264) (.leaf 276))) (.leaf 9)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]],
  .fork [.fork [.fork [.route 236,.route 80],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 6 (.link 5 (.leaf 391) (.leaf 6)) (.link 4 (.leaf 6) (.leaf 101))) (.leaf 276)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 0 (.link 3 (.leaf 12) (.leaf 67)) (.link 4 (.leaf 67) (.leaf 322))) (.leaf 9)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.leaf 18) (.link 0 (.link 3 (.leaf 6) (.leaf 433)) (.link 4 (.leaf 67) (.leaf 361)))) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]]]]],
  .fork [.fork [.route 45,.fork [.route 78],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 8 (.leaf 34) (.link 6 (.leaf 324) (.link 4 (.leaf 47) (.leaf 147)))) (.leaf 4)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]],
  .fork [.route 35,.route 35,.route 35,.route 35],.route 65,.route 65,.route 65,.route 65],.route 2,.route 2,
  .route 2,.route 2,.route 2],.fork [.fork [.fork [.route 36,.route 36,.route 36,.route 36],.fork [.route 41,
  .route 69,.route 36,.route 36,.route 36],.route 114,.route 114,.route 114,.route 114],.route 1,.route 1,
  .route 1,.route 1,.route 1],.route 16,.route 16,.route 16,.route 16,.route 16],
  .fork [.fork [.fork [.fork [.route 10,.route 71,.route 71,.route 71,.route 71],.fork [.fork [.route 10],
  .route 117,.route 71,.route 71,.route 71],.fork [.fork [.route 76,.route 10,.route 10],.route 117,.route 71,
  .route 71],.fork [.fork [.fork [.route 47,.route 14],.route 76,.route 10],.route 117,.route 71],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 8 (.link 4 (.leaf 88) (.leaf 276)) (.link 5 (.leaf 122) (.leaf 109))) (.leaf 5)) (.leaf 0)) (.leaf 0)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 8 (.link 5 (.leaf 88) (.leaf 177)) (.link 4 (.leaf 6) (.leaf 322))) (.leaf 3)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]],
  .route 47],.route 76],.route 117],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 8 (.link 4 (.leaf 88) (.leaf 98)) (.link 5 (.leaf 6) (.leaf 407))) (.leaf 5)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]]]]]]]],
  .route 17,.route 2,.route 2,.route 2,.route 2],.route 53,.route 0,.route 0,.route 0,.route 0],
  .fork [.fork [.fork [.fork [.fork [.route 13,.route 10,.route 10,.route 10],.fork [.fork [.route 14],.route 43,
  .route 10,.route 10],.route 71,.route 71,.route 71],.fork [.fork [.fork [.route 14,.route 14],.route 40,
  .route 10,.route 10],.route 68,.route 68,.route 68],.route 113,.route 113,.route 113],.route 17,.route 2,
  .route 2,.route 2],.route 15,.route 0,.route 0,.route 0],.route 52,.route 52,.route 52,
  .route 52]

theorem pass11x8 : start book 11 8 plan11x8 = true := by decide +kernel

def plan11x9 : Plan :=
  .fork [.fork [.fork [.short,.fork [.short,.fork [.route 42]],.route 2,.route 2,.route 2,.route 2,.route 2,
  .route 2,.route 2],.fork [.fork [.short,.fork [.route 44],.fork [.fork [.route 48]]],.fork [.short,.route 29,
  .route 29,.route 29],.route 2,.route 2,.route 2,.route 2,.route 2,.route 2],.fork [.fork [.short,.route 64,
  .route 64,.route 64,.route 64],.fork [.short,.fork [.route 6],.route 29,.route 29,.route 29,.route 29],
  .route 2,.route 2,.route 2,.route 2,.route 2],.fork [.fork [.fork [.route 7],.fork [.route 7,.route 7],
  .route 64,.route 64,.route 64,.route 64],.route 20,.route 2,.route 2,.route 2,.route 2],.route 56,.route 21,
  .route 21,.route 21,.route 21],.fork [.fork [.fork [.short,
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.link 0 (.leaf 297) (.leaf 371)) (.leaf 118)) (.leaf 13)) (.leaf 6)) (.leaf 0)) (.leaf 0))],
  .fork [.route 45,.fork [.route 49]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 395) (.link 4 (.leaf 101) (.leaf 94))) (.leaf 13)) (.leaf 6)) (.leaf 0)) (.leaf 0))]]]],
  .fork [.short,.route 65,.route 65,.route 65,.route 65],.route 2,.route 2,.route 2,.route 2,.route 2,.route 2],
  .fork [.fork [.short,.fork [.route 36],.fork [.route 36,.route 36],.fork [.route 41,.route 69,.route 36],
  .fork [.fork [.route 14,.route 41],.route 69],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 9 (.link 6 (.link 5 (.leaf 336) (.leaf 118)) (.leaf 276)) (.leaf 118)) (.leaf 1)) (.leaf 0)) (.leaf 0))]]]]]],
  .route 1,.route 1,.route 1,.route 1,.route 1,.route 1],.route 16,.route 16,.route 16,.route 16,.route 16,
  .route 16],.fork [.fork [.fork [.short,.fork [.route 71],.fork [.route 71,.route 71],.fork [.route 10,
  .route 71,.route 71],.fork [.fork [.route 10],.fork [.route 14,.route 43],.route 71],
  .fork [.fork [.fork [.route 47],.route 76],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 279) (.leaf 276)) (.link 3 (.leaf 6) (.leaf 67))) (.leaf 6)) (.leaf 3)) (.leaf 0)) (.leaf 0))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 7 (.leaf 113) (.link 7 (.leaf 94) (.link 4 (.leaf 94) (.leaf 322)))) (.leaf 3)) (.leaf 0)) (.leaf 0))]]]]]]],
  .route 17,.route 2,.route 2,.route 2,.route 2,.route 2],.fork [.fork [.fork [.route 36,.route 36,.route 36],
  .fork [.route 33,.route 33,.route 33,.route 33],.route 63,.route 63,.route 63,.route 63],.route 1,.route 1,
  .route 1,.route 1,.route 1],.route 0,.route 0,.route 0,.route 0,.route 0],
  .fork [.fork [.fork [.fork [.route 71,.route 71,.route 71,.route 71],.fork [.route 10,.route 68,.route 68,
  .route 68,.route 68],.route 113,.route 113,.route 113,.route 113],.route 17,.route 2,.route 2,.route 2,
  .route 2],.route 15,.route 0,.route 0,.route 0,.route 0],.route 52,.route 52,.route 52,.route 52,
  .route 52]

theorem pass11x9 : start book 11 9 plan11x9 = true := by decide +kernel

#print axioms pass11x9
end
end KiwiLean.S0047.FiniteCore.Prefix.FortyEight
