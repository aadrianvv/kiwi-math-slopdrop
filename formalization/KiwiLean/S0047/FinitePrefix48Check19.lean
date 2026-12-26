import KiwiLean.S0047.FinitePrefix48Book

namespace KiwiLean.S0047.FiniteCore.Prefix.FortyEight
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan12x7 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.route 122],.fork [.route 79,.fork [.route 81]],.fork [.route 79,
  .fork [.route 122],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 0 (.link 6 (.link 0 (.link 3 (.leaf 262) (.leaf 0)) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 47)) (.leaf 293)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]],
  .fork [.route 79,.fork [.route 79],.fork [.route 14,.route 122],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 0 (.link 6 (.link 5 (.leaf 297) (.leaf 215)) (.leaf 92)) (.link 3 (.leaf 6) (.link 0 (.leaf 6) (.leaf 9)))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]],
  .fork [.fork [.route 14,.route 79],.fork [.fork [.route 81],.route 122],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 0 (.link 5 (.leaf 104) (.leaf 113)) (.link 4 (.link 0 (.leaf 318) (.leaf 276)) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]],
  .fork [.fork [.fork [.route 263,.route 123],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 0 (.link 5 (.leaf 104) (.leaf 113)) (.link 4 (.link 0 (.leaf 319) (.leaf 276)) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 0 (.link 5 (.leaf 104) (.leaf 113)) (.link 4 (.link 0 (.leaf 271) (.leaf 322)) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 0 (.link 5 (.leaf 104) (.leaf 113)) (.link 4 (.link 0 (.leaf 88) (.leaf 361)) (.leaf 0))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]]]]],
  .fork [.fork [.route 79,.fork [.route 122],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 0 (.link 0 (.link 4 (.leaf 145) (.leaf 218)) (.link 3 (.leaf 9) (.link 0 (.leaf 9) (.leaf 47)))) (.leaf 4)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]],
  .fork [.route 70,.route 70,.route 70,.route 70],.route 115,.route 115,.route 115,.route 115],.route 2,.route 2,
  .route 2,.route 2,.route 2],.fork [.fork [.fork [.route 72,.route 72,.route 72,.route 72],.fork [.route 77,
  .route 118,.route 72,.route 72,.route 72],.route 189,.route 189,.route 189,.route 189],.route 18,.route 2,
  .route 2,.route 2,.route 2],.route 54,.route 54,.route 54,.route 21,.route 21],
  .fork [.fork [.fork [.fork [.route 45,.route 119,.route 119,.route 119,.route 119],.fork [.fork [.route 45],
  .route 190,.route 119,.route 119,.route 119],.fork [.fork [.route 121,.route 45,.route 45],.route 190,
  .route 119,.route 119],.fork [.fork [.fork [.route 80,.route 14],.route 121,.route 45],.route 190,.route 119],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 0 (.link 5 (.leaf 113) (.leaf 109)) (.link 4 (.leaf 201) (.link 0 (.leaf 101) (.leaf 276)))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 0 (.link 3 (.leaf 12) (.leaf 67)) (.link 6 (.leaf 395) (.link 5 (.leaf 0) (.leaf 330)))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]],
  .route 80],.route 121],.route 190],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 0 (.leaf 350) (.link 6 (.link 4 (.leaf 6) (.leaf 101)) (.link 5 (.leaf 0) (.leaf 407)))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]]]]]]]],
  .route 55,.route 2,.route 2,.route 2,.route 2],.route 108,.route 16,.route 16,.route 16,.route 16],
  .fork [.fork [.fork [.fork [.fork [.route 13,.route 10,.route 10,.route 10],.fork [.fork [.route 14],.route 43,
  .route 10,.route 10],.route 71,.route 71,.route 71],.fork [.fork [.fork [.route 14,.route 14],.route 76,
  .route 10,.route 10],.route 117,.route 71,.route 71],.route 188,.route 188,.route 188],.route 17,.route 2,
  .route 2,.route 2],.route 53,.route 0,.route 0,.route 0],.route 107,.route 52,.route 52,
  .route 52]

theorem pass12x7 : start book 12 7 plan12x7 = true := by decide +kernel

def plan12x8 : Plan :=
  .fork [.fork [.fork [.fork [.short,
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 338) (.leaf 345)) (.leaf 128)) (.leaf 118)) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))],
  .fork [.route 79,.fork [.route 81]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 0 (.link 6 (.leaf 395) (.link 5 (.leaf 6) (.leaf 118))) (.link 3 (.leaf 6) (.leaf 433))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]],
  .fork [.short,.route 115,.route 115,.route 115,.route 115],.route 2,.route 2,.route 2,.route 2,.route 2,
  .route 2],.fork [.fork [.short,.fork [.route 72],.fork [.route 72,.route 72],.fork [.route 77,.route 118,
  .route 72],.fork [.fork [.route 14,.route 77],.route 118],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 0 (.link 4 (.leaf 76) (.leaf 80)) (.link 5 (.leaf 104) (.leaf 389))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]]],
  .route 18,.route 2,.route 2,.route 2,.route 2,.route 2],.route 54,.route 54,.route 54,.route 21,.route 21,
  .route 21],.fork [.fork [.fork [.short,.fork [.route 119],.fork [.route 119,.route 119],.fork [.route 45,
  .route 119,.route 119],.fork [.fork [.route 45],.fork [.route 14,.route 78],.route 119],
  .fork [.fork [.fork [.route 80],.route 121],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 0 (.link 4 (.leaf 76) (.leaf 98)) (.link 4 (.leaf 264) (.leaf 276))) (.leaf 201)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 0 (.link 5 (.leaf 104) (.leaf 113)) (.link 4 (.leaf 309) (.leaf 322))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]]]],
  .route 55,.route 2,.route 2,.route 2,.route 2,.route 2],.fork [.fork [.fork [.route 36,.route 36,.route 36],
  .fork [.route 69,.route 36,.route 36,.route 36],.route 114,.route 114,.route 114,.route 114],.route 1,.route 1,
  .route 1,.route 1,.route 1],.route 16,.route 16,.route 16,.route 16,.route 16],
  .fork [.fork [.fork [.fork [.route 71,.route 71,.route 71,.route 71],.fork [.route 10,.route 117,.route 71,
  .route 71,.route 71],.route 188,.route 188,.route 188,.route 188],.route 17,.route 2,.route 2,.route 2,
  .route 2],.route 53,.route 0,.route 0,.route 0,.route 0],.route 107,.route 52,.route 52,.route 52,
  .route 52]

theorem pass12x8 : start book 12 8 plan12x8 = true := by decide +kernel

def plan12x9 : Plan :=
  .fork [.fork [.fork [.short,.short,.route 2,.route 2,.route 2,.route 2,.route 2,.route 2,.route 2],
  .fork [.fork [.short,.fork [.route 77]],.route 18,.route 2,.route 2,.route 2,.route 2,.route 2,.route 2],
  .fork [.fork [.short,.route 64,.route 64,.route 64],.route 18,.route 2,.route 2,.route 2,.route 2,.route 2],
  .fork [.fork [.short,.fork [.route 7],.route 64,.route 64,.route 64,.route 64],.route 18,.route 2,.route 2,
  .route 2,.route 2],.route 56,.route 21,.route 21,.route 21,.route 21],.fork [.fork [.fork [.short,
  .fork [.route 78],.fork [.fork [.route 80]]],.fork [.short,.route 65,.route 65,.route 65],.route 2,.route 2,
  .route 2,.route 2,.route 2,.route 2],.fork [.fork [.short,.route 114,.route 114,.route 114,.route 114],
  .route 1,.route 1,.route 1,.route 1,.route 1,.route 1],.route 16,.route 16,.route 16,.route 16,.route 16,
  .route 16],.fork [.fork [.fork [.short,.fork [.route 71],.fork [.route 71,.route 71],.fork [.route 10,
  .route 117,.route 71],.fork [.fork [.route 14,.route 76],.route 117],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 8 (.link 5 (.leaf 104) (.leaf 122)) (.link 4 (.leaf 88) (.leaf 276))) (.leaf 5)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]]],
  .route 17,.route 2,.route 2,.route 2,.route 2,.route 2],.route 53,.route 0,.route 0,.route 0,.route 0,
  .route 0],.fork [.fork [.fork [.fork [.route 71,.route 71,.route 71],.fork [.route 68,.route 68,.route 68,
  .route 68],.route 113,.route 113,.route 113,.route 113],.route 17,.route 2,.route 2,.route 2,.route 2],
  .route 15,.route 0,.route 0,.route 0,.route 0],.route 52,.route 52,.route 52,.route 52,
  .route 52]

theorem pass12x9 : start book 12 9 plan12x9 = true := by decide +kernel

def plan12x10 : Plan :=
  .fork [.fork [.fork [.short,.short,.route 2,.route 2,.route 2,.route 2],.fork [.short,.short,.route 2,.route 2,
  .route 2,.route 2,.route 2],.fork [.short,.short,.route 2,.route 2,.route 2,.route 2,.route 2,.route 2],
  .fork [.fork [.short,.route 64],.route 20,.route 2,.route 2,.route 2,.route 2,.route 2],.route 56,.route 21,
  .route 21,.route 21,.route 21,.route 21],.fork [.fork [.short,.short,.route 2,.route 2,.route 2,.route 2,
  .route 2,.route 2],.fork [.short,.route 1,.route 1,.route 1,.route 1,.route 1,.route 1,.route 1],.route 16,
  .route 16,.route 16,.route 16,.route 16,.route 16,.route 16],.fork [.fork [.fork [.short,.fork [.route 76]],
  .route 17,.route 2,.route 2,.route 2,.route 2,.route 2,.route 2],.fork [.fork [.short,.route 63,.route 63,
  .route 63],.route 1,.route 1,.route 1,.route 1,.route 1,.route 1],.route 0,.route 0,.route 0,.route 0,.route 0,
  .route 0],.fork [.fork [.fork [.short,.route 113,.route 113,.route 113,.route 113],.route 17,.route 2,.route 2,
  .route 2,.route 2,.route 2],.route 15,.route 0,.route 0,.route 0,.route 0,.route 0],.route 52,.route 52,
  .route 52,.route 52,.route 52,
  .route 52]

theorem pass12x10 : start book 12 10 plan12x10 = true := by decide +kernel

#print axioms pass12x10
end
end KiwiLean.S0047.FiniteCore.Prefix.FortyEight
