import KiwiLean.S0047.FinitePrefix48Book

namespace KiwiLean.S0047.FiniteCore.Prefix.FortyEight
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan12x11 : Plan :=
  .fork [.fork [.fork [.short,.short,.route 201],.fork [.short,.short,.route 4,.route 4],.fork [.short,.short,
  .route 3,.route 3,.route 3],.fork [.short,.short,.route 3,.route 3,.route 3,.route 3],.fork [.short,.short,
  .route 3,.route 3,.route 3,.route 3,.route 3],.route 21,.route 21,.route 21,.route 21,.route 21,.route 21],
  .fork [.fork [.short,.short,.route 24,.route 24,.route 24],.fork [.short,.short,.route 1,.route 1,.route 1,
  .route 1],.fork [.short,.short,.route 1,.route 1,.route 1,.route 1,.route 1],.fork [.short,.route 1,.route 1,
  .route 1,.route 1,.route 1,.route 1],.route 19,.route 19,.route 19,.route 19,.route 19,.route 19],
  .fork [.fork [.short,.short,.route 24,.route 24,.route 24,.route 24,.route 24],.fork [.short,.short,.route 1,
  .route 1,.route 1,.route 1,.route 1,.route 1],.route 0,.route 0,.route 0,.route 0,.route 0,.route 0,.route 0],
  .fork [.fork [.short,.fork [.short,.route 28],.route 58,.route 24,.route 24,.route 24,.route 24,.route 24],
  .route 15,.route 0,.route 0,.route 0,.route 0,.route 0,.route 0],.fork [.fork [.fork [.short,.route 62,
  .route 62,.route 62],.fork [.short,.route 28,.route 28,.route 28,.route 28],.route 58,.route 24,.route 24,
  .route 24,.route 24],.route 15,.route 0,.route 0,.route 0,.route 0,.route 0],
  .fork [.fork [.fork [.fork [.route 257],.fork [.route 68,.route 68],.route 62,.route 62,.route 62,.route 62],
  .route 110,.route 58,.route 24,.route 24,.route 24],.route 15,.route 0,.route 0,.route 0,.route 0],
  .fork [.fork [.fork [.fork [.route 10,.fork [.route 10],.fork [.route 43,.route 10],.fork [.fork [.route 197],
  .route 43],.route 257],.route 187,.route 62,.route 62,.route 62],.route 110,.route 58,.route 24,.route 24],
  .route 15,.route 0,.route 0,.route 0],.route 186,.route 186,.route 186,
  .route 186]

theorem pass12x11 : start book 12 11 plan12x11 = true := by decide +kernel

def plan12x12 : Plan :=
  .fork [.fork [.short,.short,.short,.fork [.short,.short,.route 3],.fork [.short,.short,.route 3,.route 3],
  .route 21,.route 21,.route 21,.route 21,.route 21,.route 21,.route 21],.fork [.short,.fork [.short,.short,
  .route 4],.fork [.short,.short,.route 3,.route 3],.fork [.short,.short,.route 3,.route 3,.route 3],.route 19,
  .route 19,.route 19,.route 19,.route 19,.route 19,.route 19],.fork [.fork [.short,.short,.route 252,
  .route 252],.fork [.short,.short,.route 4,.route 4,.route 4],.route 0,.route 0,.route 0,.route 0,.route 0,
  .route 0,.route 0,.route 0],.fork [.fork [.short,.short,.route 193,.route 193,.route 193,.route 193],
  .fork [.short,.short,.route 4,.route 4,.route 4,.route 4,.route 4],.route 0,.route 0,.route 0,.route 0,
  .route 0,.route 0,.route 0],.fork [.fork [.short,.short,.fork [.short,.route 5],.fork [.short,.route 5,
  .route 5],.fork [.short,.route 247,.route 5,.route 5],.route 193,.route 193,.route 193],.fork [.fork [.short,
  .route 62],.route 57,.route 23,.route 4,.route 4,.route 4,.route 4],.route 0,.route 0,.route 0,.route 0,
  .route 0,.route 0],.fork [.fork [.fork [.short,.route 62,.route 62],.fork [.short,.route 28,.route 28,
  .route 28],.fork [.short,.fork [.route 125],.route 5,.route 5,.route 5],.fork [.fork [.route 125,.route 125],
  .fork [.route 8,.route 194,.route 125],.route 5,.route 5],.route 244,.route 193,.route 193],
  .fork [.fork [.short,.route 62,.route 62,.route 62,.route 62],.route 57,.route 23,.route 4,.route 4,.route 4],
  .route 0,.route 0,.route 0,.route 0,.route 0],.fork [.fork [.fork [.short,.fork [.route 256],.route 62,
  .route 62,.route 62,.route 62],.fork [.fork [.route 195,.route 195],.fork [.route 8,.route 195,.route 195],
  .route 28,.route 28,.route 28],.route 191,.route 191,.route 191,.route 191],.route 109,.route 0,.route 0,
  .route 0,.route 0],.fork [.fork [.fork [.fork [.route 192,.route 192,.route 192,.route 192],
  .fork [.fork [.route 10],.route 192,.route 192,.route 192],.route 62,.route 62,.route 62],
  .fork [.fork [.fork [.route 10,.route 10],.route 192,.route 192,.route 192],.fork [.fork [.fork [.route 224],
  .route 8,.route 8],.route 192,.route 192],.route 28,.route 28],.route 191,.route 191,.route 191],.route 109,
  .route 0,.route 0,.route 0],.fork [.fork [.fork [.fork [.fork [.route 270,.fork [.route 270],.route 10,
  .route 10],.route 192,.route 192,.route 192],.fork [.fork [.fork [.route 235,.route 269,.route 259],.route 40,
  .route 10],.route 192,.route 192],.route 62,.route 62],.route 242,.route 191,.route 191],.route 109,.route 0,
  .route 0],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 146) (.leaf 3)) (.leaf 423)) (.leaf 5)) (.leaf 5)) (.leaf 5)),
  reserve0,reserve0],.route 268,.route 268],.route 267,.route 10],.route 192,.route 192],reserve0,.route 62],
  .route 242,.route 191],.route 109,.route 0],.route 266,
  .route 266]

theorem pass12x12 : start book 12 12 plan12x12 = true := by decide +kernel

def plan13x8 : Plan :=
  .fork [.fork [.fork [.fork [.short,.fork [.route 122],.fork [.fork [.route 123]]],.fork [.short,.route 115,
  .route 115,.route 115],.route 2,.route 2,.route 2,.route 2,.route 2,.route 2],.fork [.fork [.short,.route 189,
  .route 189,.route 189,.route 189],.route 18,.route 2,.route 2,.route 2,.route 2,.route 2],.route 54,.route 54,
  .route 54,.route 21,.route 21,.route 21],.fork [.fork [.fork [.short,.fork [.route 119],.fork [.route 119,
  .route 119],.fork [.route 45,.route 190,.route 119],.fork [.fork [.route 14,.route 121],.route 190],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 0 (.link 5 (.leaf 104) (.leaf 113)) (.link 4 (.leaf 201) (.link 0 (.leaf 101) (.leaf 276)))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]]],
  .route 55,.route 2,.route 2,.route 2,.route 2,.route 2],.route 108,.route 16,.route 16,.route 16,.route 16,
  .route 16],.fork [.fork [.fork [.fork [.route 71,.route 71,.route 71],.fork [.route 117,.route 71,.route 71,
  .route 71],.route 188,.route 188,.route 188,.route 188],.route 17,.route 2,.route 2,.route 2,.route 2],
  .route 53,.route 0,.route 0,.route 0,.route 0],.route 107,.route 52,.route 52,.route 52,
  .route 52]

theorem pass13x8 : start book 13 8 plan13x8 = true := by decide +kernel

def plan13x9 : Plan :=
  .fork [.fork [.fork [.short,.short,.route 2,.route 2,.route 2,.route 2,.route 2,.route 2],.fork [.short,
  .route 18,.route 2,.route 2,.route 2,.route 2,.route 2,.route 2],.route 54,.route 54,.route 54,.route 21,
  .route 21,.route 21,.route 21],.fork [.fork [.fork [.short,.fork [.route 121]],.route 55,.route 2,.route 2,
  .route 2,.route 2,.route 2,.route 2],.fork [.fork [.short,.route 114,.route 114,.route 114],.route 1,.route 1,
  .route 1,.route 1,.route 1,.route 1],.route 16,.route 16,.route 16,.route 16,.route 16,.route 16],
  .fork [.fork [.fork [.short,.route 188,.route 188,.route 188,.route 188],.route 17,.route 2,.route 2,.route 2,
  .route 2,.route 2],.route 53,.route 0,.route 0,.route 0,.route 0,.route 0],.route 107,.route 52,.route 52,
  .route 52,.route 52,
  .route 52]

theorem pass13x9 : start book 13 9 plan13x9 = true := by decide +kernel

def plan13x10 : Plan :=
  .fork [.fork [.fork [.short,.short,.route 2,.route 2,.route 2],.fork [.short,.short,.route 2,.route 2,.route 2,
  .route 2],.fork [.short,.short,.route 2,.route 2,.route 2,.route 2,.route 2],.fork [.short,.route 18,.route 2,
  .route 2,.route 2,.route 2,.route 2],.route 56,.route 21,.route 21,.route 21,.route 21,.route 21],
  .fork [.fork [.short,.short,.route 2,.route 2,.route 2,.route 2,.route 2],.fork [.short,.short,.route 1,
  .route 1,.route 1,.route 1,.route 1,.route 1],.route 16,.route 16,.route 16,.route 16,.route 16,.route 16,
  .route 16],.fork [.fork [.short,.route 17,.route 2,.route 2,.route 2,.route 2,.route 2,.route 2],.route 53,
  .route 0,.route 0,.route 0,.route 0,.route 0,.route 0],.fork [.fork [.fork [.short,.route 113,.route 113,
  .route 113],.route 17,.route 2,.route 2,.route 2,.route 2,.route 2],.route 15,.route 0,.route 0,.route 0,
  .route 0,.route 0],.route 52,.route 52,.route 52,.route 52,.route 52,
  .route 52]

theorem pass13x10 : start book 13 10 plan13x10 = true := by decide +kernel

def plan13x11 : Plan :=
  .fork [.fork [.short,.fork [.short,.short,.route 2],.fork [.short,.short,.route 2,.route 2],.fork [.short,
  .short,.route 2,.route 2,.route 2],.route 56,.route 21,.route 21,.route 21,.route 21,.route 21,.route 21],
  .fork [.fork [.short,.short,.route 2,.route 2],.fork [.short,.short,.route 1,.route 1,.route 1],.route 16,
  .route 16,.route 16,.route 16,.route 16,.route 16,.route 16,.route 16],.fork [.fork [.short,.short,.route 2,
  .route 2,.route 2,.route 2],.fork [.short,.short,.route 1,.route 1,.route 1,.route 1,.route 1],.route 0,
  .route 0,.route 0,.route 0,.route 0,.route 0,.route 0],.fork [.fork [.short,.short,.route 2,.route 2,.route 2,
  .route 2,.route 2,.route 2],.route 15,.route 0,.route 0,.route 0,.route 0,.route 0,.route 0],.route 52,
  .route 52,.route 52,.route 52,.route 52,.route 52,
  .route 52]

theorem pass13x11 : start book 13 11 plan13x11 = true := by decide +kernel

def plan13x12 : Plan :=
  .fork [.fork [.short,.short,.short,.fork [.short,.short,.route 3],.route 21,.route 21,.route 21,.route 21,
  .route 21,.route 21,.route 21],.fork [.short,.short,.fork [.short,.short,.route 1],.fork [.short,.short,
  .route 1,.route 1],.route 19,.route 19,.route 19,.route 19,.route 19,.route 19,.route 19],.fork [.fork [.short,
  .short,.route 24],.fork [.short,.short,.route 1,.route 1],.route 0,.route 0,.route 0,.route 0,.route 0,
  .route 0,.route 0,.route 0],.fork [.fork [.short,.short,.route 24,.route 24,.route 24],.route 15,.route 0,
  .route 0,.route 0,.route 0,.route 0,.route 0,.route 0],.fork [.fork [.short,.short,.route 24,.route 24,
  .route 24,.route 24,.route 24],.route 15,.route 0,.route 0,.route 0,.route 0,.route 0,.route 0],
  .fork [.fork [.fork [.short,.route 62],.route 110,.route 58,.route 24,.route 24,.route 24,.route 24],.route 15,
  .route 0,.route 0,.route 0,.route 0,.route 0],.fork [.fork [.fork [.short,.route 62,.route 62,.route 62,
  .route 62],.route 110,.route 58,.route 24,.route 24,.route 24],.route 15,.route 0,.route 0,.route 0,.route 0],
  .route 186,.route 186,.route 186,.route 186,
  .route 186]

theorem pass13x12 : start book 13 12 plan13x12 = true := by decide +kernel

#print axioms pass13x12
end
end KiwiLean.S0047.FiniteCore.Prefix.FortyEight
