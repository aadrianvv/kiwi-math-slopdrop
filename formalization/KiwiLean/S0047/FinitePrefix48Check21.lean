import KiwiLean.S0047.FinitePrefix48Book

namespace KiwiLean.S0047.FiniteCore.Prefix.FortyEight
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan13x13 : Plan :=
  .fork [.fork [.short,.short,.short,.route 21,.route 21,.route 21,.route 21,.route 21,.route 21],.fork [.short,
  .short,.short,.route 19,.route 19,.route 19,.route 19,.route 19,.route 19,.route 19],.fork [.short,.short,
  .short,.route 0,.route 0,.route 0,.route 0,.route 0,.route 0,.route 0,.route 0],.fork [.short,.fork [.short,
  .short,.route 4],.route 0,.route 0,.route 0,.route 0,.route 0,.route 0,.route 0,.route 0],.fork [.fork [.short,
  .short,.route 193,.route 193],.fork [.short,.short,.route 4,.route 4,.route 4],.route 0,.route 0,.route 0,
  .route 0,.route 0,.route 0,.route 0],.fork [.fork [.short,.short,.route 244,.route 193,.route 193,.route 193],
  .fork [.short,.short,.route 23,.route 4,.route 4,.route 4,.route 4],.route 0,.route 0,.route 0,.route 0,
  .route 0,.route 0],.fork [.fork [.short,.fork [.short,.route 28],.route 191,.route 191,.route 191,.route 191,
  .route 191],.route 109,.route 0,.route 0,.route 0,.route 0,.route 0],.fork [.fork [.fork [.short,.route 62,
  .route 62,.route 62],.fork [.short,.fork [.route 192],.route 28,.route 28,.route 28],.route 191,.route 191,
  .route 191,.route 191],.route 109,.route 0,.route 0,.route 0,.route 0],.fork [.fork [.fork [.fork [.route 192,
  .route 192],.fork [.route 192,.route 192,.route 192],.route 62,.route 62,.route 62],.route 242,.route 191,
  .route 191,.route 191],.route 109,.route 0,.route 0,.route 0],.fork [.fork [.fork [.fork [.fork [.route 10,
  .route 10],.route 192,.route 192,.route 192],.fork [.fork [.fork [.route 259],.route 40,.route 10],.route 192,
  .route 192],.route 62,.route 62],.route 242,.route 191,.route 191],.route 109,.route 0,.route 0],.route 266,
  .route 266,
  .route 266]

theorem pass13x13 : start book 13 13 plan13x13 = true := by decide +kernel

def plan14x9 : Plan :=
  .fork [.fork [.fork [.short,.short,.route 2,.route 2,.route 2,.route 2,.route 2],.fork [.short,.short,.route 2,
  .route 2,.route 2,.route 2,.route 2,.route 2],.route 54,.route 54,.route 54,.route 21,.route 21,.route 21,
  .route 21],.fork [.fork [.short,.route 55,.route 2,.route 2,.route 2,.route 2,.route 2,.route 2],.route 108,
  .route 16,.route 16,.route 16,.route 16,.route 16,.route 16],.fork [.fork [.fork [.short,.route 188,.route 188,
  .route 188],.route 17,.route 2,.route 2,.route 2,.route 2,.route 2],.route 53,.route 0,.route 0,.route 0,
  .route 0,.route 0],.route 107,.route 52,.route 52,.route 52,.route 52,
  .route 52]

theorem pass14x9 : start book 14 9 plan14x9 = true := by decide +kernel

def plan14x10 : Plan :=
  .fork [.fork [.fork [.short,.short,.route 2,.route 2],.fork [.short,.short,.route 2,.route 2,.route 2],
  .route 54,.route 54,.route 54,.route 21,.route 21,.route 21,.route 21,.route 21],.fork [.fork [.short,.short,
  .route 2,.route 2,.route 2,.route 2],.fork [.short,.short,.route 1,.route 1,.route 1,.route 1,.route 1],
  .route 16,.route 16,.route 16,.route 16,.route 16,.route 16,.route 16],.fork [.fork [.short,.short,.route 2,
  .route 2,.route 2,.route 2,.route 2,.route 2],.route 53,.route 0,.route 0,.route 0,.route 0,.route 0,.route 0],
  .route 107,.route 52,.route 52,.route 52,.route 52,.route 52,
  .route 52]

theorem pass14x10 : start book 14 10 plan14x10 = true := by decide +kernel

def plan14x11 : Plan :=
  .fork [.fork [.short,.short,.fork [.short,.short,.route 2],.fork [.short,.short,.route 2,.route 2],.route 56,
  .route 21,.route 21,.route 21,.route 21,.route 21,.route 21],.fork [.fork [.short,.short,.route 2],
  .fork [.short,.short,.route 1,.route 1],.route 16,.route 16,.route 16,.route 16,.route 16,.route 16,.route 16,
  .route 16],.fork [.fork [.short,.short,.route 2,.route 2,.route 2],.route 53,.route 0,.route 0,.route 0,
  .route 0,.route 0,.route 0,.route 0],.fork [.fork [.short,.short,.route 2,.route 2,.route 2,.route 2,.route 2],
  .route 15,.route 0,.route 0,.route 0,.route 0,.route 0,.route 0],.route 52,.route 52,.route 52,.route 52,
  .route 52,.route 52,
  .route 52]

theorem pass14x11 : start book 14 11 plan14x11 = true := by decide +kernel

def plan14x12 : Plan :=
  .fork [.fork [.short,.short,.short,.route 21,.route 21,.route 21,.route 21,.route 21,.route 21,.route 21],
  .fork [.short,.short,.short,.route 16,.route 16,.route 16,.route 16,.route 16,.route 16,.route 16,.route 16],
  .fork [.short,.fork [.short,.short,.route 1],.route 0,.route 0,.route 0,.route 0,.route 0,.route 0,.route 0,
  .route 0],.fork [.fork [.short,.short,.route 2,.route 2],.route 15,.route 0,.route 0,.route 0,.route 0,
  .route 0,.route 0,.route 0],.route 52,.route 52,.route 52,.route 52,.route 52,.route 52,.route 52,
  .route 52]

theorem pass14x12 : start book 14 12 plan14x12 = true := by decide +kernel

def plan14x13 : Plan :=
  .fork [.fork [.short,.short,.short,.route 21,.route 21,.route 21,.route 21,.route 21],.fork [.short,.short,
  .short,.route 19,.route 19,.route 19,.route 19,.route 19,.route 19],.fork [.short,.short,.short,.route 0,
  .route 0,.route 0,.route 0,.route 0,.route 0,.route 0],.fork [.short,.short,.route 0,.route 0,.route 0,
  .route 0,.route 0,.route 0,.route 0,.route 0],.fork [.fork [.short,.short,.route 24],.route 15,.route 0,
  .route 0,.route 0,.route 0,.route 0,.route 0,.route 0],.fork [.fork [.short,.short,.route 24,.route 24,
  .route 24],.route 15,.route 0,.route 0,.route 0,.route 0,.route 0,.route 0],.fork [.fork [.short,.short,
  .route 58,.route 24,.route 24,.route 24,.route 24],.route 15,.route 0,.route 0,.route 0,.route 0,.route 0],
  .route 186,.route 186,.route 186,.route 186,.route 186,
  .route 186]

theorem pass14x13 : start book 14 13 plan14x13 = true := by decide +kernel

def plan14x14 : Plan :=
  .fork [.fork [.short,.short,.short,.route 21,.route 21,.route 21],.fork [.short,.short,.short,.route 19,
  .route 19,.route 19,.route 19],.fork [.short,.short,.short,.route 0,.route 0,.route 0,.route 0,.route 0],
  .fork [.short,.short,.short,.route 0,.route 0,.route 0,.route 0,.route 0,.route 0],.fork [.short,.short,.short,
  .route 0,.route 0,.route 0,.route 0,.route 0,.route 0,.route 0],.fork [.short,.fork [.short,.short,.route 4],
  .route 0,.route 0,.route 0,.route 0,.route 0,.route 0,.route 0],.fork [.fork [.short,.short,.route 191,
  .route 191],.route 109,.route 0,.route 0,.route 0,.route 0,.route 0,.route 0],.fork [.fork [.short,.short,
  .route 191,.route 191,.route 191,.route 191],.route 109,.route 0,.route 0,.route 0,.route 0,.route 0],
  .fork [.fork [.fork [.short,.route 62],.route 242,.route 191,.route 191,.route 191,.route 191],.route 109,
  .route 0,.route 0,.route 0,.route 0],.fork [.fork [.fork [.short,.fork [.route 192],.route 62,.route 62,
  .route 62],.route 242,.route 191,.route 191,.route 191],.route 109,.route 0,.route 0,.route 0],.route 266,
  .route 266,.route 266,
  .route 266]

theorem pass14x14 : start book 14 14 plan14x14 = true := by decide +kernel

def plan15x10 : Plan :=
  .fork [.fork [.fork [.short,.short,.route 2],.fork [.short,.short,.route 2,.route 2],.route 54,.route 54,
  .route 54,.route 21,.route 21,.route 21,.route 21,.route 21],.fork [.fork [.short,.short,.route 2,.route 2,
  .route 2],.route 108,.route 16,.route 16,.route 16,.route 16,.route 16,.route 16,.route 16],
  .fork [.fork [.short,.short,.route 2,.route 2,.route 2,.route 2,.route 2],.route 53,.route 0,.route 0,.route 0,
  .route 0,.route 0,.route 0],.route 107,.route 52,.route 52,.route 52,.route 52,.route 52,
  .route 52]

theorem pass15x10 : start book 15 10 plan15x10 = true := by decide +kernel

def plan15x11 : Plan :=
  .fork [.fork [.short,.short,.short,.route 54,.route 54,.route 21,.route 21,.route 21,.route 21,.route 21,
  .route 21],.fork [.short,.fork [.short,.short,.route 1],.route 16,.route 16,.route 16,.route 16,.route 16,
  .route 16,.route 16,.route 16],.fork [.fork [.short,.short,.route 2,.route 2],.route 53,.route 0,.route 0,
  .route 0,.route 0,.route 0,.route 0,.route 0],.route 107,.route 52,.route 52,.route 52,.route 52,.route 52,
  .route 52,
  .route 52]

theorem pass15x11 : start book 15 11 plan15x11 = true := by decide +kernel

def plan15x12 : Plan :=
  .fork [.fork [.short,.short,.short,.route 21,.route 21,.route 21,.route 21,.route 21,.route 21],.fork [.short,
  .short,.short,.route 16,.route 16,.route 16,.route 16,.route 16,.route 16,.route 16],.fork [.short,.short,
  .route 0,.route 0,.route 0,.route 0,.route 0,.route 0,.route 0,.route 0],.fork [.fork [.short,.short,.route 2],
  .route 15,.route 0,.route 0,.route 0,.route 0,.route 0,.route 0,.route 0],.route 52,.route 52,.route 52,
  .route 52,.route 52,.route 52,.route 52,
  .route 52]

theorem pass15x12 : start book 15 12 plan15x12 = true := by decide +kernel

def plan15x13 : Plan :=
  .fork [.fork [.short,.short,.short,.route 21,.route 21,.route 21,.route 21],.fork [.short,.short,.short,
  .route 16,.route 16,.route 16,.route 16,.route 16],.fork [.short,.short,.short,.route 0,.route 0,.route 0,
  .route 0,.route 0,.route 0],.fork [.short,.short,.short,.route 0,.route 0,.route 0,.route 0,.route 0,.route 0,
  .route 0],.route 52,.route 52,.route 52,.route 52,.route 52,.route 52,.route 52,.route 52,
  .route 52]

theorem pass15x13 : start book 15 13 plan15x13 = true := by decide +kernel

def plan15x14 : Plan :=
  .fork [.fork [.short,.short,.short,.route 21,.route 21],.fork [.short,.short,.short,.route 19,.route 19,
  .route 19],.fork [.short,.short,.short,.route 0,.route 0,.route 0,.route 0],.fork [.short,.short,.short,
  .route 0,.route 0,.route 0,.route 0,.route 0],.fork [.short,.short,.short,.route 0,.route 0,.route 0,.route 0,
  .route 0,.route 0],.fork [.short,.short,.route 0,.route 0,.route 0,.route 0,.route 0,.route 0,.route 0],
  .fork [.fork [.short,.short,.route 24],.route 15,.route 0,.route 0,.route 0,.route 0,.route 0,.route 0],
  .route 186,.route 186,.route 186,.route 186,.route 186,.route 186,
  .route 186]

theorem pass15x14 : start book 15 14 plan15x14 = true := by decide +kernel

def plan15x15 : Plan :=
  .fork [.short,.fork [.short,.short,.short,.route 19],.fork [.short,.short,.short,.route 0,.route 0],
  .fork [.short,.short,.short,.route 0,.route 0,.route 0],.fork [.short,.short,.short,.route 0,.route 0,.route 0,
  .route 0],.fork [.short,.short,.short,.route 0,.route 0,.route 0,.route 0,.route 0],.fork [.short,.short,
  .short,.route 0,.route 0,.route 0,.route 0,.route 0,.route 0],.fork [.short,.route 109,.route 0,.route 0,
  .route 0,.route 0,.route 0,.route 0],.fork [.fork [.short,.short,.route 191,.route 191],.route 109,.route 0,
  .route 0,.route 0,.route 0,.route 0],.fork [.fork [.short,.short,.route 191,.route 191,.route 191,.route 191],
  .route 109,.route 0,.route 0,.route 0,.route 0],.route 266,.route 266,.route 266,.route 266,
  .route 266]

theorem pass15x15 : start book 15 15 plan15x15 = true := by decide +kernel

def plan16x11 : Plan :=
  .fork [.fork [.short,.short,.short,.route 54,.route 21,.route 21,.route 21,.route 21,.route 21,.route 21],
  .fork [.short,.short,.route 16,.route 16,.route 16,.route 16,.route 16,.route 16,.route 16,.route 16],
  .fork [.fork [.short,.short,.route 2],.route 53,.route 0,.route 0,.route 0,.route 0,.route 0,.route 0,
  .route 0],.route 107,.route 52,.route 52,.route 52,.route 52,.route 52,.route 52,
  .route 52]

theorem pass16x11 : start book 16 11 plan16x11 = true := by decide +kernel

def plan16x12 : Plan :=
  .fork [.fork [.short,.short,.short,.route 21,.route 21,.route 21,.route 21,.route 21],.fork [.short,.short,
  .short,.route 16,.route 16,.route 16,.route 16,.route 16,.route 16],.fork [.short,.short,.short,.route 0,
  .route 0,.route 0,.route 0,.route 0,.route 0,.route 0],.route 107,.route 52,.route 52,.route 52,.route 52,
  .route 52,.route 52,.route 52,
  .route 52]

theorem pass16x12 : start book 16 12 plan16x12 = true := by decide +kernel

#print axioms pass16x12
end
end KiwiLean.S0047.FiniteCore.Prefix.FortyEight
