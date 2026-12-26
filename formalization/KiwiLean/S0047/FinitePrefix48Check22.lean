import KiwiLean.S0047.FinitePrefix48Book

namespace KiwiLean.S0047.FiniteCore.Prefix.FortyEight
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan16x13 : Plan :=
  .fork [.fork [.short,.short,.short,.route 21,.route 21,.route 21],.fork [.short,.short,.short,.route 16,
  .route 16,.route 16,.route 16],.fork [.short,.short,.short,.route 0,.route 0,.route 0,.route 0,.route 0],
  .fork [.short,.short,.short,.route 0,.route 0,.route 0,.route 0,.route 0,.route 0],.route 52,.route 52,
  .route 52,.route 52,.route 52,.route 52,.route 52,.route 52,
  .route 52]

theorem pass16x13 : start book 16 13 plan16x13 = true := by decide +kernel

def plan16x14 : Plan :=
  .fork [.fork [.short,.short,.short,.route 21],.fork [.short,.short,.short,.route 16,.route 16],.fork [.short,
  .short,.short,.route 0,.route 0,.route 0],.fork [.short,.short,.short,.route 0,.route 0,.route 0,.route 0],
  .route 52,.route 52,.route 52,.route 52,.route 52,.route 52,.route 52,.route 52,.route 52,
  .route 52]

theorem pass16x14 : start book 16 14 plan16x14 = true := by decide +kernel

def plan16x15 : Plan :=
  .fork [.short,.short,.fork [.short,.short,.short,.route 0],.fork [.short,.short,.short,.route 0,.route 0],
  .fork [.short,.short,.short,.route 0,.route 0,.route 0],.fork [.short,.short,.short,.route 0,.route 0,.route 0,
  .route 0],.fork [.short,.short,.short,.route 0,.route 0,.route 0,.route 0,.route 0],.route 186,.route 186,
  .route 186,.route 186,.route 186,.route 186,.route 186,
  .route 186]

theorem pass16x15 : start book 16 15 plan16x15 = true := by decide +kernel

def plan16x16 : Plan :=
  .fork [.short,.short,.short,.short,.fork [.short,.short,.short,.route 0],.fork [.short,.short,.short,.route 0,
  .route 0],.fork [.short,.short,.short,.route 0,.route 0,.route 0],.fork [.short,.short,.short,.route 0,
  .route 0,.route 0,.route 0],.fork [.short,.short,.short,.route 0,.route 0,.route 0,.route 0,.route 0],
  .fork [.short,.route 109,.route 0,.route 0,.route 0,.route 0,.route 0],.route 266,.route 266,.route 266,
  .route 266,.route 266,
  .route 266]

theorem pass16x16 : start book 16 16 plan16x16 = true := by decide +kernel

def plan17x12 : Plan :=
  .fork [.fork [.short,.short,.short,.route 21,.route 21,.route 21,.route 21],.fork [.short,.short,.short,
  .route 16,.route 16,.route 16,.route 16,.route 16],.fork [.short,.short,.short,.route 0,.route 0,.route 0,
  .route 0,.route 0,.route 0],.route 107,.route 52,.route 52,.route 52,.route 52,.route 52,.route 52,.route 52,
  .route 52]

theorem pass17x12 : start book 17 12 plan17x12 = true := by decide +kernel

def plan17x13 : Plan :=
  .fork [.fork [.short,.short,.short,.route 21,.route 21],.fork [.short,.short,.short,.route 16,.route 16,
  .route 16],.fork [.short,.short,.short,.route 0,.route 0,.route 0,.route 0],.route 107,.route 52,.route 52,
  .route 52,.route 52,.route 52,.route 52,.route 52,.route 52,
  .route 52]

theorem pass17x13 : start book 17 13 plan17x13 = true := by decide +kernel

def plan17x14 : Plan :=
  .fork [.short,.fork [.short,.short,.short,.route 16],.fork [.short,.short,.short,.route 0,.route 0],
  .fork [.short,.short,.short,.route 0,.route 0,.route 0],.route 52,.route 52,.route 52,.route 52,.route 52,
  .route 52,.route 52,.route 52,.route 52,
  .route 52]

theorem pass17x14 : start book 17 14 plan17x14 = true := by decide +kernel

def plan17x15 : Plan :=
  .fork [.short,.short,.short,.fork [.short,.short,.short,.route 0],.route 52,.route 52,.route 52,.route 52,
  .route 52,.route 52,.route 52,.route 52,.route 52,.route 52,
  .route 52]

theorem pass17x15 : start book 17 15 plan17x15 = true := by decide +kernel

def plan17x16 : Plan :=
  .fork [.short,.short,.short,.short,.fork [.short,.short,.short,.route 0],.fork [.short,.short,.short,.route 0,
  .route 0],.route 186,.route 186,.route 186,.route 186,.route 186,.route 186,.route 186,.route 186,
  .route 186]

theorem pass17x16 : start book 17 16 plan17x16 = true := by decide +kernel

def plan17x17 : Plan :=
  .fork [.short,.short,.short,.short,.fork [.short,.short,.short,.route 0],.fork [.short,.short,.short,.route 0,
  .route 0],.fork [.short,.short,.short,.route 0,.route 0,.route 0],.route 266,.route 266,.route 266,.route 266,
  .route 266,.route 266,
  .route 266]

theorem pass17x17 : start book 17 17 plan17x17 = true := by decide +kernel

def plan18x13 : Plan :=
  .fork [.fork [.short,.short,.short,.route 21],.fork [.short,.short,.short,.route 16,.route 16],.fork [.short,
  .short,.short,.route 0,.route 0,.route 0],.route 107,.route 52,.route 52,.route 52,.route 52,.route 52,
  .route 52,.route 52,.route 52,
  .route 52]

theorem pass18x13 : start book 18 13 plan18x13 = true := by decide +kernel

def plan18x14 : Plan :=
  .fork [.short,.short,.fork [.short,.short,.short,.route 0],.route 107,.route 52,.route 52,.route 52,.route 52,
  .route 52,.route 52,.route 52,.route 52,.route 52,
  .route 52]

theorem pass18x14 : start book 18 14 plan18x14 = true := by decide +kernel

def plan18x15 : Plan :=
  .fork [.short,.short,.short,.short,.route 52,.route 52,.route 52,.route 52,.route 52,.route 52,.route 52,
  .route 52,.route 52,.route 52,
  .route 52]

theorem pass18x15 : start book 18 15 plan18x15 = true := by decide +kernel

def plan18x16 : Plan :=
  .fork [.short,.short,.short,.short,.route 52,.route 52,.route 52,.route 52,.route 52,.route 52,.route 52,
  .route 52,.route 52,
  .route 52]

theorem pass18x16 : start book 18 16 plan18x16 = true := by decide +kernel

def plan18x17 : Plan :=
  .fork [.short,.short,.short,.short,.route 186,.route 186,.route 186,.route 186,.route 186,.route 186,
  .route 186,.route 186,
  .route 186]

theorem pass18x17 : start book 18 17 plan18x17 = true := by decide +kernel

def plan18x18 : Plan :=
  .fork [.short,.short,.short,.short,.route 266,.route 266,.route 266,.route 266,.route 266,.route 266,
  .route 266,
  .route 266]

theorem pass18x18 : start book 18 18 plan18x18 = true := by decide +kernel

def plan19x14 : Plan :=
  .fork [.short,.short,.short,.route 107,.route 52,.route 52,.route 52,.route 52,.route 52,.route 52,.route 52,
  .route 52,.route 52,
  .route 52]

theorem pass19x14 : start book 19 14 plan19x14 = true := by decide +kernel

def plan19x15 : Plan :=
  .fork [.short,.short,.short,.short,.route 52,.route 52,.route 52,.route 52,.route 52,.route 52,.route 52,
  .route 52,.route 52,
  .route 52]

theorem pass19x15 : start book 19 15 plan19x15 = true := by decide +kernel

def plan19x16 : Plan :=
  .fork [.short,.short,.short,.short,.route 52,.route 52,.route 52,.route 52,.route 52,.route 52,.route 52,
  .route 52,
  .route 52]

theorem pass19x16 : start book 19 16 plan19x16 = true := by decide +kernel

def plan19x17 : Plan :=
  .fork [.short,.short,.short,.short,.route 52,.route 52,.route 52,.route 52,.route 52,.route 52,.route 52,
  .route 52]

theorem pass19x17 : start book 19 17 plan19x17 = true := by decide +kernel

def plan19x18 : Plan :=
  .fork [.short,.short,.short,.short,.route 186,.route 186,.route 186,.route 186,.route 186,.route 186,
  .route 186]

theorem pass19x18 : start book 19 18 plan19x18 = true := by decide +kernel

def plan19x19 : Plan :=
  .fork [.short,.short,.short,.short,.route 266,.route 266,.route 266,.route 266,.route 266,
  .route 266]

theorem pass19x19 : start book 19 19 plan19x19 = true := by decide +kernel

def plan20x15 : Plan :=
  .fork [.short,.short,.short,.short,.route 52,.route 52,.route 52,.route 52,.route 52,.route 52,.route 52,
  .route 52,
  .route 52]

theorem pass20x15 : start book 20 15 plan20x15 = true := by decide +kernel

def plan20x16 : Plan :=
  .fork [.short,.short,.short,.short,.route 52,.route 52,.route 52,.route 52,.route 52,.route 52,.route 52,
  .route 52]

theorem pass20x16 : start book 20 16 plan20x16 = true := by decide +kernel

def plan20x17 : Plan :=
  .fork [.short,.short,.short,.short,.route 52,.route 52,.route 52,.route 52,.route 52,.route 52,
  .route 52]

theorem pass20x17 : start book 20 17 plan20x17 = true := by decide +kernel

def plan20x18 : Plan :=
  .fork [.short,.short,.short,.short,.route 52,.route 52,.route 52,.route 52,.route 52,
  .route 52]

theorem pass20x18 : start book 20 18 plan20x18 = true := by decide +kernel

def plan20x19 : Plan :=
  .fork [.short,.short,.short,.short,.route 186,.route 186,.route 186,.route 186,
  .route 186]

theorem pass20x19 : start book 20 19 plan20x19 = true := by decide +kernel

def plan20x20 : Plan :=
  .fork [.short,.short,.short,.short,.route 266,.route 266,.route 266,
  .route 266]

theorem pass20x20 : start book 20 20 plan20x20 = true := by decide +kernel

def plan21x16 : Plan :=
  .fork [.short,.short,.short,.short,.route 52,.route 52,.route 52,.route 52,.route 52,.route 52,
  .route 52]

theorem pass21x16 : start book 21 16 plan21x16 = true := by decide +kernel

def plan21x17 : Plan :=
  .fork [.short,.short,.short,.short,.route 52,.route 52,.route 52,.route 52,.route 52,
  .route 52]

theorem pass21x17 : start book 21 17 plan21x17 = true := by decide +kernel

def plan21x18 : Plan :=
  .fork [.short,.short,.short,.short,.route 52,.route 52,.route 52,.route 52,
  .route 52]

theorem pass21x18 : start book 21 18 plan21x18 = true := by decide +kernel

def plan21x19 : Plan :=
  .fork [.short,.short,.short,.short,.route 52,.route 52,.route 52,
  .route 52]

theorem pass21x19 : start book 21 19 plan21x19 = true := by decide +kernel

def plan21x20 : Plan :=
  .fork [.short,.short,.short,.short,.route 186,.route 186,
  .route 186]

theorem pass21x20 : start book 21 20 plan21x20 = true := by decide +kernel

def plan21x21 : Plan :=
  .fork [.short,.short,.short,.short,.route 266,
  .route 266]

theorem pass21x21 : start book 21 21 plan21x21 = true := by decide +kernel

def plan22x17 : Plan :=
  .fork [.short,.short,.short,.short,.route 52,.route 52,.route 52,.route 52,
  .route 52]

theorem pass22x17 : start book 22 17 plan22x17 = true := by decide +kernel

def plan22x18 : Plan :=
  .fork [.short,.short,.short,.short,.route 52,.route 52,.route 52,
  .route 52]

theorem pass22x18 : start book 22 18 plan22x18 = true := by decide +kernel

def plan22x19 : Plan :=
  .fork [.short,.short,.short,.short,.route 52,.route 52,
  .route 52]

theorem pass22x19 : start book 22 19 plan22x19 = true := by decide +kernel

def plan22x20 : Plan :=
  .fork [.short,.short,.short,.short,.route 52,
  .route 52]

theorem pass22x20 : start book 22 20 plan22x20 = true := by decide +kernel

def plan22x21 : Plan :=
  .fork [.short,.short,.short,.short,
  .route 186]

theorem pass22x21 : start book 22 21 plan22x21 = true := by decide +kernel

def plan23x18 : Plan :=
  .fork [.short,.short,.short,.short,.route 52,.route 52,
  .route 52]

theorem pass23x18 : start book 23 18 plan23x18 = true := by decide +kernel

def plan23x19 : Plan :=
  .fork [.short,.short,.short,.short,.route 52,
  .route 52]

theorem pass23x19 : start book 23 19 plan23x19 = true := by decide +kernel

def plan23x20 : Plan :=
  .fork [.short,.short,.short,.short,
  .route 52]

theorem pass23x20 : start book 23 20 plan23x20 = true := by decide +kernel

def plan24x19 : Plan :=
  .fork [.short,.short,.short,.short,
  .route 52]

theorem pass24x19 : start book 24 19 plan24x19 = true := by decide +kernel

#print axioms pass24x19
end
end KiwiLean.S0047.FiniteCore.Prefix.FortyEight
