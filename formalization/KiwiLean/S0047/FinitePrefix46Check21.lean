import KiwiLean.S0047.FinitePrefix46Book

namespace KiwiLean.S0047.FiniteCore.Prefix.FortySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan12x12 : Plan :=
  .fork [.fork [.short,.short,.short,.fork [.short,.short,.route 3],.fork [.short,.short,.route 3,.route 3],
  .fork [.short,.short,.route 3,.route 3,.route 3],.fork [.fork [.short,.route 6],.route 30,.route 3,.route 3],
  .fork [.fork [.fork [.route 16],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.link 7 (.link 4 (.leaf 259) (.leaf 257)) (.leaf 250)) (.leaf 211)) (.leaf 6)) (.leaf 1)) (.leaf 1)),
  .route 48],.route 6],.route 30,.route 3],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 7 (.link 6 (.link 4 (.leaf 238) (.leaf 1)) (.link 3 (.leaf 27) (.leaf 27))) (.leaf 212)) (.leaf 211)) (.leaf 1)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 115) (.leaf 47)) (.leaf 250)) (.leaf 211)) (.leaf 211)) (.leaf 1)) (.leaf 1))]],
  .route 48],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 7 (.link 0 (.leaf 299) (.link 4 (.leaf 209) (.leaf 276))) (.leaf 211)) (.leaf 211)) (.leaf 1)) (.leaf 1))]]]]]],
  .route 30],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 7 (.link 4 (.leaf 323) (.leaf 244)) (.leaf 363)) (.leaf 211)) (.leaf 1)) (.leaf 1))]]]]]]]]]],
  .fork [.short,.short,.short,.fork [.short,.short,.route 3],.route 26,.route 26,.route 26,.route 26,.route 26,
  .route 26,.route 26],.fork [.short,.fork [.short,.short,.route 4],.fork [.short,.short,.route 3,.route 3],
  .fork [.short,.short,.route 3,.route 3,.route 3],.route 26,.route 26,.route 26,.route 26,.route 26,.route 26],
  .fork [.fork [.short,.short,.route 4,.route 4],.fork [.short,.short,.route 4,.route 4,.route 4],.fork [.short,
  .short,.route 3,.route 3,.route 3,.route 3],.fork [.short,.route 27,.route 3,.route 3,.route 3,.route 3],
  .route 26,.route 26,.route 26,.route 26,.route 26],.route 0,.route 0,.route 0,.route 0,.route 0,.route 0,
  .route 0,
  .route 0]

theorem pass12x12 : start book 12 12 plan12x12 = true := by decide +kernel

def plan13x8 : Plan :=
  .fork [.fork [.fork [.short,.fork [.short,.route 38],.fork [.short,.route 14,.route 14],.fork [.short,
  .route 14,.route 14,.route 14],.route 4,.route 4,.route 4,.route 4],.route 67,.route 2,.route 2,.route 2,
  .route 2,.route 2,.route 2],.fork [.fork [.fork [.short,.route 93,.route 93,.route 93],.fork [.short,.route 7,
  .route 7,.route 7,.route 7],.route 90,.route 90,.route 4,.route 4,.route 4],.route 25,.route 2,.route 2,
  .route 2,.route 2,.route 2],.route 66,.route 24,.route 0,.route 0,.route 0,
  .route 0]

theorem pass13x8 : start book 13 8 plan13x8 = true := by decide +kernel

def plan13x9 : Plan :=
  .fork [.fork [.fork [.short,.short,.route 4,.route 4,.route 4,.route 4],.fork [.short,.short,.route 69,
  .route 4,.route 4,.route 4,.route 4],.route 2,.route 2,.route 2,.route 2,.route 2,.route 2,.route 2],
  .fork [.fork [.short,.short,.route 90,.route 90,.route 4,.route 4,.route 4,.route 4],.route 25,.route 2,
  .route 2,.route 2,.route 2,.route 2,.route 2],.route 66,.route 24,.route 0,.route 0,.route 0,.route 0,
  .route 0]

theorem pass13x9 : start book 13 9 plan13x9 = true := by decide +kernel

def plan13x10 : Plan :=
  .fork [.fork [.fork [.short,.short,.route 4],.fork [.short,.short,.route 4,.route 4],.route 2,.route 2,
  .route 2,.route 2,.route 2,.route 2,.route 2,.route 2],.fork [.fork [.short,.short,.route 4,.route 4,.route 4],
  .route 25,.route 2,.route 2,.route 2,.route 2,.route 2,.route 2,.route 2],.fork [.fork [.short,.short,
  .route 31,.route 4,.route 4,.route 4,.route 4],.route 1,.route 1,.route 1,.route 1,.route 1,.route 1,.route 1],
  .route 24,.route 0,.route 0,.route 0,.route 0,.route 0,
  .route 0]

theorem pass13x10 : start book 13 10 plan13x10 = true := by decide +kernel

def plan13x11 : Plan :=
  .fork [.fork [.short,.short,.short,.route 2,.route 2,.route 2,.route 2,.route 2,.route 2,.route 2,.route 2],
  .fork [.short,.fork [.short,.short,.route 4],.route 2,.route 2,.route 2,.route 2,.route 2,.route 2,.route 2,
  .route 2],.fork [.fork [.short,.short,.route 4,.route 4],.route 1,.route 1,.route 1,.route 1,.route 1,.route 1,
  .route 1,.route 1],.route 24,.route 0,.route 0,.route 0,.route 0,.route 0,.route 0,
  .route 0]

theorem pass13x11 : start book 13 11 plan13x11 = true := by decide +kernel

def plan13x12 : Plan :=
  .fork [.fork [.short,.short,.short,.fork [.short,.short,.route 3],.fork [.short,.short,.route 3,.route 3],
  .fork [.short,.route 28,.route 3,.route 3],.fork [.fork [.short,.fork [.route 40],.route 6],.route 28,
  .route 3],.fork [.fork [.fork [.fork [.route 58],.route 40],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 9 (.link 6 (.leaf 227) (.link 6 (.leaf 250) (.link 4 (.leaf 211) (.leaf 92)))) (.leaf 211)) (.leaf 1)) (.leaf 1)) (.leaf 0))]]]]],
  .route 28],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 0 (.link 4 (.leaf 238) (.leaf 322)) (.leaf 352)) (.leaf 212)) (.leaf 1)) (.leaf 1)) (.leaf 0))]]]]]]]]],
  .fork [.short,.short,.short,.route 26,.route 26,.route 26,.route 26,.route 26,.route 26,.route 26],
  .fork [.short,.short,.route 1,.route 1,.route 1,.route 1,.route 1,.route 1,.route 1,.route 1],
  .fork [.fork [.short,.short,.route 4],.route 1,.route 1,.route 1,.route 1,.route 1,.route 1,.route 1,.route 1],
  .route 0,.route 0,.route 0,.route 0,.route 0,.route 0,.route 0,
  .route 0]

theorem pass13x12 : start book 13 12 plan13x12 = true := by decide +kernel

def plan13x13 : Plan :=
  .fork [.fork [.short,.short,.short,.fork [.short,.short,.route 3],.fork [.short,.route 30,.route 3],
  .fork [.fork [.fork [.route 48],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.link 0 (.link 4 (.leaf 238) (.leaf 1)) (.link 3 (.leaf 27) (.leaf 235))) (.leaf 211)) (.leaf 6)) (.leaf 1)) (.leaf 1))]]],
  .route 30],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 236) (.leaf 1)) (.link 5 (.leaf 1) (.link 0 (.leaf 92) (.link 3 (.leaf 211) (.leaf 235))))) (.leaf 1)) (.leaf 1))]]]]]]],
  .fork [.short,.short,.short,.route 26,.route 26,.route 26,.route 26,.route 26],.fork [.short,.short,.short,
  .route 26,.route 26,.route 26,.route 26,.route 26,.route 26],.fork [.short,.short,.short,.fork [.short,.short,
  .route 3],.route 26,.route 26,.route 26,.route 26,.route 26,.route 26],.route 0,.route 0,.route 0,.route 0,
  .route 0,.route 0,.route 0,.route 0,
  .route 0]

theorem pass13x13 : start book 13 13 plan13x13 = true := by decide +kernel

def plan14x9 : Plan :=
  .fork [.fork [.fork [.short,.short,.route 4,.route 4,.route 4],.route 67,.route 2,.route 2,.route 2,.route 2,
  .route 2,.route 2,.route 2],.fork [.fork [.short,.short,.route 90,.route 4,.route 4,.route 4,.route 4],
  .route 25,.route 2,.route 2,.route 2,.route 2,.route 2,.route 2],.route 66,.route 24,.route 0,.route 0,
  .route 0,.route 0,
  .route 0]

theorem pass14x9 : start book 14 9 plan14x9 = true := by decide +kernel

def plan14x10 : Plan :=
  .fork [.fork [.short,.fork [.short,.short,.route 4],.route 2,.route 2,.route 2,.route 2,.route 2,.route 2,
  .route 2,.route 2],.fork [.fork [.short,.short,.route 4,.route 4],.route 25,.route 2,.route 2,.route 2,
  .route 2,.route 2,.route 2,.route 2],.route 66,.route 24,.route 0,.route 0,.route 0,.route 0,.route 0,
  .route 0]

theorem pass14x10 : start book 14 10 plan14x10 = true := by decide +kernel

def plan14x11 : Plan :=
  .fork [.fork [.short,.short,.short,.route 2,.route 2,.route 2,.route 2,.route 2,.route 2,.route 2],
  .fork [.short,.short,.route 2,.route 2,.route 2,.route 2,.route 2,.route 2,.route 2,.route 2],
  .fork [.fork [.short,.short,.route 4],.route 1,.route 1,.route 1,.route 1,.route 1,.route 1,.route 1,.route 1],
  .route 24,.route 0,.route 0,.route 0,.route 0,.route 0,.route 0,
  .route 0]

theorem pass14x11 : start book 14 11 plan14x11 = true := by decide +kernel

def plan14x12 : Plan :=
  .fork [.fork [.short,.short,.short,.route 2,.route 2,.route 2,.route 2,.route 2],.fork [.short,.short,.short,
  .route 2,.route 2,.route 2,.route 2,.route 2,.route 2],.fork [.short,.short,.short,.route 1,.route 1,.route 1,
  .route 1,.route 1,.route 1,.route 1],.route 24,.route 0,.route 0,.route 0,.route 0,.route 0,.route 0,.route 0,
  .route 0]

theorem pass14x12 : start book 14 12 plan14x12 = true := by decide +kernel

def plan14x13 : Plan :=
  .fork [.fork [.short,.short,.short,.fork [.short,.short,.route 3],.fork [.fork [.short,
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 6 (.link 0 (.link 4 (.leaf 257) (.leaf 235)) (.leaf 250)) (.leaf 211)) (.leaf 6)) (.leaf 1)) (.leaf 1)) (.leaf 0))]],
  .route 28],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 240) (.leaf 47)) (.leaf 250)) (.leaf 211)) (.leaf 211)) (.leaf 1)) (.leaf 1)) (.leaf 0))]]]]]],
  .fork [.short,.short,.short,.route 26,.route 26,.route 26,.route 26],.fork [.short,.short,.short,.route 1,
  .route 1,.route 1,.route 1,.route 1],.fork [.short,.short,.short,.route 1,.route 1,.route 1,.route 1,.route 1,
  .route 1],.route 0,.route 0,.route 0,.route 0,.route 0,.route 0,.route 0,.route 0,
  .route 0]

theorem pass14x13 : start book 14 13 plan14x13 = true := by decide +kernel

def plan14x14 : Plan :=
  .fork [.fork [.short,.short,.short,
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 0 (.link 4 (.link 0 (.leaf 259) (.link 3 (.leaf 211) (.leaf 211))) (.leaf 211)) (.leaf 212)) (.leaf 211)) (.leaf 1)) (.leaf 1))]]]],
  .fork [.short,.short,.short,.route 26,.route 26],.fork [.short,.short,.short,.route 26,.route 26,.route 26],
  .fork [.short,.short,.short,.route 26,.route 26,.route 26,.route 26],.route 0,.route 0,.route 0,.route 0,
  .route 0,.route 0,.route 0,.route 0,.route 0,
  .route 0]

theorem pass14x14 : start book 14 14 plan14x14 = true := by decide +kernel

def plan15x10 : Plan :=
  .fork [.fork [.short,.short,.route 2,.route 2,.route 2,.route 2,.route 2,.route 2,.route 2,.route 2],
  .fork [.fork [.short,.short,.route 4],.route 25,.route 2,.route 2,.route 2,.route 2,.route 2,.route 2,
  .route 2],.route 66,.route 24,.route 0,.route 0,.route 0,.route 0,.route 0,
  .route 0]

theorem pass15x10 : start book 15 10 plan15x10 = true := by decide +kernel

def plan15x11 : Plan :=
  .fork [.fork [.short,.short,.short,.route 2,.route 2,.route 2,.route 2,.route 2,.route 2],.fork [.short,.short,
  .short,.route 2,.route 2,.route 2,.route 2,.route 2,.route 2,.route 2],.route 66,.route 24,.route 0,.route 0,
  .route 0,.route 0,.route 0,.route 0,
  .route 0]

theorem pass15x11 : start book 15 11 plan15x11 = true := by decide +kernel

def plan15x12 : Plan :=
  .fork [.fork [.short,.short,.short,.route 2,.route 2,.route 2,.route 2],.fork [.short,.short,.short,.route 2,
  .route 2,.route 2,.route 2,.route 2],.fork [.short,.short,.short,.route 1,.route 1,.route 1,.route 1,.route 1,
  .route 1],.route 24,.route 0,.route 0,.route 0,.route 0,.route 0,.route 0,.route 0,
  .route 0]

theorem pass15x12 : start book 15 12 plan15x12 = true := by decide +kernel

def plan15x13 : Plan :=
  .fork [.fork [.short,.short,.short,.route 2,.route 2],.fork [.short,.short,.short,.route 2,.route 2,.route 2],
  .fork [.short,.short,.short,.route 1,.route 1,.route 1,.route 1],.route 24,.route 0,.route 0,.route 0,.route 0,
  .route 0,.route 0,.route 0,.route 0,
  .route 0]

theorem pass15x13 : start book 15 13 plan15x13 = true := by decide +kernel

def plan15x14 : Plan :=
  .fork [.short,.fork [.short,.short,.short,.route 26],.fork [.short,.short,.short,.route 1,.route 1],
  .fork [.short,.short,.short,.route 1,.route 1,.route 1],.route 0,.route 0,.route 0,.route 0,.route 0,.route 0,
  .route 0,.route 0,.route 0,
  .route 0]

theorem pass15x14 : start book 15 14 plan15x14 = true := by decide +kernel

def plan15x15 : Plan :=
  .fork [.short,.short,.short,.fork [.short,.short,.short,.route 26],.route 0,.route 0,.route 0,.route 0,
  .route 0,.route 0,.route 0,.route 0,.route 0,.route 0,
  .route 0]

theorem pass15x15 : start book 15 15 plan15x15 = true := by decide +kernel

#print axioms pass15x15
end
end KiwiLean.S0047.FiniteCore.Prefix.FortySix
