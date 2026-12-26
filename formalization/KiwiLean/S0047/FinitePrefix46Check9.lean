import KiwiLean.S0047.FinitePrefix46Book

namespace KiwiLean.S0047.FiniteCore.Prefix.FortySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan9x4 : Plan :=
  .fork [.fork [.rank,.route 67,.route 2,.route 2],.fork [.rank,.route 25,.route 2],.route 66,
  .route 24]

theorem pass9x4 : start book 9 4 plan9x4 = true := by decide +kernel

def plan9x5 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.route 23,.route 23],.fork [.route 64,.route 23,.route 23],
  .route 85,.route 85,.route 85],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 108) (.link 3 (.leaf 47) (.leaf 47))) (.leaf 258)) (.leaf 9)) (.leaf 0)) (.leaf 0)),
  .route 89,.route 23,.route 23],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 0 (.link 6 (.leaf 196) (.link 4 (.leaf 200) (.leaf 92))) (.link 4 (.leaf 9) (.leaf 92))) (.leaf 0)) (.leaf 0)),
  .rank],.route 64,.route 23],.route 85,.route 85],.route 78,.route 78,.route 78],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.leaf 210) (.link 6 (.leaf 258) (.link 0 (.leaf 109) (.link 3 (.leaf 47) (.leaf 47))))) (.leaf 0)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 177) (.leaf 92)) (.link 5 (.leaf 27) (.leaf 109))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .rank],.route 23,.route 23],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 0 (.link 4 (.leaf 319) (.leaf 92)) (.link 5 (.leaf 109) (.leaf 92))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .rank,.rank],.route 64,.route 23],.route 85,.route 85],.rank,.route 78,.route 78],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 6 (.leaf 198) (.link 4 (.leaf 0) (.leaf 92))) (.link 5 (.leaf 204) (.leaf 109))) (.leaf 0)) (.leaf 0)),
  .rank],
  .fork [.unit (.link 0 (.link 7 (.leaf 189) (.link 4 (.leaf 200) (.leaf 92))) (.link 4 (.leaf 200) (.link 0 (.leaf 27) (.leaf 92)))),
  .rank,.rank],.route 23,.route 23],.rank,.route 85,.route 85],.rank,.route 78,.route 78],.rank,.route 38,
  .route 38],.rank,.rank,.route 4],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 6 (.leaf 275) (.link 4 (.leaf 1) (.leaf 280))) (.link 5 (.leaf 59) (.leaf 92))) (.leaf 0)) (.leaf 0)),
  .rank,.rank],.rank,.route 23,.route 23],.rank,.route 85,.route 85],.rank,.route 13,.route 13],.rank,.route 74,
  .route 74],.rank,.route 69,.route 69],.route 2,.route 2,.route 2],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 150) (.leaf 280)) (.link 5 (.leaf 109) (.leaf 92))) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .rank,.rank,.rank],.rank,.route 23,.route 23],.rank,.route 57,.route 57],.rank,.route 46,.route 46],.rank,
  .route 93,.route 93],.rank,.route 90,.route 90],.route 25,.route 2,.route 2],.route 66,.route 24,
  .route 0]

theorem pass9x5 : start book 9 5 plan9x5 = true := by decide +kernel

#print axioms pass9x5
end
end KiwiLean.S0047.FiniteCore.Prefix.FortySix
