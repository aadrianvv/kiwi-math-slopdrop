import KiwiLean.S0047.FinitePrefix46Book

namespace KiwiLean.S0047.FiniteCore.Prefix.FortySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan10x5 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.route 23],.fork [.route 23,.route 23],.route 85,.route 85,
  .route 85],.fork [.fork [.route 89,.route 23,.route 23],.route 99,.route 85,.route 85],.route 78,.route 78,
  .route 78],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 8 (.leaf 199) (.link 5 (.link 5 (.leaf 177) (.leaf 0)) (.leaf 258))) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .route 101,.route 23,.route 23],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 177) (.leaf 92)) (.link 5 (.leaf 223) (.leaf 109))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .rank],.route 64,.route 23],.route 85,.route 85],.route 95,.route 78,.route 78],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 8 (.link 6 (.link 0 (.leaf 198) (.leaf 4)) (.leaf 200)) (.link 5 (.leaf 47) (.leaf 109))) (.leaf 0)) (.leaf 0)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.link 0 (.leaf 154) (.leaf 92)) (.leaf 200)) (.link 5 (.leaf 59) (.leaf 92))) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .rank],.route 23,.route 23],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 4 (.leaf 31) (.leaf 92)) (.link 5 (.leaf 214) (.link 0 (.leaf 109) (.leaf 92)))) (.leaf 0)) (.leaf 0)),
  .rank,.rank],.route 64,.route 23],.route 85,.route 85],.rank,.route 78,.route 78],.rank,.route 38,.route 38],
  .rank,.rank,.route 4],.route 67,.route 2,.route 2,.route 2],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.link 4 (.leaf 135) (.leaf 200)) (.leaf 92)) (.link 5 (.leaf 109) (.leaf 92))) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .rank,.rank],.rank,.route 23,.route 23],.rank,.route 57,.route 57],.rank,.route 46,.route 46],.rank,.route 93,
  .route 93],.rank,.route 90,.route 90],.route 25,.route 2,.route 2],.route 66,.route 24,
  .route 0]

theorem pass10x5 : start book 10 5 plan10x5 = true := by decide +kernel

def plan10x6 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.route 85,.fork [.route 85],.route 78,.route 78,.route 78,.route 78],
  .fork [.fork [.route 85,.route 85],.fork [.route 23,.route 85,.route 85],.route 78,.route 78,.route 78],
  .fork [.fork [.route 23,.fork [.route 23],.route 85,.route 85],.fork [.fork [.route 89,.route 23],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 177) (.leaf 92)) (.link 3 (.leaf 9) (.leaf 223))) (.leaf 6)) (.leaf 0)) (.leaf 0)) (.leaf 0))],
  .route 64],.route 85],.route 78,.route 78],.fork [.fork [.fork [.route 114,.fork [.route 119],.route 23],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 31) (.leaf 92)) (.link 4 (.leaf 92) (.leaf 69))) (.leaf 6)) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .rank],.route 64],.route 85],.rank,.route 78],.rank,.rank],.fork [.fork [.fork [.route 85,.route 85,.route 85],
  .fork [.route 23,.fork [.route 23],.route 85,.route 85],.route 78,.route 78,.route 78],
  .fork [.fork [.fork [.route 20],.route 54,.route 54,.route 54],.route 11,.route 11,.route 11],.route 38,
  .route 38,.route 38],.fork [.fork [.fork [.fork [.route 23,.route 23],.route 81,.route 81,.route 81],.route 43,
  .route 43,.route 43],.route 72,.route 14,.route 14],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 8 (.link 10 (.link 4 (.leaf 172) (.leaf 4)) (.link 4 (.leaf 4) (.link 0 (.leaf 92) (.leaf 92)))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .route 102,.route 102],.route 60,.route 23],.route 81,.route 81],.route 43,.route 43],.route 72,.route 14],
  .route 4,.route 4],.fork [.fork [.fork [.fork [.route 23,.route 85,.route 85,.route 85],
  .fork [.fork [.route 21],.route 56,.route 56,.route 56],.route 13,.route 13,.route 13],
  .fork [.fork [.fork [.route 23,.route 23],.route 83,.route 83,.route 83],.route 45,.route 13,.route 13],
  .route 74,.route 74,.route 74],.fork [.fork [.fork [.fork [.route 87,.route 23,.route 23],.route 97,.route 85,
  .route 85],.route 76,.route 13,.route 13],.route 92,.route 38,.route 38],.route 69,.route 69,.route 4],
  .route 2,.route 2,.route 2,.route 2],.fork [.fork [.fork [.fork [.fork [.route 23,.fork [.route 22],.route 57,
  .route 57,.route 57],.fork [.fork [.route 23,.route 23],.route 84,.route 57,.route 57],.route 46,.route 46,
  .route 46],.fork [.fork [.fork [.route 88,.route 23,.route 23],.route 98,.route 57,.route 57],.route 77,
  .route 46,.route 46],.route 93,.route 93,.route 93],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.leaf 138) (.link 6 (.link 6 (.leaf 198) (.leaf 0)) (.link 3 (.leaf 4) (.leaf 47)))) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .route 100,.route 23,.route 23],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 143) (.leaf 47)) (.link 6 (.leaf 16) (.link 4 (.leaf 4) (.leaf 92)))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .rank],.route 22,.route 22],.route 57,.route 57],.route 94,.route 46,.route 46],.rank,.route 7,.route 7],
  .route 90,.route 90,.route 4],.route 25,.route 2,.route 2,.route 2],.route 66,.route 24,.route 0,
  .route 0]

theorem pass10x6 : start book 10 6 plan10x6 = true := by decide +kernel

#print axioms pass10x6
end
end KiwiLean.S0047.FiniteCore.Prefix.FortySix
