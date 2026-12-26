import KiwiLean.S0047.FinitePrefix46Book

namespace KiwiLean.S0047.FiniteCore.Prefix.FortySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan8x3 : Plan :=
  .fork [.fork [.rank,.route 67,.route 2],.fork [.rank,.route 25],
  .route 66]

theorem pass8x3 : start book 8 3 plan8x3 = true := by decide +kernel

def plan8x4 : Plan :=
  .fork [.fork [.rank,.rank,.route 2,.route 2],.fork [.rank,.route 25,.route 2],.route 66,
  .route 24]

theorem pass8x4 : start book 8 4 plan8x4 = true := by decide +kernel

def plan8x5 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.route 23,.route 23,.route 23],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 108) (.link 6 (.leaf 16) (.link 3 (.leaf 47) (.leaf 47)))) (.leaf 258)) (.leaf 0)),
  .route 64,.route 23,.route 23],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 0 (.link 5 (.link 5 (.leaf 176) (.leaf 0)) (.leaf 109)) (.link 5 (.leaf 47) (.leaf 109))) (.leaf 0)) (.leaf 0)),
  .rank],.route 64,.route 23],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 6 (.leaf 198) (.link 4 (.leaf 0) (.leaf 92))) (.link 5 (.leaf 9) (.leaf 59))) (.leaf 0)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 10 (.link 6 (.leaf 194) (.link 4 (.leaf 200) (.leaf 92))) (.link 5 (.leaf 27) (.leaf 109))) (.leaf 0)),
  .rank],.route 23,.route 23],
  .fork [.fork [.unit (.link 0 (.link 6 (.leaf 165) (.leaf 280)) (.link 5 (.leaf 92) (.link 4 (.leaf 0) (.leaf 280)))),
  .rank,.rank],.route 64,.route 23],.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 6 (.leaf 198) (.link 4 (.leaf 0) (.leaf 92))) (.link 5 (.leaf 6) (.leaf 109))) (.leaf 0)) (.leaf 0)),
  .rank],
  .fork [.unit (.link 0 (.link 6 (.leaf 166) (.leaf 280)) (.link 5 (.leaf 92) (.link 4 (.leaf 0) (.leaf 280)))),
  .rank,.rank],.route 23,.route 23],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 6 (.leaf 167) (.leaf 280)) (.link 5 (.leaf 92) (.link 4 (.leaf 0) (.leaf 280)))),
  .rank,.rank],.rank,.route 23,.route 23],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.route 38,.route 38],.rank,
  .rank,.route 4],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 6 (.leaf 168) (.leaf 280)) (.link 5 (.leaf 92) (.link 4 (.leaf 0) (.leaf 280)))),
  .rank,.rank,.rank],.rank,.route 23,.route 23],.rank,.rank,.rank],.rank,.route 13,.route 13],.rank,.route 74,
  .route 74],.rank,.route 69,.route 69],.route 2,.route 2,.route 2],.fork [.rank,.route 25,.route 2,.route 2],
  .fork [.rank,.route 1,.route 1],.route 24,
  .route 0]

theorem pass8x5 : start book 8 5 plan8x5 = true := by decide +kernel

#print axioms pass8x5
end
end KiwiLean.S0047.FiniteCore.Prefix.FortySix
