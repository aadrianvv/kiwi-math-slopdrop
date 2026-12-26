import KiwiLean.S0047.FinitePrefix46Book

namespace KiwiLean.S0047.FiniteCore.Prefix.FortySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan7x5 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.leaf 108) (.link 6 (.leaf 32) (.link 0 (.leaf 47) (.link 3 (.leaf 47) (.leaf 47))))) (.leaf 0)),
  .route 23,.route 23,.route 23],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 6 (.leaf 31) (.link 0 (.leaf 47) (.link 3 (.leaf 47) (.leaf 47)))) (.leaf 109)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 7 (.link 6 (.leaf 31) (.link 3 (.leaf 27) (.leaf 47))) (.leaf 288)) (.leaf 92)),
  .rank],.route 23,.route 23],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 6 (.leaf 393) (.leaf 92)) (.link 5 (.leaf 109) (.leaf 92))) (.leaf 0)) (.leaf 0)),
  .rank,.rank],.rank,.route 23],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 7 (.leaf 199) (.leaf 92)) (.link 4 (.leaf 218) (.leaf 92))) (.leaf 0)),
  .rank],
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 6 (.leaf 394) (.leaf 92)) (.link 5 (.leaf 109) (.leaf 92))) (.leaf 0)) (.leaf 0)),
  .rank,.rank],.route 23,.route 23],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 6 (.leaf 395) (.leaf 92)) (.link 5 (.leaf 109) (.leaf 92))) (.leaf 0)) (.leaf 0)),
  .rank,.rank],.rank,.route 23,.route 23],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 6 (.leaf 396) (.leaf 92)) (.link 5 (.leaf 109) (.leaf 92))) (.leaf 0)) (.leaf 0)),
  .rank,.rank,.rank],.rank,.route 23,.route 23],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.route 38,.route 38],
  .rank,.rank,.route 4],.rank,.route 2,.route 2,.route 2],.fork [.rank,.rank,.route 2,.route 2],.fork [.rank,
  .route 1,.route 1],.route 24,
  .route 0]

theorem pass7x5 : start book 7 5 plan7x5 = true := by decide +kernel

#print axioms pass7x5
end
end KiwiLean.S0047.FiniteCore.Prefix.FortySix
