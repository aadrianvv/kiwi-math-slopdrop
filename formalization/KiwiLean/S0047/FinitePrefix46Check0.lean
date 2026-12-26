import KiwiLean.S0047.FinitePrefix46Book

namespace KiwiLean.S0047.FiniteCore.Prefix.FortySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan5x1 : Plan :=
  .fork [.fork [.rank]]

theorem pass5x1 : start book 5 1 plan5x1 = true := by decide +kernel

def plan5x2 : Plan :=
  .fork [.fork [.rank,.rank],
  .fork [.rank]]

theorem pass5x2 : start book 5 2 plan5x2 = true := by decide +kernel

def plan5x3 : Plan :=
  .fork [.fork [.rank,.rank,.rank],.fork [.rank,.rank],
  .fork [.rank]]

theorem pass5x3 : start book 5 3 plan5x3 = true := by decide +kernel

def plan5x4 : Plan :=
  .fork [.fork [.rank,.rank,.rank,.rank],.fork [.rank,.rank,.rank],.fork [.rank,.rank],
  .fork [.rank]]

theorem pass5x4 : start book 5 4 plan5x4 = true := by decide +kernel

def plan5x5 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 7 (.leaf 199) (.leaf 415)) (.leaf 92))],
  .fork [.unit (.link 0 (.link 6 (.leaf 412) (.leaf 109)) (.link 5 (.leaf 47) (.leaf 109))),.rank],
  .fork [.unit (.link 0 (.link 7 (.leaf 416) (.leaf 418)) (.leaf 92)),.rank,.rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 6 (.leaf 413) (.leaf 109)) (.link 5 (.leaf 47) (.leaf 109))),.rank,.rank],
  .rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.leaf 422) (.leaf 425)) (.leaf 9)),.rank,.rank,.rank],.rank,
  .rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank,.rank],.rank,.rank,.rank,.rank],.rank,
  .rank,.rank,.rank],.fork [.rank,.rank,.rank,.rank],.fork [.rank,.rank,.rank],.fork [.rank,.rank],
  .fork [.rank]]

theorem pass5x5 : start book 5 5 plan5x5 = true := by decide +kernel

def plan6x1 : Plan :=
  .fork [.fork [.rank]]

theorem pass6x1 : start book 6 1 plan6x1 = true := by decide +kernel

def plan6x2 : Plan :=
  .fork [.fork [.rank,.rank],
  .fork [.rank]]

theorem pass6x2 : start book 6 2 plan6x2 = true := by decide +kernel

def plan6x3 : Plan :=
  .fork [.fork [.rank,.rank,.route 2],.fork [.rank,.rank],
  .fork [.rank]]

theorem pass6x3 : start book 6 3 plan6x3 = true := by decide +kernel

def plan6x4 : Plan :=
  .fork [.fork [.rank,.rank,.route 2,.route 2],.fork [.rank,.rank,.route 2],.fork [.rank,.route 1],
  .fork [.rank]]

theorem pass6x4 : start book 6 4 plan6x4 = true := by decide +kernel

def plan6x5 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 417) (.leaf 47)) (.leaf 419)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 7 (.leaf 108) (.link 6 (.leaf 32) (.link 3 (.leaf 47) (.leaf 47)))) (.leaf 92))],
  .fork [.unit (.link 0 (.link 0 (.link 5 (.leaf 405) (.leaf 109)) (.link 5 (.leaf 47) (.leaf 109))) (.leaf 0)),
  .rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 7 (.leaf 199) (.leaf 92)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 0)),
  .rank],
  .fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 411) (.leaf 92)) (.link 4 (.leaf 32) (.leaf 92))) (.leaf 0)),
  .rank,.rank],.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 5 (.leaf 406) (.leaf 109)) (.link 5 (.leaf 47) (.leaf 109))) (.leaf 0)),
  .rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 423) (.leaf 424)) (.leaf 6)) (.leaf 0)),
  .rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,
  .rank,.route 4],.rank,.rank,.rank,.rank],.fork [.rank,.rank,.rank,.rank],.fork [.rank,.route 1,.route 1],
  .fork [.rank,.route 1],
  .route 0]

theorem pass6x5 : start book 6 5 plan6x5 = true := by decide +kernel

#print axioms pass6x5
end
end KiwiLean.S0047.FiniteCore.Prefix.FortySix
