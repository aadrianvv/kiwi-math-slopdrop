import KiwiLean.S0047.FinitePrefix48Book

namespace KiwiLean.S0047.FiniteCore.Prefix.FortyEight
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan5x1 : Plan :=
  .fork [.fork [.fork [.rank]]]

theorem pass5x1 : start book 5 1 plan5x1 = true := by decide +kernel

def plan5x2 : Plan :=
  .fork [.fork [.fork [.rank,.rank],.fork [.rank]],
  .fork [.fork [.rank]]]

theorem pass5x2 : start book 5 2 plan5x2 = true := by decide +kernel

def plan5x3 : Plan :=
  .fork [.fork [reserve1,reserve1,reserve1],.fork [.fork [.rank,.rank],.fork [.rank]],
  .fork [.fork [.rank]]]

theorem pass5x3 : start book 5 3 plan5x3 = true := by decide +kernel

def plan5x4 : Plan :=
  .fork [.fork [reserve1,reserve1,reserve1,reserve1],.fork [reserve1,reserve1,reserve1],.fork [.fork [.rank,
  .rank],.fork [.rank]],
  .fork [.fork [.rank]]]

theorem pass5x4 : start book 5 4 plan5x4 = true := by decide +kernel

def plan5x5 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 6 (.leaf 450) (.leaf 92)) (.link 5 (.leaf 109) (.leaf 92))),
  .rank,.rank],.fork [.unit (.link 0 (.link 6 (.leaf 451) (.leaf 92)) (.link 5 (.leaf 109) (.leaf 92))),.rank,
  .rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank,.rank],.rank,.rank,.rank,.rank],.rank,.rank,.rank,.rank],
  .rank,.rank,.rank,.rank],reserve1,reserve1,reserve1,reserve1],.fork [reserve1,reserve1,reserve1,reserve1],
  .fork [reserve1,reserve1,reserve1],.fork [.fork [.rank,.rank],.fork [.rank]],
  .fork [.fork [.rank]]]

theorem pass5x5 : start book 5 5 plan5x5 = true := by decide +kernel

def plan6x1 : Plan :=
  .fork [.fork [.fork [.rank]]]

theorem pass6x1 : start book 6 1 plan6x1 = true := by decide +kernel

def plan6x2 : Plan :=
  .fork [.fork [reserve3,.fork [.rank]],
  .fork [.fork [.rank]]]

theorem pass6x2 : start book 6 2 plan6x2 = true := by decide +kernel

def plan6x3 : Plan :=
  .fork [reserve2,.fork [reserve3,.fork [.rank]],
  .fork [.fork [.rank]]]

theorem pass6x3 : start book 6 3 plan6x3 = true := by decide +kernel

def plan6x4 : Plan :=
  .fork [reserve2,reserve2,.fork [reserve3,.fork [.rank]],
  .fork [.fork [.rank]]]

theorem pass6x4 : start book 6 4 plan6x4 = true := by decide +kernel

def plan6x5 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 6 (.link 6 (.leaf 198) (.leaf 0)) (.leaf 109)) (.link 5 (.leaf 59) (.leaf 92))),
  .rank],.fork [.unit (.link 0 (.link 7 (.leaf 409) (.leaf 424)) (.link 4 (.leaf 0) (.leaf 92))),.rank,.rank],
  .rank,.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 6 (.leaf 413) (.leaf 288)) (.link 5 (.leaf 109) (.leaf 92))),.rank,.rank,
  .rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank,.rank],.rank,.rank,.rank,.rank],.rank,.rank,
  .rank,.rank],reserve1,reserve1,reserve1,reserve1],reserve2,reserve2,.fork [reserve3,.fork [.rank]],
  .fork [.fork [.rank]]]

theorem pass6x5 : start book 6 5 plan6x5 = true := by decide +kernel

def plan6x6 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 4 (.leaf 444) (.leaf 446)) (.leaf 27)) (.leaf 32)),
  .fork [.unit (.link 0 (.link 0 (.link 4 (.leaf 445) (.leaf 446)) (.leaf 27)) (.leaf 32))],
  .fork [.unit (.link 0 (.link 8 (.leaf 409) (.link 6 (.leaf 181) (.leaf 47))) (.leaf 27)),
  .fork [.unit (.link 0 (.link 8 (.leaf 382) (.link 7 (.leaf 92) (.link 4 (.leaf 27) (.leaf 32)))) (.leaf 27))]],
  .fork [.unit (.link 0 (.link 5 (.leaf 447) (.leaf 448)) (.leaf 448)),
  .fork [.unit (.link 0 (.link 6 (.leaf 385) (.leaf 411)) (.link 5 (.leaf 32) (.leaf 59)))],
  .fork [.fork [.unit (.link 0 (.link 7 (.leaf 439) (.link 6 (.leaf 16) (.link 3 (.leaf 27) (.leaf 27)))) (.leaf 276))]]],
  .fork [.fork [.unit (.link 0 (.leaf 378) (.link 6 (.leaf 92) (.link 0 (.leaf 92) (.leaf 185)))),.rank],.rank],
  .rank],.fork [.fork [.unit (.link 0 (.link 8 (.leaf 409) (.link 6 (.leaf 182) (.leaf 47))) (.leaf 27)),
  .fork [.unit (.link 0 (.link 8 (.leaf 438) (.link 7 (.leaf 92) (.link 4 (.leaf 27) (.leaf 32)))) (.leaf 27))]],
  .fork [.unit (.link 0 (.link 6 (.leaf 371) (.leaf 417)) (.link 5 (.leaf 32) (.leaf 59))),
  .fork [.unit (.link 0 (.link 7 (.leaf 358) (.link 7 (.leaf 27) (.link 4 (.leaf 32) (.leaf 47)))) (.leaf 92))],
  .fork [.fork [.unit (.link 0 (.link 7 (.leaf 440) (.link 6 (.leaf 16) (.link 3 (.leaf 27) (.leaf 27)))) (.leaf 276))]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.leaf 199) (.link 5 (.leaf 385) (.leaf 92))) (.leaf 9))],
  .fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 385) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 27)) (.leaf 9)),
  .rank],.rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 8 (.leaf 199) (.link 5 (.leaf 415) (.leaf 9))) (.leaf 9)),
  .fork [.unit (.link 0 (.link 8 (.link 5 (.leaf 415) (.leaf 9)) (.leaf 418)) (.leaf 9))],
  .fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 387) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 27)) (.leaf 9)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 358) (.link 4 (.leaf 47) (.leaf 92))) (.leaf 92)) (.leaf 9)),
  .rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 423) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 92)) (.leaf 9)),
  .rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.leaf 409) (.link 6 (.leaf 183) (.leaf 47))) (.leaf 27)),
  .fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 170) (.link 4 (.leaf 32) (.leaf 47))) (.leaf 92)) (.leaf 27))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 449) (.link 4 (.leaf 32) (.leaf 276))) (.leaf 27)) (.leaf 6))]]],
  .fork [.unit (.link 0 (.link 6 (.leaf 441) (.leaf 59)) (.link 5 (.leaf 59) (.leaf 443))),
  .fork [.unit (.link 0 (.link 6 (.leaf 162) (.leaf 198)) (.link 5 (.leaf 16) (.leaf 109)))],
  .fork [.unit (.link 0 (.link 7 (.leaf 325) (.link 7 (.leaf 27) (.link 4 (.leaf 27) (.leaf 92)))) (.leaf 92)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.leaf 382) (.link 4 (.leaf 47) (.link 0 (.leaf 92) (.leaf 92)))) (.leaf 6)),
  .rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.leaf 199) (.link 5 (.link 0 (.leaf 177) (.leaf 92)) (.leaf 9)))],
  .fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 359) (.link 4 (.leaf 47) (.leaf 92))) (.leaf 92)) (.leaf 9)),
  .rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 423) (.leaf 9)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 6)),
  .rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.leaf 425) (.link 6 (.leaf 198) (.leaf 6))) (.leaf 6)),
  .rank],.fork [.unit (.link 0 (.link 8 (.leaf 425) (.link 6 (.leaf 401) (.leaf 32))) (.leaf 6)),.rank,.rank],
  .rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 7 (.leaf 199) (.link 5 (.leaf 415) (.leaf 4))) (.leaf 32)),
  .fork [.unit (.link 0 (.link 7 (.link 5 (.leaf 415) (.leaf 4)) (.leaf 418)) (.leaf 32))],
  .fork [.unit (.link 0 (.link 7 (.link 5 (.leaf 416) (.leaf 4)) (.leaf 418)) (.leaf 32)),.rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 6 (.leaf 417) (.link 3 (.leaf 4) (.leaf 47))) (.link 5 (.leaf 16) (.leaf 109)))],
  .fork [.unit (.link 0 (.link 7 (.leaf 424) (.link 5 (.leaf 16) (.link 3 (.leaf 4) (.leaf 47)))) (.leaf 32)),
  .rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 7 (.leaf 382) (.link 7 (.leaf 423) (.leaf 4))) (.leaf 92)),.rank,.rank],
  .rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.leaf 111) (.link 7 (.leaf 92) (.link 7 (.leaf 47) (.link 4 (.leaf 47) (.leaf 92))))),
  .rank],
  .fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 423) (.leaf 4)) (.link 4 (.leaf 32) (.leaf 92))) (.leaf 9)),
  .rank,.rank],.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.leaf 55) (.link 8 (.leaf 92) (.link 7 (.leaf 92) (.link 4 (.leaf 47) (.leaf 92))))),
  .rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 6 (.link 0 (.leaf 442) (.leaf 109)) (.leaf 4)) (.link 5 (.leaf 109) (.leaf 92))),
  .rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.route 5,.route 5],.rank,
  .rank,.rank],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 5 (.leaf 152) (.leaf 59)) (.link 6 (.leaf 417) (.leaf 47))),
  .fork [.unit (.link 0 (.link 9 (.link 6 (.leaf 198) (.leaf 27)) (.link 5 (.leaf 59) (.leaf 92))) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 409) (.link 4 (.leaf 27) (.leaf 92))) (.leaf 92)) (.leaf 1)),
  .rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.leaf 260) (.link 7 (.leaf 92) (.link 7 (.leaf 47) (.link 4 (.leaf 47) (.leaf 92))))),
  .rank],.fork [.unit (.link 0 (.link 8 (.link 5 (.leaf 120) (.leaf 109)) (.leaf 422)) (.leaf 27)),.rank,.rank],
  .rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 360) (.link 4 (.leaf 47) (.leaf 92))) (.leaf 92)) (.leaf 9)),
  .rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.leaf 425) (.link 6 (.leaf 422) (.leaf 1))) (.leaf 6)),
  .rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,
  .route 4,.route 4],reserve1,reserve0,reserve0,reserve0],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 5 (.leaf 153) (.leaf 59)) (.link 6 (.leaf 417) (.leaf 47)))],
  .fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 135) (.link 4 (.leaf 47) (.leaf 92))) (.leaf 92)) (.leaf 27)),
  .rank],
  .fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 153) (.link 4 (.leaf 27) (.leaf 92))) (.leaf 92)) (.leaf 27)),
  .rank,.rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.leaf 56) (.link 8 (.leaf 92) (.link 7 (.leaf 92) (.link 4 (.leaf 47) (.leaf 92))))),
  .rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 6 (.leaf 341) (.leaf 406)) (.link 5 (.leaf 109) (.leaf 92))),.rank,
  .rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank,.rank],.rank,.rank,
  .rank,.rank],reserve1,reserve0,reserve0,reserve0],.fork [reserve1,reserve0,.route 0,.route 0],reserve0,
  reserve0,
  reserve0]

theorem pass6x6 : start book 6 6 plan6x6 = true := by decide +kernel

def plan7x1 : Plan :=
  .fork [.fork [.fork [.rank]]]

theorem pass7x1 : start book 7 1 plan7x1 = true := by decide +kernel

def plan7x2 : Plan :=
  .fork [.fork [reserve3,.fork [.rank]],
  .fork [.fork [.rank]]]

theorem pass7x2 : start book 7 2 plan7x2 = true := by decide +kernel

def plan7x3 : Plan :=
  .fork [reserve2,.fork [reserve3,.fork [.rank]],
  .fork [.fork [.rank]]]

theorem pass7x3 : start book 7 3 plan7x3 = true := by decide +kernel

def plan7x4 : Plan :=
  .fork [reserve2,reserve2,.fork [reserve3,.fork [.rank]],
  .fork [.fork [.rank]]]

theorem pass7x4 : start book 7 4 plan7x4 = true := by decide +kernel

def plan7x5 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 198) (.link 6 (.leaf 198) (.leaf 0))) (.leaf 92)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 0 (.leaf 409) (.link 4 (.leaf 47) (.link 0 (.leaf 92) (.leaf 92)))) (.leaf 0)) (.leaf 0)),
  .rank],.route 14,.route 14,.route 14],
  .fork [.fork [.unit (.link 0 (.leaf 243) (.link 8 (.leaf 92) (.link 7 (.leaf 92) (.link 4 (.leaf 47) (.leaf 92))))),
  .rank,.rank],.rank,.route 14,.route 14],.rank,.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 5 (.leaf 406) (.leaf 288)) (.link 5 (.leaf 109) (.leaf 92))) (.leaf 0)),
  .rank,.rank,.rank],.rank,.route 14,.route 14],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank,.rank],
  .rank,.route 2,.route 2,.route 2],reserve1,reserve1,reserve1,reserve1],reserve2,reserve2,.fork [reserve3,
  .route 15],
  .fork [.fork [.rank]]]

theorem pass7x5 : start book 7 5 plan7x5 = true := by decide +kernel

#print axioms pass7x5
end
end KiwiLean.S0047.FiniteCore.Prefix.FortyEight
