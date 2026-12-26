import KiwiLean.S0047.FinitePrefix50Book

namespace KiwiLean.S0047.FiniteCore.Prefix.Fifty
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
  .fork [.fork [.fork [.rank,.rank,.rank],.fork [.rank,.rank],.fork [.rank]],.fork [.fork [.rank,.rank],
  .fork [.rank]],
  .fork [.fork [.rank]]]

theorem pass5x3 : start book 5 3 plan5x3 = true := by decide +kernel

def plan5x4 : Plan :=
  .fork [.fork [.fork [.rank,.rank,.rank,.rank],.fork [.rank,.rank,.rank],.fork [.rank,.rank],.fork [.rank]],
  .fork [.fork [.rank,.rank,.rank],.fork [.rank,.rank],.fork [.rank]],.fork [.fork [.rank,.rank],.fork [.rank]],
  .fork [.fork [.rank]]]

theorem pass5x4 : start book 5 4 plan5x4 = true := by decide +kernel

def plan5x5 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 7 (.leaf 545) (.leaf 547)) (.leaf 92)),
  .rank,.rank,.rank,.rank],.rank,.rank,.rank,.rank],.rank,.rank,.rank,.rank],.rank,.rank,.rank,.rank],.rank,
  .rank,.rank,.rank],.rank,.rank,.rank,.rank],.fork [.rank,.rank,.rank,.rank],.fork [.rank,.rank,.rank],
  .fork [.rank,.rank],.fork [.rank]],.fork [.fork [.rank,.rank,.rank,.rank],.fork [.rank,.rank,.rank],
  .fork [.rank,.rank],.fork [.rank]],.fork [.fork [.rank,.rank,.rank],.fork [.rank,.rank],.fork [.rank]],
  .fork [.fork [.rank,.rank],.fork [.rank]],
  .fork [.fork [.rank]]]

theorem pass5x5 : start book 5 5 plan5x5 = true := by decide +kernel

def plan6x1 : Plan :=
  .fork [.fork [.fork [.rank]]]

theorem pass6x1 : start book 6 1 plan6x1 = true := by decide +kernel

def plan6x2 : Plan :=
  .fork [.fork [.fork [.rank,.rank],.fork [.rank]],
  .fork [.fork [.rank]]]

theorem pass6x2 : start book 6 2 plan6x2 = true := by decide +kernel

def plan6x3 : Plan :=
  .fork [.fork [.fork [.rank,.rank,.rank],.fork [.rank,.rank],.fork [.rank]],.fork [.fork [.rank,.rank],
  .fork [.rank]],
  .fork [.fork [.rank]]]

theorem pass6x3 : start book 6 3 plan6x3 = true := by decide +kernel

def plan6x4 : Plan :=
  .fork [.fork [.fork [.rank,.rank,.rank,.rank],.fork [.rank,.rank,.rank],.fork [.rank,.rank],.fork [.rank]],
  .fork [.fork [.rank,.rank,.rank],.fork [.rank,.rank],.fork [.rank]],.fork [.fork [.rank,.rank],.fork [.rank]],
  .fork [.fork [.rank]]]

theorem pass6x4 : start book 6 4 plan6x4 = true := by decide +kernel

def plan6x5 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 6 (.leaf 422) (.leaf 92)) (.link 5 (.leaf 59) (.leaf 92))) (.leaf 0)),
  .rank,.rank,.rank],.rank,.rank,.rank,.rank],.rank,.rank,.rank,.rank],.rank,.rank,.rank,.rank],.rank,.rank,
  .rank,.rank],.rank,.rank,.rank,.route 1],.fork [.rank,.rank,.rank,.rank],.fork [.rank,.rank,.rank],
  .fork [.rank,.rank],.route 0],.fork [.fork [.rank,.rank,.rank,.rank],.fork [.rank,.rank,.rank],.fork [.rank,
  .rank],.fork [.rank]],.fork [.fork [.rank,.rank,.rank],.fork [.rank,.rank],.fork [.rank]],.fork [.fork [.rank,
  .rank],.fork [.rank]],
  .fork [.fork [.rank]]]

theorem pass6x5 : start book 6 5 plan6x5 = true := by decide +kernel

def plan6x6 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 5 (.leaf 529) (.leaf 47)) (.link 6 (.leaf 59) (.leaf 532))),
  .fork [.unit (.link 0 (.link 7 (.link 7 (.leaf 536) (.leaf 535)) (.leaf 92)) (.leaf 32))]],
  .fork [.unit (.link 0 (.link 5 (.leaf 529) (.leaf 47)) (.link 6 (.leaf 59) (.leaf 533))),
  .fork [.unit (.link 0 (.link 7 (.link 7 (.leaf 537) (.leaf 535)) (.leaf 92)) (.leaf 32))],
  .fork [.fork [.unit (.link 0 (.link 5 (.leaf 528) (.leaf 276)) (.link 6 (.leaf 16) (.leaf 534)))]]],
  .fork [.unit (.link 0 (.link 5 (.leaf 530) (.leaf 47)) (.link 6 (.leaf 59) (.leaf 533))),
  .fork [.unit (.link 0 (.link 7 (.leaf 199) (.link 5 (.leaf 92) (.leaf 178))) (.leaf 32))],
  .fork [.unit (.link 0 (.link 7 (.leaf 422) (.link 5 (.leaf 176) (.leaf 27))) (.leaf 32)),.rank],.rank],
  .fork [.fork [.unit (.link 0 (.leaf 393) (.link 7 (.leaf 423) (.leaf 448))),.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 6 (.leaf 540) (.leaf 47)) (.link 5 (.leaf 47) (.leaf 59))) (.leaf 9)),
  .fork [.unit (.link 0 (.link 7 (.leaf 400) (.link 7 (.leaf 27) (.link 4 (.leaf 32) (.leaf 47)))) (.leaf 92))],
  .fork [.unit (.link 0 (.link 7 (.leaf 423) (.link 6 (.leaf 449) (.leaf 9))) (.leaf 32)),.rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 4 (.leaf 445) (.leaf 9)) (.link 7 (.leaf 199) (.leaf 109)))],
  .fork [.unit (.link 0 (.leaf 394) (.link 7 (.leaf 423) (.leaf 448))),.rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 7 (.leaf 423) (.link 6 (.leaf 9) (.leaf 185))) (.leaf 92)),.rank,.rank],
  .rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 400) (.link 4 (.leaf 47) (.leaf 92))) (.leaf 92)) (.leaf 9)),
  .rank],
  .fork [.unit (.link 0 (.link 7 (.leaf 423) (.link 6 (.leaf 9) (.link 3 (.leaf 9) (.leaf 27)))) (.leaf 92)),
  .rank,.rank],.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 5 (.leaf 541) (.leaf 47)) (.leaf 542)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 5 (.leaf 380) (.leaf 27)) (.link 6 (.leaf 450) (.leaf 92)))],
  .fork [.unit (.link 0 (.link 7 (.leaf 422) (.link 5 (.leaf 177) (.leaf 27))) (.leaf 32)),.rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.leaf 395) (.link 7 (.leaf 423) (.leaf 448))),.rank],
  .fork [.unit (.link 0 (.link 7 (.leaf 423) (.leaf 92)) (.link 4 (.leaf 6) (.link 0 (.leaf 16) (.leaf 32)))),
  .rank,.rank],.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 7 (.link 0 (.leaf 297) (.link 4 (.leaf 47) (.leaf 92))) (.leaf 92)) (.leaf 92)),
  .rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 5 (.leaf 525) (.leaf 92)) (.link 6 (.leaf 92) (.leaf 527))),
  .rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.leaf 199) (.link 5 (.leaf 415) (.leaf 92))) (.leaf 4))],
  .fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 415) (.link 4 (.leaf 27) (.leaf 92))) (.leaf 92)) (.leaf 4)),
  .rank],
  .fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 423) (.link 4 (.leaf 27) (.leaf 92))) (.leaf 32)) (.leaf 4)),
  .rank,.rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 7 (.link 0 (.leaf 298) (.link 4 (.leaf 47) (.leaf 92))) (.leaf 92)) (.leaf 92)),
  .rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 423) (.leaf 4)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 9)),
  .rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank,.rank],.rank,
  .rank,.route 1,.route 1],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 5 (.leaf 315) (.leaf 109)) (.link 6 (.leaf 450) (.leaf 92))),
  .rank],.fork [.unit (.link 0 (.link 7 (.leaf 409) (.leaf 424)) (.link 4 (.leaf 1) (.leaf 92))),.rank,.rank],
  .rank,.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 423) (.leaf 92)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 1)),
  .rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank,.rank],.rank,.rank,.rank,.rank],
  .rank,.rank,.rank,.route 1],.fork [.rank,.rank,.rank,.rank],.fork [.rank,.rank,.rank],.route 0,.route 0],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 6 (.leaf 133) (.leaf 422)) (.link 5 (.leaf 59) (.leaf 92))),
  .rank,.rank],.fork [.unit (.link 0 (.link 6 (.leaf 149) (.leaf 422)) (.link 5 (.leaf 32) (.leaf 109))),.rank,
  .rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank,.rank],.rank,.rank,.rank,.rank],.rank,.rank,.rank,.rank],
  .rank,.rank,.rank,.route 1],.fork [.rank,.rank,.rank,.rank],.fork [.rank,.rank,.rank],.fork [.rank,.rank],
  .route 0],.fork [.fork [.rank,.rank,.rank,.rank],.fork [.rank,.rank,.rank],.fork [.rank,.rank],.fork [.rank]],
  .fork [.fork [.rank,.rank,.rank],.fork [.rank,.rank],.fork [.rank]],.fork [.fork [.rank,.rank],.fork [.rank]],
  .fork [.fork [.rank]]]

theorem pass6x6 : start book 6 6 plan6x6 = true := by decide +kernel

def plan7x1 : Plan :=
  .fork [.fork [.fork [.rank]]]

theorem pass7x1 : start book 7 1 plan7x1 = true := by decide +kernel

def plan7x2 : Plan :=
  .fork [.fork [.fork [.rank,.rank],.fork [.rank]],
  .fork [.fork [.rank]]]

theorem pass7x2 : start book 7 2 plan7x2 = true := by decide +kernel

def plan7x3 : Plan :=
  .fork [.fork [.fork [.rank,.rank,.rank],.fork [.rank,.rank],.fork [.rank]],.fork [.fork [.rank,.rank],
  .fork [.rank]],
  .fork [.fork [.rank]]]

theorem pass7x3 : start book 7 3 plan7x3 = true := by decide +kernel

def plan7x4 : Plan :=
  .fork [.fork [.fork [.rank,.rank,.rank,.rank],.fork [.rank,.rank,.rank],.fork [.rank,.route 3],.fork [.rank]],
  .fork [.fork [.rank,.rank,.rank],.fork [.rank,.rank],.fork [.rank]],.fork [.fork [.rank,.rank],.fork [.rank]],
  .fork [.fork [.rank]]]

theorem pass7x4 : start book 7 4 plan7x4 = true := by decide +kernel

def plan7x5 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 5 (.leaf 256) (.leaf 59)) (.link 6 (.leaf 422) (.leaf 92))) (.leaf 0)),
  .rank,.rank],
  .fork [.unit (.link 0 (.link 10 (.link 6 (.leaf 422) (.link 4 (.leaf 0) (.leaf 92))) (.link 5 (.leaf 32) (.leaf 109))) (.leaf 0)),
  .rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank,.rank],.rank,.rank,.rank,.rank],.rank,.rank,.rank,
  .rank],.rank,.rank,.rank,.route 1],.fork [.rank,.rank,.rank,.route 6],.fork [.rank,.route 3,.route 3],
  .fork [.rank,.route 3],.route 0],.fork [.fork [.rank,.rank,.rank,.rank],.fork [.rank,.rank,.rank],.fork [.rank,
  .route 3],.route 2],.fork [.fork [.rank,.rank,.rank],.fork [.rank,.rank],.fork [.rank]],.fork [.fork [.rank,
  .rank],.fork [.rank]],
  .fork [.fork [.rank]]]

theorem pass7x5 : start book 7 5 plan7x5 = true := by decide +kernel

def plan7x6 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.leaf 449) (.link 7 (.leaf 32) (.link 4 (.leaf 32) (.leaf 47)))) (.leaf 489))],
  .fork [.unit (.link 0 (.link 10 (.link 5 (.leaf 190) (.leaf 32)) (.link 6 (.leaf 198) (.leaf 32))) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 7 (.link 6 (.leaf 449) (.leaf 402)) (.leaf 92)) (.leaf 32)) (.leaf 0))]],
  .fork [.unit (.link 0 (.link 7 (.leaf 199) (.link 5 (.leaf 256) (.leaf 178))) (.leaf 32)),
  .fork [.unit (.link 0 (.link 10 (.link 7 (.link 6 (.leaf 382) (.link 3 (.leaf 27) (.leaf 47))) (.leaf 92)) (.leaf 32)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 10 (.leaf 181) (.link 6 (.leaf 276) (.link 6 (.leaf 27) (.link 3 (.leaf 27) (.leaf 27))))) (.leaf 0))]]],
  .fork [.fork [.unit (.link 0 (.leaf 31) (.link 7 (.leaf 199) (.link 5 (.leaf 92) (.leaf 178))))],
  .fork [.unit (.link 0 (.link 10 (.link 7 (.leaf 382) (.link 6 (.leaf 92) (.leaf 402))) (.leaf 92)) (.leaf 0)),
  .rank],.rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 5 (.leaf 191) (.leaf 32)) (.link 6 (.leaf 198) (.leaf 32))) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 7 (.link 6 (.leaf 438) (.link 3 (.leaf 27) (.leaf 47))) (.leaf 92)) (.leaf 32)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 10 (.leaf 182) (.link 6 (.leaf 276) (.link 6 (.leaf 27) (.link 3 (.leaf 27) (.leaf 27))))) (.leaf 0))]]],
  .fork [.unit (.link 0 (.link 10 (.leaf 199) (.link 5 (.leaf 400) (.leaf 448))) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 198) (.leaf 402)) (.leaf 92)) (.leaf 9)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 10 (.link 7 (.leaf 367) (.link 6 (.leaf 92) (.link 3 (.leaf 27) (.leaf 27)))) (.leaf 92)) (.leaf 0)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 7 (.leaf 382) (.link 6 (.leaf 92) (.link 3 (.leaf 9) (.leaf 47)))) (.leaf 92)) (.leaf 0)),
  .rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 198) (.link 3 (.leaf 9) (.leaf 47))) (.leaf 92)) (.leaf 9)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 151) (.link 3 (.leaf 27) (.leaf 47))) (.leaf 92)) (.leaf 92)) (.leaf 0)),
  .rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 5 (.leaf 371) (.leaf 9)) (.leaf 422)) (.leaf 92)) (.leaf 0)),
  .rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 7 (.link 5 (.leaf 415) (.leaf 0)) (.link 6 (.leaf 395) (.leaf 47))) (.leaf 32)),
  .fork [.unit (.link 0 (.link 10 (.leaf 183) (.link 6 (.leaf 27) (.link 0 (.leaf 92) (.link 3 (.leaf 27) (.leaf 47))))) (.leaf 0))],
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 449) (.leaf 32)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 6)) (.leaf 0)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 5 (.leaf 305) (.leaf 415)) (.link 5 (.leaf 59) (.leaf 92))) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 180) (.leaf 413)) (.link 4 (.leaf 27) (.leaf 92))) (.leaf 0)),
  .rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 6 (.leaf 422) (.leaf 92)) (.link 5 (.leaf 6) (.leaf 379))) (.leaf 0)),
  .rank,.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 198) (.leaf 9)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 6)) (.leaf 0)),
  .rank],
  .fork [.unit (.link 0 (.link 10 (.link 6 (.leaf 289) (.leaf 422)) (.link 5 (.leaf 32) (.leaf 109))) (.leaf 0)),
  .rank,.rank],.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 5 (.leaf 380) (.leaf 6)) (.link 6 (.leaf 422) (.leaf 92))) (.leaf 0)),
  .rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.leaf 199) (.link 5 (.leaf 256) (.leaf 415))) (.leaf 4)),
  .fork [.unit (.link 0 (.link 10 (.link 7 (.leaf 198) (.link 5 (.leaf 32) (.link 3 (.leaf 4) (.leaf 47)))) (.leaf 92)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 5 (.leaf 163) (.leaf 416)) (.link 5 (.leaf 32) (.leaf 109))) (.leaf 0)),
  .rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 4 (.leaf 266) (.leaf 92)) (.link 6 (.leaf 450) (.leaf 92))) (.leaf 0)),
  .rank],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 423) (.leaf 402)) (.leaf 92)) (.leaf 4)) (.leaf 0)),
  .rank,.rank],.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 423) (.link 3 (.leaf 9) (.leaf 47))) (.leaf 92)) (.leaf 4)) (.leaf 0)),
  .rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 422) (.leaf 4)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 6)) (.leaf 0)),
  .rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,
  .route 1,.route 1],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 7 (.leaf 198) (.link 5 (.leaf 415) (.leaf 1))) (.leaf 92)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 152) (.link 3 (.leaf 27) (.leaf 47))) (.leaf 92)) (.leaf 92)) (.leaf 0)),
  .rank],
  .fork [.unit (.link 0 (.link 10 (.link 7 (.leaf 369) (.link 6 (.leaf 92) (.link 3 (.leaf 27) (.leaf 27)))) (.leaf 92)) (.leaf 0)),
  .rank,.rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 5 (.leaf 90) (.leaf 59)) (.link 6 (.leaf 422) (.leaf 92))) (.leaf 0)),
  .rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 5 (.leaf 241) (.leaf 109)) (.link 6 (.leaf 422) (.leaf 92))) (.leaf 0)),
  .rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank,.rank],.rank,
  .rank,.route 6,.route 1],.fork [.rank,.rank,.rank,.route 6],.fork [.rank,.rank,.rank],.route 0,.route 0],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 6 (.leaf 144) (.leaf 198)) (.link 5 (.leaf 59) (.leaf 92))) (.leaf 0)),
  .rank],
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 153) (.link 3 (.leaf 27) (.leaf 47))) (.leaf 92)) (.leaf 92)) (.leaf 0)),
  .rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 5 (.leaf 149) (.leaf 16)) (.link 6 (.leaf 422) (.leaf 92))) (.leaf 0)),
  .rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank,.rank],.rank,.rank,.rank,.rank],
  .rank,.rank,.rank,.route 1],.fork [.rank,.rank,.rank,.route 6],.fork [.rank,.rank,.route 4],.route 2,.route 0],
  .fork [.fork [.rank,.rank,.rank,.route 5],.fork [.rank,.rank,.rank],.fork [.rank,.rank],.route 2],
  .fork [.fork [.rank,.rank,.rank],.fork [.rank,.rank],.fork [.rank]],.fork [.fork [.rank,.rank],.fork [.rank]],
  .fork [.fork [.rank]]]

theorem pass7x6 : start book 7 6 plan7x6 = true := by decide +kernel

#print axioms pass7x6
end
end KiwiLean.S0047.FiniteCore.Prefix.Fifty
