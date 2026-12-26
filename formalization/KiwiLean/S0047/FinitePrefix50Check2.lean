import KiwiLean.S0047.FinitePrefix50Book

namespace KiwiLean.S0047.FiniteCore.Prefix.Fifty
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan8x1 : Plan :=
  .fork [.fork [.fork [.rank]]]

theorem pass8x1 : start book 8 1 plan8x1 = true := by decide +kernel

def plan8x2 : Plan :=
  .fork [.fork [.fork [.rank,.rank],.fork [.rank]],
  .fork [.fork [.rank]]]

theorem pass8x2 : start book 8 2 plan8x2 = true := by decide +kernel

def plan8x3 : Plan :=
  .fork [.fork [.fork [.rank,.rank,.route 10],.fork [.rank,.rank],.fork [.rank]],.fork [.fork [.rank,.rank],
  .fork [.rank]],
  .fork [.fork [.rank]]]

theorem pass8x3 : start book 8 3 plan8x3 = true := by decide +kernel

def plan8x4 : Plan :=
  .fork [.fork [.fork [.rank,.rank,.route 10,.route 10],.fork [.rank,.rank,.route 10],.fork [.rank,.route 3],
  .route 8],.fork [.fork [.rank,.rank,.route 10],.fork [.rank,.route 9],.fork [.rank]],.fork [.fork [.rank,
  .rank],.fork [.rank]],
  .fork [.fork [.rank]]]

theorem pass8x4 : start book 8 4 plan8x4 = true := by decide +kernel

def plan8x5 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 415) (.leaf 92)) (.link 5 (.leaf 59) (.leaf 92))) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .rank],
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 416) (.leaf 92)) (.link 5 (.leaf 59) (.leaf 92))) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 7 (.leaf 423) (.leaf 92)) (.link 4 (.leaf 0) (.link 0 (.leaf 16) (.leaf 92)))) (.leaf 0)) (.leaf 0)),
  .rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank,.rank],.rank,.rank,.rank,.rank],
  .rank,.rank,.rank,.route 1],.fork [.rank,.rank,.rank,.route 6],.fork [.rank,.route 3,.route 3],.route 8,
  .route 0],.fork [.fork [.rank,.rank,.rank,.route 14],.fork [.rank,.route 9,.route 9],.fork [.rank,.route 3],
  .route 2],.fork [.fork [.rank,.rank,.rank],.fork [.rank,.route 9],.route 7],.fork [.fork [.rank,.rank],
  .fork [.rank]],
  .fork [.fork [.rank]]]

theorem pass8x5 : start book 8 5 plan8x5 = true := by decide +kernel

def plan8x6 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 7 (.link 6 (.leaf 449) (.link 3 (.leaf 27) (.leaf 27))) (.leaf 487)) (.leaf 32)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 7 (.leaf 256) (.link 6 (.leaf 449) (.leaf 402))) (.leaf 32)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 10 (.link 7 (.link 6 (.leaf 382) (.link 3 (.leaf 47) (.leaf 47))) (.leaf 487)) (.leaf 32)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 7 (.leaf 449) (.link 5 (.leaf 32) (.leaf 178))) (.leaf 92)) (.leaf 0)) (.leaf 0))]],
  .fork [.unit (.link 0 (.link 0 (.link 0 (.leaf 393) (.link 5 (.leaf 415) (.leaf 448))) (.leaf 0)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 0 (.leaf 393) (.link 5 (.leaf 416) (.leaf 448))) (.leaf 0)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 7 (.leaf 382) (.link 6 (.leaf 276) (.leaf 402))) (.leaf 487)) (.leaf 0))]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 7 (.leaf 382) (.link 5 (.leaf 92) (.leaf 178))) (.leaf 92)) (.leaf 0)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 6 (.leaf 382) (.leaf 439)) (.link 5 (.leaf 59) (.leaf 276))) (.leaf 0)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 7 (.link 5 (.leaf 382) (.leaf 178)) (.leaf 322)) (.leaf 32)) (.leaf 0)) (.leaf 0))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 7 (.leaf 382) (.link 5 (.leaf 16) (.leaf 178))) (.leaf 361)) (.leaf 0)) (.leaf 0))]]]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 5 (.leaf 405) (.leaf 9)) (.link 6 (.leaf 198) (.leaf 32))) (.leaf 0)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 5 (.leaf 438) (.leaf 109)) (.link 4 (.leaf 27) (.link 0 (.leaf 32) (.leaf 32)))) (.leaf 0)) (.leaf 0))]],
  .fork [.unit (.link 0 (.link 0 (.link 0 (.leaf 394) (.link 5 (.leaf 415) (.leaf 448))) (.leaf 0)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 0 (.leaf 394) (.link 5 (.leaf 416) (.leaf 448))) (.leaf 0)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 7 (.leaf 367) (.link 6 (.leaf 276) (.link 3 (.leaf 27) (.leaf 27)))) (.leaf 487)) (.leaf 0))]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 6 (.leaf 439) (.leaf 400)) (.link 5 (.leaf 59) (.leaf 92))) (.leaf 0)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 7 (.leaf 438) (.link 5 (.leaf 92) (.leaf 178))) (.leaf 92)) (.leaf 0)) (.leaf 0)),
  .rank],.rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.leaf 256) (.link 6 (.leaf 198) (.link 3 (.leaf 9) (.leaf 47)))) (.leaf 9)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 6 (.leaf 333) (.leaf 198)) (.link 5 (.leaf 32) (.leaf 109))) (.leaf 0)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 6 (.leaf 343) (.leaf 416)) (.link 5 (.leaf 32) (.leaf 109))) (.leaf 0)) (.leaf 0)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 7 (.leaf 400) (.link 5 (.leaf 371) (.leaf 92))) (.leaf 92)) (.leaf 0)) (.leaf 0)),
  .rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 6 (.leaf 343) (.leaf 422)) (.link 5 (.leaf 0) (.link 0 (.leaf 9) (.leaf 109)))) (.leaf 0)),
  .rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 5 (.leaf 415) (.leaf 0)) (.link 5 (.leaf 409) (.leaf 27))) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.leaf 170) (.link 3 (.leaf 27) (.link 0 (.leaf 27) (.leaf 47)))) (.leaf 92)) (.leaf 0)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 0 (.leaf 170) (.link 6 (.leaf 276) (.link 6 (.leaf 27) (.link 3 (.leaf 27) (.leaf 27))))) (.leaf 0)) (.leaf 0))]]],
  .fork [.unit (.link 0 (.link 0 (.link 0 (.leaf 395) (.link 5 (.leaf 415) (.leaf 448))) (.leaf 0)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 0 (.leaf 395) (.link 5 (.leaf 416) (.leaf 448))) (.leaf 0)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 7 (.leaf 338) (.link 6 (.leaf 92) (.link 3 (.leaf 27) (.leaf 27)))) (.leaf 92)) (.leaf 0)) (.leaf 0)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 5 (.leaf 382) (.leaf 109)) (.link 6 (.leaf 180) (.leaf 92))) (.leaf 0)) (.leaf 0)),
  .rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 6 (.leaf 271) (.leaf 198)) (.link 5 (.leaf 59) (.leaf 92))) (.leaf 0)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 7 (.leaf 297) (.link 6 (.leaf 92) (.link 3 (.leaf 27) (.leaf 47)))) (.leaf 92)) (.leaf 0)) (.leaf 0)),
  .rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 4 (.leaf 265) (.leaf 16)) (.link 7 (.leaf 423) (.leaf 92))) (.leaf 0)) (.leaf 0)),
  .rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 5 (.leaf 415) (.leaf 92)) (.link 6 (.leaf 92) (.leaf 437))) (.leaf 0)) (.leaf 0)),
  .rank],
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 6 (.leaf 422) (.leaf 118)) (.link 5 (.leaf 32) (.leaf 109))) (.leaf 0)) (.leaf 0)),
  .rank,.rank],.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 199) (.link 5 (.leaf 415) (.leaf 489))) (.leaf 4)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 6 (.leaf 159) (.leaf 415)) (.link 5 (.leaf 32) (.leaf 109))) (.leaf 0)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 7 (.leaf 154) (.link 6 (.leaf 92) (.link 3 (.leaf 27) (.leaf 27)))) (.leaf 92)) (.leaf 0)) (.leaf 0)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.leaf 396) (.link 5 (.leaf 415) (.leaf 448))) (.leaf 0)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 7 (.leaf 298) (.link 6 (.leaf 92) (.link 3 (.leaf 27) (.leaf 47)))) (.leaf 92)) (.leaf 0)) (.leaf 0)),
  .rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 4 (.leaf 266) (.leaf 16)) (.link 7 (.leaf 423) (.leaf 92))) (.leaf 0)) (.leaf 0)),
  .rank,.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 415) (.leaf 4)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 9)) (.leaf 0)) (.leaf 0)),
  .rank],
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 416) (.leaf 4)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 9)) (.leaf 0)) (.leaf 0)),
  .rank,.rank],.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 6 (.leaf 55) (.leaf 422)) (.link 5 (.leaf 59) (.leaf 92))) (.leaf 0)) (.leaf 0)),
  .rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 7 (.leaf 423) (.leaf 92)) (.link 4 (.leaf 429) (.leaf 92))) (.leaf 0)) (.leaf 0)),
  .rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.route 1,
  .route 1],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 6 (.leaf 198) (.leaf 47)) (.link 5 (.leaf 59) (.leaf 258))) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 6 (.leaf 334) (.leaf 198)) (.link 5 (.leaf 32) (.leaf 109))) (.leaf 0)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 6 (.leaf 357) (.leaf 449)) (.link 5 (.leaf 59) (.leaf 92))) (.leaf 0)) (.leaf 0)),
  .rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 9 (.link 5 (.leaf 415) (.leaf 92)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 1)) (.leaf 0)) (.leaf 0)),
  .rank],
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 9 (.link 5 (.leaf 416) (.leaf 92)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 1)) (.leaf 0)) (.leaf 0)),
  .rank,.rank],.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 6 (.leaf 422) (.leaf 432)) (.link 5 (.leaf 59) (.leaf 92))) (.leaf 0)) (.leaf 0)),
  .rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 7 (.leaf 423) (.leaf 92)) (.link 4 (.leaf 466) (.leaf 92))) (.leaf 0)) (.leaf 0)),
  .rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,
  .route 6,.route 1],.fork [.rank,.route 3,.route 3,.route 3],.fork [.rank,.route 3,.route 3],.route 0,.route 0],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 6 (.leaf 274) (.leaf 198)) (.link 5 (.leaf 59) (.leaf 92))) (.leaf 0)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 6 (.leaf 335) (.leaf 198)) (.link 5 (.leaf 32) (.leaf 109))) (.leaf 0)) (.leaf 0)),
  .rank],
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 4 (.leaf 87) (.leaf 32)) (.link 7 (.leaf 423) (.leaf 92))) (.leaf 0)) (.leaf 0)),
  .rank,.rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 4 (.leaf 133) (.leaf 16)) (.link 7 (.leaf 423) (.leaf 92))) (.leaf 0)) (.leaf 0)),
  .rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 7 (.leaf 423) (.leaf 92)) (.link 4 (.leaf 224) (.leaf 92))) (.leaf 0)) (.leaf 0)),
  .rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank,.rank],.rank,
  .rank,.route 14,.route 1],.fork [.rank,.rank,.rank,.route 6],.fork [.rank,.route 3,.route 3],.route 2,
  .route 0],.fork [.fork [.rank,.rank,.rank,.route 5],.fork [.rank,.rank,.route 13],.route 7,.route 2],
  .fork [.fork [.rank,.rank,.rank],.fork [.rank,.rank],.route 7],.fork [.fork [.rank,.rank],.fork [.rank]],
  .fork [.fork [.rank]]]

theorem pass8x6 : start book 8 6 plan8x6 = true := by decide +kernel

#print axioms pass8x6
end
end KiwiLean.S0047.FiniteCore.Prefix.Fifty
