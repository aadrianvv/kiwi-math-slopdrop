import KiwiLean.S0047.FinitePrefixBranches
import KiwiLean.S0047.FinitePrefix50Book

namespace KiwiLean.S0047.FiniteCore.Prefix.Fifty
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan8x7x7x7x7x7 : Plan :=
  .fork [.unit (.link 0 (.leaf 31) (.link 7 (.leaf 179) (.link 6 (.leaf 176) (.leaf 185)))),
  .fork [.unit (.link 0 (.link 10 (.link 8 (.leaf 393) (.link 6 (.leaf 378) (.leaf 402))) (.leaf 9)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 7 (.link 4 (.leaf 358) (.leaf 27)) (.leaf 184)) (.leaf 32)) (.leaf 9)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 382) (.leaf 47)) (.leaf 184)) (.leaf 9)) (.leaf 9)) (.leaf 0))]],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 7 (.link 4 (.leaf 318) (.leaf 27)) (.leaf 402)) (.leaf 32)) (.leaf 9)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 438) (.leaf 47)) (.leaf 184)) (.leaf 9)) (.leaf 9)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 7 (.link 4 (.leaf 358) (.leaf 9)) (.leaf 178)) (.leaf 92)) (.leaf 9)) (.leaf 0))]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 7 (.link 4 (.leaf 318) (.leaf 27)) (.link 3 (.leaf 9) (.leaf 47))) (.leaf 32)) (.leaf 9)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 445) (.link 5 (.leaf 400) (.leaf 147))) (.leaf 9)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 358) (.leaf 9)) (.link 4 (.leaf 27) (.leaf 92))) (.leaf 9)) (.leaf 9)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 5 (.leaf 371) (.leaf 276)) (.link 6 (.leaf 16) (.leaf 345))) (.leaf 9)) (.leaf 0))]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 0 (.link 4 (.leaf 398) (.leaf 9)) (.link 4 (.leaf 9) (.link 0 (.leaf 9) (.leaf 92)))) (.leaf 9)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 7 (.link 6 (.leaf 343) (.link 3 (.leaf 9) (.leaf 9))) (.link 4 (.leaf 9) (.leaf 276))) (.leaf 32)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 343) (.link 7 (.leaf 371) (.link 4 (.leaf 9) (.leaf 322)))) (.leaf 9)) (.leaf 0))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.leaf 333) (.link 4 (.leaf 9) (.leaf 361))) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 9)) (.leaf 0))]]]]]]]

theorem pass8x7x7x7x7x7 : verify book 61 [8,7,7,7,7,7] 7 7 plan8x7x7x7x7x7 = true := by decide +kernel

def plan8x7x7x7x7x6 : Plan :=
  .fork [.fork [.unit (.link 0 (.link 10 (.link 0 (.link 5 (.link 0 (.leaf 385) (.leaf 27)) (.leaf 27)) (.leaf 184)) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 173) (.link 5 (.leaf 47) (.leaf 178))) (.link 4 (.leaf 6) (.leaf 16))) (.leaf 0))]],
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.link 5 (.leaf 176) (.leaf 27)) (.link 3 (.leaf 27) (.leaf 27))) (.leaf 9)) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 7 (.link 4 (.leaf 319) (.leaf 47)) (.leaf 184)) (.leaf 32)) (.leaf 9)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.leaf 393) (.link 6 (.leaf 382) (.leaf 401))) (.leaf 9)) (.leaf 0))]]],
  .fork [.unit (.link 0 (.link 10 (.link 8 (.leaf 343) (.link 6 (.leaf 449) (.leaf 449))) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 358) (.leaf 47)) (.leaf 372)) (.leaf 32)) (.leaf 9)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 382) (.leaf 47)) (.link 3 (.leaf 6) (.leaf 47))) (.leaf 9)) (.leaf 9)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.link 5 (.leaf 371) (.leaf 9)) (.leaf 402)) (.leaf 92)) (.leaf 6)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 310) (.leaf 185)) (.link 4 (.leaf 16) (.leaf 276))) (.leaf 6)) (.leaf 0))]]]],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 4 (.leaf 145) (.leaf 27)) (.link 6 (.leaf 198) (.leaf 9))) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 0 (.leaf 394) (.link 4 (.leaf 27) (.link 0 (.leaf 92) (.leaf 147)))) (.leaf 6)) (.leaf 0))]],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.link 5 (.leaf 371) (.leaf 9)) (.link 3 (.leaf 9) (.leaf 47))) (.leaf 92)) (.leaf 6)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 310) (.link 3 (.leaf 9) (.leaf 27))) (.link 4 (.leaf 16) (.leaf 276))) (.leaf 6)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.leaf 382) (.link 4 (.leaf 9) (.leaf 322))) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 6)) (.leaf 0))]]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.leaf 425) (.link 5 (.leaf 151) (.leaf 151))) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 5 (.leaf 333) (.leaf 276)) (.link 5 (.leaf 59) (.leaf 337))) (.leaf 6)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.leaf 438) (.link 4 (.leaf 9) (.leaf 322))) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 6)) (.leaf 0))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 0 (.link 4 (.leaf 358) (.leaf 361)) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 9)) (.leaf 6)) (.leaf 0))]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 5 (.leaf 151) (.leaf 151)) (.link 5 (.leaf 9) (.leaf 381))) (.leaf 6)) (.leaf 0))]]]]]]]]

theorem pass8x7x7x7x7x6 : verify book 61 [8,7,7,7,7,6] 6 8 plan8x7x7x7x7x6 = true := by decide +kernel

def plan8x7x7x7x7x5 : Plan :=
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.leaf 158) (.link 6 (.leaf 449) (.leaf 449))) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 0 (.link 5 (.link 0 (.leaf 385) (.leaf 27)) (.leaf 27)) (.link 3 (.leaf 6) (.leaf 47))) (.leaf 6)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 198) (.link 6 (.leaf 16) (.leaf 185))) (.leaf 101)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 385) (.leaf 401)) (.link 4 (.leaf 16) (.leaf 32))) (.leaf 6)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 311) (.leaf 185)) (.link 4 (.leaf 16) (.leaf 276))) (.leaf 6)) (.leaf 0))]]]],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.link 5 (.leaf 177) (.leaf 27)) (.link 3 (.leaf 27) (.leaf 27))) (.leaf 9)) (.leaf 6)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 7 (.link 4 (.leaf 319) (.leaf 47)) (.link 3 (.leaf 6) (.leaf 47))) (.leaf 32)) (.leaf 9)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 387) (.leaf 401)) (.link 4 (.leaf 16) (.leaf 32))) (.leaf 6)) (.leaf 0))]],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 311) (.link 3 (.leaf 9) (.leaf 47))) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 6)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 311) (.link 3 (.leaf 9) (.leaf 27))) (.link 4 (.leaf 16) (.leaf 276))) (.leaf 6)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.link 5 (.leaf 371) (.leaf 6)) (.leaf 178)) (.leaf 322)) (.leaf 6)) (.leaf 0))]]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 76) (.link 6 (.leaf 400) (.link 3 (.leaf 47) (.leaf 47)))) (.leaf 9)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 400) (.link 4 (.leaf 27) (.leaf 281))) (.leaf 92)) (.leaf 6)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 0 (.link 4 (.leaf 444) (.leaf 9)) (.link 4 (.leaf 131) (.leaf 276))) (.leaf 6)) (.leaf 0))]]],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 0 (.link 3 (.leaf 303) (.leaf 9)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 9)) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 5 (.leaf 367) (.leaf 276)) (.link 5 (.leaf 59) (.leaf 293))) (.leaf 6)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.leaf 358) (.link 4 (.leaf 9) (.leaf 322))) (.leaf 372)) (.leaf 6)) (.leaf 0))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.leaf 393) (.link 4 (.leaf 281) (.leaf 361))) (.leaf 9)) (.leaf 6)) (.leaf 0))]]]]]],
  reserve20,
  reserve20]

theorem pass8x7x7x7x7x5 : verify book 61 [8,7,7,7,7,5] 5 9 plan8x7x7x7x7x5 = true := by decide +kernel

def plan8x7x7x7x7x4 : Plan :=
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 7 (.link 6 (.leaf 441) (.link 3 (.leaf 27) (.leaf 47))) (.leaf 110)) (.leaf 32)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 368) (.leaf 401)) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 6)) (.leaf 0))]],
  .fork [.unit (.link 0 (.link 10 (.link 7 (.leaf 447) (.link 5 (.leaf 177) (.leaf 47))) (.leaf 98)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 0 (.link 4 (.leaf 447) (.leaf 92)) (.link 4 (.leaf 32) (.leaf 434))) (.leaf 6)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 7 (.link 6 (.leaf 158) (.leaf 372)) (.link 4 (.leaf 6) (.leaf 276))) (.leaf 32)) (.leaf 0))]]],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 325) (.leaf 401)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 5 (.leaf 385) (.leaf 276)) (.link 5 (.leaf 59) (.leaf 94))) (.leaf 6)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 5 (.leaf 382) (.leaf 32)) (.link 5 (.leaf 118) (.leaf 330))) (.leaf 6)) (.leaf 0))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 0 (.link 4 (.leaf 76) (.leaf 16)) (.link 4 (.leaf 171) (.leaf 361))) (.leaf 6)) (.leaf 0))]]]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 400) (.link 4 (.leaf 47) (.leaf 101))) (.leaf 92)) (.leaf 6)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 10 (.link 8 (.leaf 425) (.link 5 (.leaf 297) (.leaf 365))) (.leaf 6)) (.leaf 0)),
  .rank],.rank],.rank,.rank],.rank,
  .rank]

theorem pass8x7x7x7x7x4 : verify book 61 [8,7,7,7,7,4] 4 10 plan8x7x7x7x7x4 = true := by decide +kernel

def plan8x7x7x7x7x3 : Plan :=
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.leaf 425) (.link 5 (.leaf 177) (.leaf 98))) (.leaf 6)) (.leaf 0)),
  .rank],.rank,.rank],.rank,.rank],.rank,
  .rank]

theorem pass8x7x7x7x7x3 : verify book 61 [8,7,7,7,7,3] 3 11 plan8x7x7x7x7x3 = true := by decide +kernel

def plan8x7x7x7x7x2 : Plan :=
  .rank

theorem pass8x7x7x7x7x2 : verify book 61 [8,7,7,7,7,2] 2 12 plan8x7x7x7x7x2 = true := by decide +kernel

def plan8x7x7x7x7x1 : Plan :=
  .rank

theorem pass8x7x7x7x7x1 : verify book 61 [8,7,7,7,7,1] 1 13 plan8x7x7x7x7x1 = true := by decide +kernel

def plan8x7x7x7x7 : Plan :=
  .fork [plan8x7x7x7x7x7,plan8x7x7x7x7x6,plan8x7x7x7x7x5,plan8x7x7x7x7x4,plan8x7x7x7x7x3,plan8x7x7x7x7x2,plan8x7x7x7x7x1]

theorem pass8x7x7x7x7 : verify book 62 [8,7,7,7,7] 7 14 plan8x7x7x7x7 = true := by
  refine verify_fork (by decide) ?_
  refine branches_step ?_ ?_
  · exact pass8x7x7x7x7x7
  refine branches_step ?_ ?_
  · exact pass8x7x7x7x7x6
  refine branches_step ?_ ?_
  · exact pass8x7x7x7x7x5
  refine branches_step ?_ ?_
  · exact pass8x7x7x7x7x4
  refine branches_step ?_ ?_
  · exact pass8x7x7x7x7x3
  refine branches_step ?_ ?_
  · exact pass8x7x7x7x7x2
  refine branches_step ?_ ?_
  · exact pass8x7x7x7x7x1
  exact branches_done

def plan8x7x7x7x6 : Plan :=
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 0 (.link 5 (.leaf 382) (.leaf 444)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 4)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 5 (.link 0 (.leaf 382) (.leaf 47)) (.leaf 32)) (.leaf 184)) (.leaf 4)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 296) (.link 0 (.leaf 393) (.leaf 185))) (.leaf 92)) (.leaf 0))]]],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 449) (.link 4 (.leaf 27) (.leaf 32))) (.link 4 (.leaf 9) (.leaf 16))) (.leaf 4)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 400) (.leaf 27)) (.leaf 184)) (.leaf 32)) (.leaf 4)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 398) (.link 5 (.leaf 447) (.leaf 178))) (.leaf 4)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 5 (.link 0 (.leaf 367) (.leaf 92)) (.leaf 27)) (.leaf 184)) (.leaf 4)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 382) (.leaf 276)) (.leaf 184)) (.leaf 9)) (.leaf 4)) (.leaf 0))]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 145) (.link 6 (.leaf 446) (.link 3 (.leaf 27) (.leaf 47)))) (.leaf 4)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 447) (.leaf 47)) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 32)) (.leaf 4)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 4 (.leaf 358) (.leaf 32)) (.link 4 (.leaf 27) (.leaf 92))) (.leaf 9)) (.leaf 4)) (.leaf 0))]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 400) (.leaf 9)) (.leaf 178)) (.leaf 92)) (.leaf 4)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 438) (.leaf 276)) (.leaf 184)) (.leaf 9)) (.leaf 4)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 385) (.link 4 (.leaf 16) (.leaf 147))) (.leaf 322)) (.leaf 4)) (.leaf 0))]]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 398) (.link 5 (.leaf 415) (.leaf 147))) (.leaf 4)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 398) (.link 5 (.leaf 416) (.leaf 147))) (.leaf 4)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 182) (.link 6 (.leaf 276) (.link 4 (.leaf 27) (.leaf 147)))) (.leaf 4)) (.leaf 0))]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 367) (.link 4 (.leaf 92) (.leaf 147))) (.leaf 92)) (.leaf 4)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 4 (.leaf 447) (.leaf 9)) (.leaf 276)) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 4)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 367) (.link 4 (.leaf 32) (.leaf 147))) (.leaf 322)) (.leaf 4)) (.leaf 0))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 333) (.leaf 361)) (.leaf 184)) (.leaf 9)) (.leaf 4)) (.leaf 0))]]]]]],
  reserve20,reserve20],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 449) (.link 4 (.leaf 27) (.leaf 32))) (.link 4 (.leaf 6) (.leaf 32))) (.leaf 4)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 4 (.link 0 (.leaf 359) (.leaf 32)) (.leaf 27)) (.link 4 (.leaf 16) (.leaf 47))) (.leaf 4)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 5 (.leaf 447) (.leaf 448)) (.leaf 372)) (.leaf 4)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 338) (.leaf 32)) (.leaf 402)) (.leaf 92)) (.leaf 4)) (.leaf 0))]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 6 (.leaf 401) (.leaf 16)) (.link 5 (.leaf 382) (.leaf 47))) (.leaf 4)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 4 (.leaf 319) (.leaf 32)) (.leaf 276)) (.leaf 184)) (.leaf 4)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 338) (.leaf 16)) (.leaf 178)) (.leaf 322)) (.leaf 4)) (.leaf 0))]]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 400) (.leaf 27)) (.link 3 (.leaf 6) (.leaf 47))) (.leaf 32)) (.leaf 4)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 4 (.leaf 359) (.leaf 32)) (.link 4 (.leaf 27) (.leaf 92))) (.leaf 9)) (.leaf 4)) (.leaf 0))]],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 5 (.leaf 367) (.leaf 6)) (.link 6 (.leaf 198) (.leaf 47))) (.leaf 4)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 3 (.leaf 303) (.leaf 47)) (.link 4 (.leaf 9) (.leaf 32))) (.leaf 92)) (.leaf 4)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 4 (.leaf 358) (.leaf 32)) (.leaf 276)) (.leaf 372)) (.leaf 4)) (.leaf 0))]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 297) (.leaf 92)) (.leaf 178)) (.leaf 92)) (.leaf 4)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 358) (.leaf 47)) (.link 4 (.leaf 16) (.leaf 276))) (.leaf 6)) (.leaf 4)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 297) (.leaf 322)) (.leaf 185)) (.leaf 32)) (.leaf 4)) (.leaf 0))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 5 (.leaf 385) (.leaf 361)) (.link 6 (.leaf 16) (.leaf 301))) (.leaf 4)) (.leaf 0))]]]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 400) (.leaf 6)) (.link 3 (.leaf 9) (.leaf 47))) (.leaf 92)) (.leaf 4)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 318) (.leaf 27)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 6)) (.leaf 4)) (.leaf 0)),
  .rank],.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 6 (.leaf 441) (.link 3 (.leaf 27) (.leaf 47))) (.link 5 (.leaf 6) (.leaf 59))) (.leaf 4)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 5 (.link 0 (.leaf 368) (.leaf 92)) (.leaf 27)) (.link 3 (.leaf 6) (.leaf 47))) (.leaf 4)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 4 (.leaf 359) (.leaf 32)) (.leaf 276)) (.leaf 372)) (.leaf 4)) (.leaf 0))]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 441) (.link 4 (.leaf 47) (.leaf 92))) (.link 4 (.leaf 6) (.leaf 16))) (.leaf 4)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 319) (.leaf 27)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 6)) (.leaf 4)) (.leaf 0)),
  .rank],.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 88) (.link 7 (.leaf 423) (.link 3 (.leaf 9) (.leaf 47)))) (.leaf 4)) (.leaf 0)),
  .rank],.rank,.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.leaf 425) (.link 5 (.leaf 383) (.leaf 101))) (.leaf 6)) (.leaf 0)),
  .rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank],.rank,
  .rank]

theorem pass8x7x7x7x6 : verify book 62 [8,7,7,7,6] 6 15 plan8x7x7x7x6 = true := by decide +kernel

def plan8x7x7x7x5 : Plan :=
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 5 (.leaf 409) (.leaf 4)) (.link 6 (.leaf 449) (.leaf 32))) (.leaf 4)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 4 (.leaf 447) (.leaf 4)) (.link 4 (.leaf 32) (.leaf 47))) (.leaf 32)) (.leaf 4)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 154) (.leaf 32)) (.leaf 402)) (.leaf 92)) (.leaf 4)) (.leaf 0))]],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 6 (.leaf 198) (.leaf 47)) (.link 5 (.leaf 16) (.leaf 294))) (.leaf 4)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 9 (.link 4 (.leaf 447) (.leaf 92)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 4)) (.leaf 4)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 6 (.leaf 449) (.leaf 276)) (.link 5 (.leaf 16) (.leaf 294))) (.leaf 4)) (.leaf 0))]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 298) (.leaf 92)) (.leaf 178)) (.leaf 92)) (.leaf 4)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 382) (.leaf 276)) (.link 4 (.leaf 16) (.leaf 47))) (.leaf 4)) (.leaf 4)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 298) (.leaf 322)) (.leaf 185)) (.leaf 32)) (.leaf 4)) (.leaf 0))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 5 (.leaf 290) (.leaf 16)) (.link 6 (.leaf 361) (.leaf 185))) (.leaf 4)) (.leaf 0))]]]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 199) (.link 5 (.leaf 409) (.leaf 123))) (.leaf 4)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 154) (.leaf 32)) (.link 3 (.leaf 9) (.leaf 47))) (.leaf 92)) (.leaf 4)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 4 (.leaf 326) (.leaf 27)) (.leaf 276)) (.link 4 (.leaf 9) (.leaf 32))) (.leaf 4)) (.leaf 0))]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 4 (.leaf 172) (.leaf 47)) (.link 4 (.leaf 16) (.leaf 47))) (.leaf 9)) (.leaf 4)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 269) (.leaf 92)) (.link 4 (.leaf 27) (.leaf 92))) (.leaf 9)) (.leaf 4)) (.leaf 0)),
  .rank],.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 89) (.link 7 (.leaf 423) (.link 3 (.leaf 9) (.leaf 47)))) (.leaf 4)) (.leaf 0)),
  .rank],.rank,.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 199) (.link 5 (.leaf 55) (.leaf 415))) (.leaf 4)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 3 (.leaf 44) (.leaf 27)) (.leaf 415)) (.leaf 92)) (.leaf 4)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 3 (.leaf 44) (.leaf 27)) (.leaf 423)) (.leaf 32)) (.leaf 4)) (.leaf 0)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 9 (.link 4 (.leaf 447) (.leaf 92)) (.link 4 (.leaf 6) (.leaf 92))) (.leaf 4)) (.leaf 4)) (.leaf 0)),
  .rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.leaf 442) (.link 4 (.leaf 92) (.link 0 (.leaf 92) (.leaf 281)))) (.leaf 4)) (.leaf 0)),
  .rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank,
  .rank]

theorem pass8x7x7x7x5 : verify book 62 [8,7,7,7,5] 5 16 plan8x7x7x7x5 = true := by decide +kernel

def plan8x7x7x7x4 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 415) (.link 3 (.leaf 21) (.leaf 47))) (.leaf 92)) (.leaf 4)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 423) (.link 3 (.leaf 21) (.leaf 47))) (.leaf 32)) (.leaf 4)) (.leaf 0)),
  .rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.leaf 442) (.link 4 (.leaf 92) (.link 0 (.leaf 92) (.leaf 282)))) (.leaf 4)) (.leaf 0)),
  .rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank,.rank],.rank,.rank,
  .rank]

theorem pass8x7x7x7x4 : verify book 62 [8,7,7,7,4] 4 17 plan8x7x7x7x4 = true := by decide +kernel

def plan8x7x7x7x3 : Plan :=
  .route 1

theorem pass8x7x7x7x3 : verify book 62 [8,7,7,7,3] 3 18 plan8x7x7x7x3 = true := by decide +kernel

def plan8x7x7x7x2 : Plan :=
  .route 1

theorem pass8x7x7x7x2 : verify book 62 [8,7,7,7,2] 2 19 plan8x7x7x7x2 = true := by decide +kernel

def plan8x7x7x7x1 : Plan :=
  .route 1

theorem pass8x7x7x7x1 : verify book 62 [8,7,7,7,1] 1 20 plan8x7x7x7x1 = true := by decide +kernel

def plan8x7x7x7 : Plan :=
  .fork [plan8x7x7x7x7,plan8x7x7x7x6,plan8x7x7x7x5,plan8x7x7x7x4,plan8x7x7x7x3,plan8x7x7x7x2,plan8x7x7x7x1]

theorem pass8x7x7x7 : verify book 63 [8,7,7,7] 7 21 plan8x7x7x7 = true := by
  refine verify_fork (by decide) ?_
  refine branches_step ?_ ?_
  · exact pass8x7x7x7x7
  refine branches_step ?_ ?_
  · exact pass8x7x7x7x6
  refine branches_step ?_ ?_
  · exact pass8x7x7x7x5
  refine branches_step ?_ ?_
  · exact pass8x7x7x7x4
  refine branches_step ?_ ?_
  · exact pass8x7x7x7x3
  refine branches_step ?_ ?_
  · exact pass8x7x7x7x2
  refine branches_step ?_ ?_
  · exact pass8x7x7x7x1
  exact branches_done

def plan8x7x7x6x6 : Plan :=
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 382) (.link 4 (.leaf 27) (.leaf 32))) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 5 (.leaf 409) (.leaf 27)) (.link 6 (.leaf 16) (.leaf 185))) (.leaf 1)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 199) (.link 5 (.leaf 382) (.leaf 382))) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 5 (.link 0 (.leaf 385) (.leaf 92)) (.leaf 27)) (.leaf 184)) (.leaf 1)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 9 (.link 6 (.leaf 382) (.leaf 439)) (.link 4 (.leaf 16) (.leaf 276))) (.leaf 1)) (.leaf 0))]]]],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 438) (.link 4 (.leaf 27) (.leaf 32))) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 5 (.leaf 409) (.leaf 27)) (.link 6 (.leaf 16) (.link 3 (.leaf 9) (.leaf 27)))) (.leaf 1)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 409) (.leaf 47)) (.leaf 184)) (.leaf 9)) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 416) (.leaf 27)) (.leaf 184)) (.leaf 9)) (.leaf 1)) (.leaf 0))]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 4 (.leaf 447) (.leaf 92)) (.link 4 (.leaf 9) (.link 0 (.leaf 16) (.leaf 16)))) (.leaf 1)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 9 (.link 6 (.leaf 382) (.leaf 440)) (.link 4 (.leaf 16) (.leaf 276))) (.leaf 1)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 371) (.link 5 (.leaf 16) (.leaf 178))) (.leaf 322)) (.leaf 1)) (.leaf 0))]]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.leaf 449) (.leaf 419)) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 449) (.link 4 (.leaf 32) (.leaf 147))) (.leaf 92)) (.leaf 1)) (.leaf 0))]],
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 5 (.leaf 415) (.leaf 448)) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 371) (.leaf 32)) (.link 3 (.leaf 9) (.leaf 47))) (.leaf 92)) (.leaf 1)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 5 (.leaf 333) (.leaf 16)) (.link 6 (.leaf 449) (.leaf 276))) (.leaf 1)) (.leaf 0))]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 382) (.link 4 (.leaf 92) (.leaf 147))) (.leaf 92)) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 367) (.leaf 9)) (.leaf 47)) (.link 4 (.leaf 16) (.leaf 276))) (.leaf 1)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 382) (.link 4 (.leaf 32) (.leaf 147))) (.leaf 322)) (.leaf 1)) (.leaf 0))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 382) (.link 4 (.leaf 16) (.leaf 147))) (.leaf 361)) (.leaf 1)) (.leaf 0))]]]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 6 (.leaf 198) (.leaf 345)) (.link 5 (.leaf 9) (.leaf 109))) (.leaf 1)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 438) (.link 4 (.leaf 92) (.leaf 147))) (.leaf 92)) (.leaf 1)) (.leaf 0)),
  .rank],.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 0 (.link 5 (.leaf 380) (.leaf 27)) (.link 4 (.leaf 444) (.leaf 32))) (.leaf 1)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 6 (.leaf 303) (.link 3 (.leaf 27) (.leaf 27))) (.link 5 (.leaf 47) (.leaf 59))) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 359) (.link 4 (.leaf 27) (.leaf 32))) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 1)) (.leaf 0))]],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.leaf 441) (.leaf 419)) (.leaf 184)) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 3 (.leaf 303) (.leaf 47)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 32)) (.leaf 1)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 338) (.leaf 32)) (.leaf 27)) (.link 4 (.leaf 16) (.leaf 276))) (.leaf 1)) (.leaf 0))]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 338) (.link 5 (.leaf 92) (.leaf 178))) (.leaf 92)) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 382) (.leaf 6)) (.leaf 47)) (.link 4 (.leaf 16) (.leaf 276))) (.leaf 1)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 338) (.link 5 (.leaf 32) (.leaf 178))) (.leaf 322)) (.leaf 1)) (.leaf 0))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 338) (.link 5 (.leaf 16) (.leaf 178))) (.leaf 361)) (.leaf 1)) (.leaf 0))]]]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 409) (.leaf 47)) (.link 3 (.leaf 6) (.leaf 47))) (.leaf 9)) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 416) (.leaf 27)) (.link 3 (.leaf 6) (.leaf 47))) (.leaf 9)) (.leaf 1)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 9 (.link 4 (.leaf 264) (.leaf 276)) (.link 6 (.leaf 449) (.leaf 32))) (.leaf 1)) (.leaf 0))]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 5 (.leaf 331) (.leaf 92)) (.link 6 (.leaf 198) (.leaf 9))) (.leaf 1)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 4 (.leaf 358) (.leaf 32)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 6)) (.leaf 1)) (.leaf 0)),
  .rank],.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 264) (.leaf 47)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 9)) (.leaf 1)) (.leaf 0)),
  .rank],.rank,.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.leaf 441) (.leaf 419)) (.link 3 (.leaf 6) (.leaf 47))) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 6 (.leaf 183) (.leaf 27)) (.link 5 (.leaf 177) (.leaf 92))) (.leaf 1)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 4 (.leaf 359) (.leaf 32)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 6)) (.leaf 1)) (.leaf 0)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 424) (.link 5 (.leaf 319) (.leaf 177))) (.leaf 1)) (.leaf 0)),
  .rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 268) (.leaf 92)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 6)) (.leaf 1)) (.leaf 0)),
  .rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank,
  .rank]

theorem pass8x7x7x6x6 : verify book 62 [8,7,7,6,6] 6 16 plan8x7x7x6x6 = true := by decide +kernel

def plan8x7x7x6x5 : Plan :=
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 9 (.link 6 (.leaf 159) (.leaf 415)) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 9 (.link 6 (.leaf 159) (.leaf 416)) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 1)) (.leaf 0))]],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 447) (.leaf 27)) (.link 5 (.leaf 47) (.leaf 59))) (.leaf 4)) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 416) (.leaf 4)) (.leaf 27)) (.link 4 (.leaf 16) (.leaf 47))) (.leaf 1)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 154) (.leaf 32)) (.leaf 27)) (.link 4 (.leaf 16) (.leaf 276))) (.leaf 1)) (.leaf 0))]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 415) (.leaf 4)) (.leaf 178)) (.leaf 92)) (.leaf 1)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 154) (.link 5 (.leaf 92) (.leaf 178))) (.leaf 92)) (.leaf 1)) (.leaf 0)),
  .rank],.rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 6 (.leaf 198) (.leaf 47)) (.link 5 (.leaf 59) (.leaf 95))) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 9 (.link 7 (.link 5 (.leaf 415) (.leaf 4)) (.link 4 (.leaf 27) (.leaf 92))) (.leaf 9)) (.leaf 1)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 6 (.leaf 442) (.leaf 449)) (.link 5 (.leaf 9) (.leaf 109))) (.leaf 1)) (.leaf 0)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 4 (.leaf 447) (.leaf 4)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 9)) (.leaf 1)) (.leaf 0)),
  .rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 425) (.link 6 (.leaf 318) (.link 4 (.leaf 4) (.leaf 92)))) (.leaf 1)) (.leaf 0)),
  .rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 6 (.leaf 441) (.leaf 442)) (.link 5 (.leaf 47) (.leaf 59))) (.leaf 1)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 6 (.leaf 159) (.leaf 92)) (.link 5 (.leaf 177) (.leaf 92))) (.leaf 1)) (.leaf 0)),
  .rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 269) (.leaf 92)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 6)) (.leaf 1)) (.leaf 0)),
  .rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank,.rank],.rank,.rank,
  .rank]

theorem pass8x7x7x6x5 : verify book 62 [8,7,7,6,5] 5 17 plan8x7x7x6x5 = true := by decide +kernel

def plan8x7x7x6x4 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 425) (.link 6 (.leaf 198) (.leaf 33))) (.leaf 1)) (.leaf 0)),
  .rank],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 154) (.leaf 397)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 1)) (.leaf 0)),
  .rank,.rank],.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,
  .rank]

theorem pass8x7x7x6x4 : verify book 62 [8,7,7,6,4] 4 18 plan8x7x7x6x4 = true := by decide +kernel

def plan8x7x7x6x3 : Plan :=
  .route 6

theorem pass8x7x7x6x3 : verify book 62 [8,7,7,6,3] 3 19 plan8x7x7x6x3 = true := by decide +kernel

def plan8x7x7x6x2 : Plan :=
  .route 1

theorem pass8x7x7x6x2 : verify book 62 [8,7,7,6,2] 2 20 plan8x7x7x6x2 = true := by decide +kernel

def plan8x7x7x6x1 : Plan :=
  .route 1

theorem pass8x7x7x6x1 : verify book 62 [8,7,7,6,1] 1 21 plan8x7x7x6x1 = true := by decide +kernel

def plan8x7x7x6 : Plan :=
  .fork [plan8x7x7x6x6,plan8x7x7x6x5,plan8x7x7x6x4,plan8x7x7x6x3,plan8x7x7x6x2,plan8x7x7x6x1]

theorem pass8x7x7x6 : verify book 63 [8,7,7,6] 6 22 plan8x7x7x6 = true := by
  refine verify_fork (by decide) ?_
  refine branches_step ?_ ?_
  · exact pass8x7x7x6x6
  refine branches_step ?_ ?_
  · exact pass8x7x7x6x5
  refine branches_step ?_ ?_
  · exact pass8x7x7x6x4
  refine branches_step ?_ ?_
  · exact pass8x7x7x6x3
  refine branches_step ?_ ?_
  · exact pass8x7x7x6x2
  refine branches_step ?_ ?_
  · exact pass8x7x7x6x1
  exact branches_done

def plan8x7x7x5 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 199) (.link 5 (.leaf 409) (.link 3 (.leaf 1) (.leaf 27)))) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 364) (.link 4 (.leaf 32) (.leaf 47))) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 1)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 0 (.link 5 (.leaf 285) (.leaf 276)) (.link 4 (.leaf 444) (.leaf 32))) (.leaf 1)) (.leaf 0))]]],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 5 (.leaf 334) (.leaf 16)) (.link 6 (.leaf 198) (.leaf 47))) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 415) (.leaf 1)) (.leaf 402)) (.leaf 92)) (.leaf 1)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 416) (.leaf 1)) (.leaf 402)) (.leaf 92)) (.leaf 1)) (.leaf 0)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 9 (.link 4 (.leaf 447) (.leaf 92)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 1)) (.leaf 1)) (.leaf 0)),
  .rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 415) (.leaf 1)) (.link 3 (.leaf 9) (.leaf 47))) (.leaf 92)) (.leaf 1)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 307) (.leaf 27)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 9)) (.leaf 1)) (.leaf 0)),
  .rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 71) (.leaf 92)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 9)) (.leaf 1)) (.leaf 0)),
  .rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 425) (.link 6 (.leaf 198) (.leaf 226))) (.leaf 1)) (.leaf 0)),
  .rank],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 270) (.leaf 92)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 6)) (.leaf 1)) (.leaf 0)),
  .rank,.rank],.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 425) (.link 6 (.leaf 152) (.leaf 396))) (.leaf 1)) (.leaf 0)),
  .rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.route 6,
  .route 1]

theorem pass8x7x7x5 : verify book 63 [8,7,7,5] 5 23 plan8x7x7x5 = true := by decide +kernel

def plan8x7x7x4 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 423) (.leaf 207)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 1)) (.leaf 0)),
  .rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,
  .route 6]

theorem pass8x7x7x4 : verify book 63 [8,7,7,4] 4 24 plan8x7x7x4 = true := by decide +kernel

def plan8x7x7x3 : Plan :=
  .route 0

theorem pass8x7x7x3 : verify book 63 [8,7,7,3] 3 25 plan8x7x7x3 = true := by decide +kernel

def plan8x7x7x2 : Plan :=
  .route 0

theorem pass8x7x7x2 : verify book 63 [8,7,7,2] 2 26 plan8x7x7x2 = true := by decide +kernel

def plan8x7x7x1 : Plan :=
  .route 0

theorem pass8x7x7x1 : verify book 63 [8,7,7,1] 1 27 plan8x7x7x1 = true := by decide +kernel

def plan8x7x7 : Plan :=
  .fork [plan8x7x7x7,plan8x7x7x6,plan8x7x7x5,plan8x7x7x4,plan8x7x7x3,plan8x7x7x2,plan8x7x7x1]

theorem pass8x7x7 : verify book 64 [8,7,7] 7 28 plan8x7x7 = true := by
  refine verify_fork (by decide) ?_
  refine branches_step ?_ ?_
  · exact pass8x7x7x7
  refine branches_step ?_ ?_
  · exact pass8x7x7x6
  refine branches_step ?_ ?_
  · exact pass8x7x7x5
  refine branches_step ?_ ?_
  · exact pass8x7x7x4
  refine branches_step ?_ ?_
  · exact pass8x7x7x3
  refine branches_step ?_ ?_
  · exact pass8x7x7x2
  refine branches_step ?_ ?_
  · exact pass8x7x7x1
  exact branches_done

def plan8x7x6x6 : Plan :=
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 7 (.leaf 51) (.link 6 (.leaf 449) (.link 3 (.leaf 27) (.leaf 27)))) (.leaf 32)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 7 (.leaf 91) (.link 6 (.leaf 382) (.link 3 (.leaf 27) (.leaf 47)))) (.leaf 32)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 10 (.link 7 (.leaf 51) (.link 6 (.leaf 382) (.link 3 (.leaf 47) (.leaf 47)))) (.leaf 32)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 7 (.link 6 (.leaf 382) (.link 3 (.leaf 27) (.leaf 46))) (.leaf 92)) (.leaf 32)) (.leaf 0))]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 137) (.link 0 (.leaf 184) (.leaf 185))) (.leaf 92)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 7 (.link 4 (.leaf 56) (.leaf 276)) (.link 6 (.leaf 16) (.leaf 185))) (.leaf 32)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.leaf 51) (.link 6 (.leaf 330) (.link 6 (.leaf 185) (.leaf 185)))) (.leaf 0))]]]]],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 4 (.leaf 135) (.leaf 27)) (.link 6 (.leaf 449) (.leaf 32))) (.leaf 9)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 7 (.link 4 (.leaf 91) (.leaf 27)) (.leaf 47)) (.link 4 (.leaf 16) (.leaf 47))) (.leaf 9)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 7 (.link 4 (.leaf 321) (.leaf 27)) (.leaf 402)) (.leaf 32)) (.leaf 9)) (.leaf 0))]],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 7 (.link 4 (.leaf 51) (.leaf 47)) (.leaf 47)) (.link 4 (.leaf 16) (.leaf 47))) (.leaf 9)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 7 (.link 4 (.leaf 321) (.leaf 47)) (.leaf 184)) (.leaf 32)) (.leaf 9)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 56) (.link 8 (.leaf 402) (.link 4 (.leaf 32) (.leaf 276)))) (.leaf 9)) (.leaf 0))]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 56) (.link 8 (.leaf 178) (.link 4 (.leaf 92) (.leaf 92)))) (.leaf 9)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 4 (.link 0 (.leaf 51) (.leaf 276)) (.leaf 47)) (.leaf 184)) (.leaf 9)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 53) (.link 7 (.leaf 178) (.link 4 (.leaf 27) (.leaf 322)))) (.leaf 9)) (.leaf 0))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 4 (.leaf 56) (.leaf 16)) (.link 6 (.leaf 363) (.leaf 184))) (.leaf 9)) (.leaf 0))]]]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 79) (.link 6 (.leaf 400) (.link 3 (.leaf 47) (.leaf 47)))) (.leaf 9)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 134) (.leaf 92)) (.link 3 (.leaf 27) (.leaf 27))) (.leaf 9)) (.leaf 9)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 34) (.link 8 (.link 3 (.leaf 27) (.leaf 27)) (.link 4 (.leaf 32) (.leaf 276)))) (.leaf 9)) (.leaf 0))]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 328) (.leaf 47)) (.link 4 (.leaf 16) (.leaf 47))) (.leaf 9)) (.leaf 9)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 3 (.leaf 45) (.leaf 27)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 9)) (.leaf 9)) (.leaf 0)),
  .rank],.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 3 (.leaf 22) (.leaf 47)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 9)) (.leaf 9)) (.leaf 0)),
  .rank],.rank,.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 7 (.leaf 112) (.link 6 (.leaf 441) (.link 3 (.leaf 27) (.leaf 47)))) (.leaf 32)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 4 (.leaf 146) (.leaf 27)) (.link 6 (.leaf 449) (.leaf 32))) (.leaf 6)) (.leaf 0))]],
  .fork [.unit (.link 0 (.link 10 (.link 7 (.link 6 (.leaf 138) (.link 3 (.leaf 47) (.leaf 47))) (.link 4 (.leaf 6) (.leaf 16))) (.leaf 32)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.leaf 18) (.link 7 (.link 4 (.leaf 16) (.leaf 47)) (.link 7 (.leaf 27) (.link 4 (.leaf 27) (.leaf 92))))) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 4 (.leaf 51) (.leaf 276)) (.link 6 (.leaf 449) (.leaf 32))) (.leaf 6)) (.leaf 0))]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.leaf 18) (.link 7 (.leaf 199) (.link 5 (.leaf 92) (.leaf 178)))) (.leaf 0))],
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 144) (.leaf 402)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 6)) (.leaf 0)),
  .rank],.rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.leaf 135) (.link 6 (.leaf 198) (.link 3 (.leaf 6) (.leaf 47)))) (.leaf 9)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 4 (.leaf 146) (.leaf 27)) (.link 6 (.leaf 198) (.leaf 9))) (.leaf 6)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 30) (.leaf 449)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 6)) (.leaf 0)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 144) (.link 3 (.leaf 9) (.leaf 47))) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 6)) (.leaf 0)),
  .rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.leaf 425) (.link 5 (.leaf 151) (.leaf 153))) (.leaf 6)) (.leaf 0)),
  .rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.leaf 18) (.link 8 (.leaf 198) (.link 5 (.leaf 177) (.leaf 92)))) (.leaf 0))],
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 116) (.leaf 395)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 6)) (.leaf 0)),
  .rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 328) (.leaf 401)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 6)) (.leaf 0)),
  .rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 133) (.link 6 (.leaf 415) (.link 3 (.leaf 27) (.leaf 27)))) (.leaf 4)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 133) (.link 6 (.leaf 416) (.link 3 (.leaf 27) (.leaf 27)))) (.leaf 4)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 449) (.leaf 32)) (.link 4 (.leaf 32) (.leaf 276))) (.leaf 10)) (.leaf 0))]]],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 199) (.link 5 (.leaf 56) (.leaf 415))) (.leaf 4)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 3 (.leaf 45) (.leaf 27)) (.leaf 415)) (.leaf 92)) (.leaf 4)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 3 (.leaf 45) (.leaf 27)) (.leaf 423)) (.leaf 32)) (.leaf 4)) (.leaf 0)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 134) (.link 7 (.leaf 423) (.leaf 178))) (.leaf 4)) (.leaf 0)),
  .rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 3 (.leaf 22) (.leaf 47)) (.leaf 415)) (.leaf 92)) (.leaf 4)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 134) (.leaf 92)) (.link 4 (.leaf 27) (.leaf 92))) (.leaf 9)) (.leaf 4)) (.leaf 0)),
  .rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 423) (.link 3 (.leaf 9) (.leaf 46))) (.leaf 92)) (.leaf 4)) (.leaf 0)),
  .rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 135) (.link 7 (.leaf 423) (.link 3 (.leaf 6) (.leaf 47)))) (.leaf 4)) (.leaf 0)),
  .rank],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 321) (.leaf 27)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 6)) (.leaf 4)) (.leaf 0)),
  .rank,.rank],.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 3 (.leaf 8) (.leaf 47)) (.leaf 423)) (.leaf 92)) (.leaf 4)) (.leaf 0)),
  .rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.route 1,
  .route 1]

theorem pass8x7x6x6 : verify book 63 [8,7,6,6] 6 23 plan8x7x6x6 = true := by decide +kernel

def plan8x7x6x5 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 6 (.leaf 198) (.leaf 47)) (.link 5 (.leaf 59) (.leaf 96))) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 9 (.link 6 (.leaf 335) (.leaf 198)) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 1)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 4 (.leaf 146) (.leaf 92)) (.link 4 (.leaf 27) (.link 0 (.leaf 32) (.leaf 32)))) (.leaf 1)) (.leaf 0)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 5 (.leaf 335) (.leaf 16)) (.link 6 (.leaf 198) (.leaf 47))) (.leaf 1)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 4 (.leaf 274) (.leaf 16)) (.link 7 (.leaf 423) (.leaf 27))) (.leaf 1)) (.leaf 0)),
  .rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 56) (.leaf 423)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 1)) (.leaf 0)),
  .rank,.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 425) (.link 6 (.leaf 34) (.leaf 198))) (.leaf 1)) (.leaf 0)),
  .rank],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 143) (.leaf 27)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 9)) (.leaf 1)) (.leaf 0)),
  .rank,.rank],.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 134) (.leaf 92)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 6)) (.leaf 1)) (.leaf 0)),
  .rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 425) (.link 6 (.leaf 321) (.link 4 (.leaf 4) (.leaf 92)))) (.leaf 1)) (.leaf 0)),
  .rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.route 6,
  .route 1]

theorem pass8x7x6x5 : verify book 63 [8,7,6,5] 5 24 plan8x7x6x5 = true := by decide +kernel

def plan8x7x6x4 : Plan :=
  .fork [.rank,.rank,.route 4,
  .route 4]

theorem pass8x7x6x4 : verify book 63 [8,7,6,4] 4 25 plan8x7x6x4 = true := by decide +kernel

def plan8x7x6x3 : Plan :=
  .route 2

theorem pass8x7x6x3 : verify book 63 [8,7,6,3] 3 26 plan8x7x6x3 = true := by decide +kernel

def plan8x7x6x2 : Plan :=
  .route 0

theorem pass8x7x6x2 : verify book 63 [8,7,6,2] 2 27 plan8x7x6x2 = true := by decide +kernel

def plan8x7x6x1 : Plan :=
  .route 0

theorem pass8x7x6x1 : verify book 63 [8,7,6,1] 1 28 plan8x7x6x1 = true := by decide +kernel

def plan8x7x6 : Plan :=
  .fork [plan8x7x6x6,plan8x7x6x5,plan8x7x6x4,plan8x7x6x3,plan8x7x6x2,plan8x7x6x1]

theorem pass8x7x6 : verify book 64 [8,7,6] 6 29 plan8x7x6 = true := by
  refine verify_fork (by decide) ?_
  refine branches_step ?_ ?_
  · exact pass8x7x6x6
  refine branches_step ?_ ?_
  · exact pass8x7x6x5
  refine branches_step ?_ ?_
  · exact pass8x7x6x4
  refine branches_step ?_ ?_
  · exact pass8x7x6x3
  refine branches_step ?_ ?_
  · exact pass8x7x6x2
  refine branches_step ?_ ?_
  · exact pass8x7x6x1
  exact branches_done

def plan8x7x5 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 5 (.leaf 133) (.leaf 59)) (.link 6 (.leaf 274) (.leaf 198))) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 135) (.link 0 (.leaf 138) (.link 3 (.leaf 27) (.leaf 47)))) (.leaf 92)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.leaf 91) (.link 6 (.link 0 (.leaf 153) (.link 3 (.leaf 27) (.leaf 47))) (.leaf 92))) (.leaf 0)),
  .rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.leaf 51) (.link 6 (.link 0 (.leaf 153) (.link 3 (.leaf 47) (.leaf 47))) (.leaf 92))) (.leaf 0)),
  .rank],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 423) (.leaf 402)) (.leaf 92)) (.leaf 3)) (.leaf 0)),
  .rank,.rank],.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 423) (.link 3 (.leaf 9) (.leaf 47))) (.leaf 92)) (.leaf 3)) (.leaf 0)),
  .rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.leaf 425) (.link 5 (.leaf 153) (.leaf 153))) (.leaf 6)) (.leaf 0)),
  .rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,
  .route 5,.route 1],.fork [.rank,.rank,.route 13,.route 5],.fork [.rank,.rank,.route 4],.route 2,
  .route 0]

theorem pass8x7x5 : verify book 64 [8,7,5] 5 30 plan8x7x5 = true := by decide +kernel

def plan8x7x4 : Plan :=
  .fork [.fork [.rank,.rank,.rank,.route 5],.fork [.rank,.rank,.route 13],.fork [.rank,.route 11],
  .route 2]

theorem pass8x7x4 : verify book 64 [8,7,4] 4 31 plan8x7x4 = true := by decide +kernel

def plan8x7x3 : Plan :=
  .fork [.fork [.rank,.rank,.route 12],.fork [.rank,.rank],
  .fork [.rank]]

theorem pass8x7x3 : verify book 64 [8,7,3] 3 32 plan8x7x3 = true := by decide +kernel

def plan8x7x2 : Plan :=
  .fork [.fork [.rank,.rank],
  .fork [.rank]]

theorem pass8x7x2 : verify book 64 [8,7,2] 2 33 plan8x7x2 = true := by decide +kernel

def plan8x7x1 : Plan :=
  .fork [.fork [.rank]]

theorem pass8x7x1 : verify book 64 [8,7,1] 1 34 plan8x7x1 = true := by decide +kernel

def plan8x7 : Plan :=
  .fork [plan8x7x7,plan8x7x6,plan8x7x5,plan8x7x4,plan8x7x3,plan8x7x2,plan8x7x1]

theorem pass8x7 : start book 8 7 plan8x7 = true := by
  refine verify_fork (by decide) ?_
  refine branches_step ?_ ?_
  · exact pass8x7x7
  refine branches_step ?_ ?_
  · exact pass8x7x6
  refine branches_step ?_ ?_
  · exact pass8x7x5
  refine branches_step ?_ ?_
  · exact pass8x7x4
  refine branches_step ?_ ?_
  · exact pass8x7x3
  refine branches_step ?_ ?_
  · exact pass8x7x2
  refine branches_step ?_ ?_
  · exact pass8x7x1
  exact branches_done

#print axioms pass8x7
end
end KiwiLean.S0047.FiniteCore.Prefix.Fifty
