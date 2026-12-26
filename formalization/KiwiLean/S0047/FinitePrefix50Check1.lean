import KiwiLean.S0047.FinitePrefixBranches
import KiwiLean.S0047.FinitePrefix50Book

namespace KiwiLean.S0047.FiniteCore.Prefix.Fifty
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan7x7x7x7x7x7 : Plan :=
  .fork [.fork [.unit (.link 0 (.link 7 (.leaf 179) (.link 6 (.leaf 176) (.leaf 185))) (.leaf 32))],
  .fork [.unit (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 382) (.leaf 27)) (.leaf 184)) (.leaf 32)) (.leaf 9)),
  .fork [.unit (.link 0 (.link 5 (.leaf 176) (.leaf 9)) (.link 6 (.leaf 181) (.leaf 443)))]],
  .fork [.unit (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 438) (.leaf 27)) (.leaf 184)) (.leaf 32)) (.leaf 9)),
  .fork [.unit (.link 0 (.link 7 (.leaf 398) (.link 5 (.leaf 358) (.leaf 178))) (.leaf 32))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 382) (.leaf 9)) (.leaf 178)) (.leaf 92)) (.leaf 9))]]],
  .fork [.unit (.link 0 (.link 8 (.leaf 343) (.link 7 (.leaf 449) (.link 4 (.leaf 27) (.leaf 32)))) (.leaf 9)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 447) (.leaf 27)) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 32)) (.leaf 9))],
  .fork [.unit (.link 0 (.link 0 (.link 5 (.leaf 447) (.leaf 448)) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 9)),
  .fork [.unit (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 438) (.leaf 9)) (.leaf 178)) (.leaf 92)) (.leaf 9))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 5 (.leaf 385) (.leaf 276)) (.link 6 (.leaf 16) (.leaf 345))) (.leaf 9))]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 5 (.link 0 (.leaf 400) (.leaf 47)) (.leaf 32)) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 9)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 145) (.leaf 27)) (.link 4 (.leaf 27) (.leaf 92))) (.leaf 9)) (.leaf 9))]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 367) (.leaf 9)) (.link 3 (.leaf 9) (.leaf 47))) (.leaf 92)) (.leaf 9))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 358) (.leaf 276)) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 32)) (.leaf 9))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.leaf 343) (.link 7 (.leaf 385) (.link 4 (.leaf 9) (.leaf 322)))) (.leaf 9))]]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 151) (.link 4 (.leaf 92) (.leaf 147))) (.leaf 92)) (.leaf 9)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 400) (.leaf 276)) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 9)) (.leaf 9))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 151) (.link 4 (.leaf 32) (.leaf 147))) (.leaf 322)) (.leaf 9))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 367) (.leaf 361)) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 9)) (.leaf 9))]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 6 (.leaf 151) (.link 3 (.leaf 9) (.leaf 9))) (.link 5 (.leaf 9) (.leaf 381))) (.leaf 9))]]]]]]]]

theorem pass7x7x7x7x7x7 : verify book 61 [7,7,7,7,7,7] 7 8 plan7x7x7x7x7x7 = true := by decide +kernel

def plan7x7x7x7x7x6 : Plan :=
  .fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 176) (.leaf 27)) (.leaf 402)) (.leaf 32)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 176) (.leaf 47)) (.leaf 184)) (.leaf 32)) (.leaf 6))],
  .fork [.fork [.unit (.link 0 (.link 7 (.link 0 (.leaf 385) (.leaf 184)) (.link 4 (.leaf 6) (.leaf 16))) (.leaf 92))]]],
  .fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 387) (.link 4 (.leaf 27) (.leaf 32))) (.link 4 (.leaf 16) (.leaf 32))) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 409) (.leaf 27)) (.leaf 184)) (.leaf 9)) (.leaf 6))],
  .fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 158) (.leaf 419)) (.leaf 184)) (.leaf 9)),
  .fork [.unit (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 385) (.leaf 9)) (.leaf 402)) (.leaf 92)) (.leaf 6))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 5 (.leaf 382) (.leaf 276)) (.link 6 (.leaf 6) (.leaf 185))) (.leaf 9))]]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 333) (.link 4 (.leaf 32) (.leaf 47))) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 6))],
  .fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 400) (.link 4 (.leaf 358) (.leaf 47))) (.leaf 32)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 387) (.leaf 9)) (.leaf 402)) (.leaf 92)) (.leaf 6))]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 385) (.leaf 9)) (.link 3 (.leaf 9) (.leaf 47))) (.leaf 92)) (.leaf 6))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 333) (.link 4 (.leaf 16) (.leaf 27))) (.link 4 (.leaf 16) (.leaf 276))) (.leaf 6))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 176) (.link 4 (.leaf 16) (.leaf 147))) (.leaf 322)) (.leaf 6))]]]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.leaf 398) (.link 5 (.leaf 400) (.leaf 400))) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 400) (.link 4 (.leaf 27) (.leaf 324))) (.leaf 92)) (.leaf 6))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 333) (.link 4 (.leaf 9) (.leaf 276))) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 6))]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 8 (.link 4 (.leaf 358) (.leaf 9)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 9)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 310) (.leaf 47)) (.link 4 (.leaf 16) (.leaf 276))) (.leaf 9)) (.leaf 6))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.link 4 (.leaf 358) (.leaf 147)) (.leaf 322)) (.leaf 32)) (.leaf 6))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 382) (.leaf 361)) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 9)) (.leaf 6))]]]]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 333) (.link 4 (.leaf 92) (.leaf 276))) (.leaf 301)) (.leaf 9))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 400) (.link 4 (.leaf 9) (.leaf 324))) (.leaf 322)) (.leaf 6))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 438) (.leaf 361)) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 9)) (.leaf 6))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 371) (.link 5 (.leaf 9) (.leaf 381))) (.leaf 301)) (.leaf 9))]]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 6 (.leaf 151) (.leaf 343)) (.link 5 (.leaf 9) (.leaf 526))) (.leaf 6))]]]]]]]]]

theorem pass7x7x7x7x7x6 : verify book 61 [7,7,7,7,7,6] 6 9 plan7x7x7x7x7x6 = true := by decide +kernel

def plan7x7x7x7x7x5 : Plan :=
  .fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 368) (.link 4 (.leaf 27) (.leaf 32))) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 177) (.leaf 27)) (.leaf 402)) (.leaf 32)) (.leaf 6))],
  .fork [.unit (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 177) (.leaf 47)) (.leaf 184)) (.leaf 32)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.leaf 170) (.link 7 (.leaf 27) (.link 5 (.leaf 92) (.leaf 178)))) (.leaf 6))]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 441) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 184)) (.leaf 6))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 4 (.leaf 171) (.leaf 6)) (.link 4 (.leaf 16) (.link 0 (.leaf 27) (.leaf 276)))) (.leaf 6))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 385) (.leaf 6)) (.leaf 178)) (.leaf 322)) (.leaf 6))]]]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 409) (.leaf 27)) (.link 3 (.leaf 6) (.leaf 47))) (.leaf 9)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 449) (.link 4 (.leaf 32) (.leaf 92))) (.leaf 301)) (.leaf 6))]],
  .fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 158) (.leaf 419)) (.link 3 (.leaf 6) (.leaf 47))) (.leaf 9)),
  .fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 400) (.link 4 (.leaf 325) (.leaf 27))) (.leaf 92)) (.leaf 6))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 4 (.leaf 271) (.leaf 16)) (.link 7 (.leaf 276) (.link 4 (.leaf 27) (.leaf 32)))) (.leaf 6))]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 297) (.link 5 (.leaf 92) (.leaf 178))) (.leaf 92)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 311) (.leaf 47)) (.link 4 (.leaf 16) (.leaf 276))) (.leaf 9)) (.leaf 6))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 393) (.link 4 (.leaf 281) (.leaf 322))) (.leaf 32)) (.leaf 6))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 393) (.link 4 (.leaf 358) (.leaf 361))) (.leaf 6)) (.leaf 6))]]]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 400) (.link 4 (.leaf 279) (.leaf 47))) (.leaf 92)) (.leaf 6))],
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 145) (.leaf 27)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 6)) (.leaf 6)),
  .rank],.rank],.rank,.rank],.rank,
  .rank]

theorem pass7x7x7x7x7x5 : verify book 61 [7,7,7,7,7,5] 5 10 plan7x7x7x7x7x5 = true := by decide +kernel

def plan7x7x7x7x7x4 : Plan :=
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 177) (.leaf 47)) (.link 3 (.leaf 6) (.leaf 47))) (.leaf 32)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 359) (.leaf 47)) (.leaf 122)) (.leaf 92)) (.leaf 32))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 4 (.leaf 76) (.leaf 276)) (.link 4 (.leaf 27) (.link 0 (.leaf 32) (.leaf 32)))) (.leaf 6))]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 441) (.link 4 (.leaf 16) (.leaf 92))) (.link 3 (.leaf 6) (.leaf 47))) (.leaf 6))],
  .fork [.unit (.link 0 (.link 0 (.link 4 (.leaf 325) (.leaf 6)) (.link 4 (.leaf 27) (.link 0 (.leaf 92) (.leaf 92)))) (.leaf 6)),
  .rank],.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 76) (.leaf 47)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 9)) (.leaf 6)),
  .rank],.rank,.rank],.rank,.rank],.rank,
  .rank]

theorem pass7x7x7x7x7x4 : verify book 61 [7,7,7,7,7,4] 4 11 plan7x7x7x7x7x4 = true := by decide +kernel

def plan7x7x7x7x7x3 : Plan :=
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 88) (.leaf 92)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 6)) (.leaf 6)),
  .rank,.rank],.rank,.rank],.rank,.rank],.rank,
  .rank]

theorem pass7x7x7x7x7x3 : verify book 61 [7,7,7,7,7,3] 3 12 plan7x7x7x7x7x3 = true := by decide +kernel

def plan7x7x7x7x7x2 : Plan :=
  .rank

theorem pass7x7x7x7x7x2 : verify book 61 [7,7,7,7,7,2] 2 13 plan7x7x7x7x7x2 = true := by decide +kernel

def plan7x7x7x7x7x1 : Plan :=
  .rank

theorem pass7x7x7x7x7x1 : verify book 61 [7,7,7,7,7,1] 1 14 plan7x7x7x7x7x1 = true := by decide +kernel

def plan7x7x7x7x7 : Plan :=
  .fork [plan7x7x7x7x7x7,plan7x7x7x7x7x6,plan7x7x7x7x7x5,plan7x7x7x7x7x4,plan7x7x7x7x7x3,plan7x7x7x7x7x2,plan7x7x7x7x7x1]

theorem pass7x7x7x7x7 : verify book 62 [7,7,7,7,7] 7 15 plan7x7x7x7x7 = true := by
  refine verify_fork (by decide) ?_
  refine branches_step ?_ ?_
  · exact pass7x7x7x7x7x7
  refine branches_step ?_ ?_
  · exact pass7x7x7x7x7x6
  refine branches_step ?_ ?_
  · exact pass7x7x7x7x7x5
  refine branches_step ?_ ?_
  · exact pass7x7x7x7x7x4
  refine branches_step ?_ ?_
  · exact pass7x7x7x7x7x3
  refine branches_step ?_ ?_
  · exact pass7x7x7x7x7x2
  refine branches_step ?_ ?_
  · exact pass7x7x7x7x7x1
  exact branches_done

def plan7x7x7x7x6 : Plan :=
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 5 (.leaf 190) (.leaf 446)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 4)),
  .fork [.unit (.link 0 (.link 0 (.link 5 (.leaf 190) (.leaf 447)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 4))],
  .fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 439) (.leaf 419)) (.leaf 184)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 6 (.leaf 382) (.leaf 185)) (.link 5 (.leaf 32) (.leaf 109))) (.leaf 4))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 5 (.leaf 378) (.leaf 276)) (.link 6 (.leaf 16) (.leaf 185))) (.leaf 4))]]]],
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 444) (.leaf 4)) (.link 3 (.leaf 27) (.leaf 27))) (.leaf 32)) (.leaf 9)),
  .fork [.unit (.link 0 (.link 9 (.leaf 358) (.link 7 (.leaf 446) (.link 4 (.leaf 32) (.leaf 47)))) (.leaf 4))],
  .fork [.unit (.link 0 (.link 9 (.leaf 358) (.link 7 (.leaf 447) (.link 4 (.leaf 32) (.leaf 47)))) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 393) (.leaf 92)) (.link 3 (.leaf 27) (.leaf 27))) (.leaf 9)) (.leaf 4))]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 378) (.link 4 (.leaf 47) (.leaf 92))) (.link 4 (.leaf 9) (.leaf 16))) (.leaf 4))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 378) (.link 4 (.leaf 27) (.leaf 276))) (.link 4 (.leaf 9) (.leaf 16))) (.leaf 4))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 371) (.link 6 (.leaf 16) (.leaf 184))) (.leaf 322)) (.leaf 4))]]]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.link 5 (.leaf 400) (.leaf 9)) (.link 4 (.leaf 32) (.leaf 47))) (.leaf 32)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 394) (.leaf 92)) (.link 3 (.leaf 27) (.leaf 27))) (.leaf 9)) (.leaf 4))]],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 398) (.leaf 47)) (.link 4 (.leaf 16) (.leaf 47))) (.leaf 9)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 447) (.leaf 92)) (.link 4 (.leaf 9) (.leaf 32))) (.leaf 9)) (.leaf 4))],
  .fork [.fork [.unit (.link 0 (.link 9 (.leaf 358) (.link 7 (.leaf 446) (.link 4 (.leaf 9) (.leaf 276)))) (.leaf 4))]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.leaf 145) (.link 6 (.leaf 422) (.leaf 184))) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 367) (.leaf 276)) (.link 4 (.leaf 16) (.leaf 47))) (.leaf 9)) (.leaf 4))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 310) (.link 4 (.leaf 32) (.leaf 322))) (.leaf 184)) (.leaf 4))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 439) (.link 4 (.leaf 16) (.leaf 361))) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 4))]]]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 5 (.leaf 415) (.leaf 92)) (.link 6 (.leaf 9) (.leaf 346))) (.leaf 4))],
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 151) (.leaf 92)) (.link 4 (.leaf 27) (.leaf 92))) (.leaf 9)) (.leaf 4)),
  .rank],.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.leaf 359) (.link 7 (.leaf 446) (.link 4 (.leaf 32) (.leaf 47)))) (.leaf 4))],
  .fork [.unit (.link 0 (.link 9 (.leaf 359) (.link 7 (.leaf 447) (.link 4 (.leaf 32) (.leaf 47)))) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 7 (.link 5 (.leaf 338) (.leaf 32)) (.link 4 (.leaf 27) (.leaf 92))) (.leaf 32)) (.leaf 4))]],
  .fork [.unit (.link 0 (.link 9 (.leaf 319) (.link 7 (.leaf 415) (.link 4 (.leaf 16) (.leaf 47)))) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 7 (.link 5 (.leaf 338) (.leaf 92)) (.link 4 (.leaf 16) (.leaf 47))) (.leaf 32)) (.leaf 4))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 393) (.link 4 (.leaf 276) (.leaf 446))) (.leaf 6)) (.leaf 4))]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 338) (.link 6 (.leaf 92) (.leaf 184))) (.leaf 92)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 393) (.link 4 (.leaf 447) (.leaf 276))) (.leaf 6)) (.leaf 4))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 338) (.link 6 (.leaf 32) (.leaf 184))) (.leaf 322)) (.leaf 4))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 338) (.link 6 (.leaf 16) (.leaf 184))) (.leaf 361)) (.leaf 4))]]]]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.leaf 268) (.link 7 (.leaf 415) (.link 4 (.leaf 32) (.leaf 47)))) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 395) (.leaf 92)) (.link 3 (.leaf 27) (.leaf 27))) (.leaf 9)) (.leaf 4))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 394) (.link 4 (.leaf 276) (.leaf 446))) (.leaf 6)) (.leaf 4))]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.leaf 279) (.link 7 (.leaf 447) (.link 4 (.leaf 47) (.leaf 92)))) (.leaf 4))],
  .fork [.unit (.link 0 (.link 9 (.leaf 265) (.link 6 (.leaf 422) (.leaf 402))) (.leaf 4)),.rank],.rank],.rank,
  .rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.leaf 265) (.link 6 (.leaf 422) (.link 3 (.leaf 9) (.leaf 47)))) (.leaf 4)),
  .rank],.rank,.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.leaf 199) (.link 5 (.leaf 88) (.leaf 415))) (.leaf 4)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 170) (.link 3 (.leaf 47) (.leaf 47))) (.leaf 92)) (.leaf 6)) (.leaf 4))],
  .fork [.unit (.link 0 (.link 9 (.link 7 (.link 4 (.leaf 88) (.leaf 27)) (.leaf 423)) (.leaf 32)) (.leaf 4)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 338) (.link 6 (.leaf 92) (.link 3 (.leaf 6) (.leaf 47)))) (.leaf 92)) (.leaf 4)),
  .rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 423) (.link 4 (.leaf 9) (.leaf 94))) (.leaf 92)) (.leaf 4)),
  .rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank,
  .rank]

theorem pass7x7x7x7x6 : verify book 62 [7,7,7,7,6] 6 16 plan7x7x7x7x6 = true := by decide +kernel

def plan7x7x7x7x5 : Plan :=
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 6 (.leaf 449) (.link 3 (.leaf 4) (.leaf 47))) (.link 5 (.leaf 32) (.leaf 59))) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 7 (.link 5 (.leaf 154) (.leaf 32)) (.link 4 (.leaf 27) (.leaf 92))) (.leaf 32)) (.leaf 4))]],
  .fork [.unit (.link 0 (.link 9 (.leaf 269) (.link 7 (.leaf 415) (.link 4 (.leaf 32) (.leaf 47)))) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 7 (.link 5 (.leaf 154) (.leaf 92)) (.link 4 (.leaf 16) (.leaf 47))) (.leaf 32)) (.leaf 4))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.link 5 (.leaf 154) (.leaf 16)) (.link 4 (.leaf 27) (.leaf 276))) (.leaf 32)) (.leaf 4))]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.leaf 442) (.link 5 (.leaf 447) (.leaf 448))) (.leaf 4))],
  .fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 154) (.link 6 (.leaf 92) (.leaf 184))) (.leaf 92)) (.leaf 4)),
  .rank],.rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 9 (.leaf 199) (.link 5 (.leaf 89) (.leaf 415))) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.leaf 89) (.link 7 (.leaf 415) (.link 4 (.leaf 27) (.leaf 92)))) (.leaf 4))],
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 396) (.leaf 92)) (.link 3 (.leaf 27) (.leaf 27))) (.leaf 9)) (.leaf 4)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 423) (.link 4 (.leaf 16) (.leaf 47))) (.leaf 99)) (.leaf 4)),
  .rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 423) (.link 4 (.leaf 9) (.leaf 95))) (.leaf 92)) (.leaf 4)),
  .rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 172) (.leaf 47)) (.link 5 (.leaf 47) (.leaf 59))) (.leaf 6)) (.leaf 4))],
  .fork [.unit (.link 0 (.link 9 (.link 7 (.link 4 (.leaf 50) (.leaf 47)) (.leaf 423)) (.leaf 32)) (.leaf 4)),
  .rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.leaf 442) (.link 5 (.link 0 (.leaf 338) (.leaf 92)) (.leaf 92))) (.leaf 4)),
  .rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank,.rank],.rank,.rank,
  .rank]

theorem pass7x7x7x7x5 : verify book 62 [7,7,7,7,5] 5 17 plan7x7x7x7x5 = true := by decide +kernel

def plan7x7x7x7x4 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 415) (.link 4 (.leaf 25) (.leaf 92))) (.leaf 92)) (.leaf 4)),
  .rank],
  .fork [.unit (.link 0 (.link 9 (.leaf 28) (.link 7 (.leaf 423) (.link 4 (.leaf 27) (.leaf 92)))) (.leaf 4)),
  .rank,.rank],.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,
  .rank]

theorem pass7x7x7x7x4 : verify book 62 [7,7,7,7,4] 4 18 plan7x7x7x7x4 = true := by decide +kernel

def plan7x7x7x7x3 : Plan :=
  .route 1

theorem pass7x7x7x7x3 : verify book 62 [7,7,7,7,3] 3 19 plan7x7x7x7x3 = true := by decide +kernel

def plan7x7x7x7x2 : Plan :=
  .route 1

theorem pass7x7x7x7x2 : verify book 62 [7,7,7,7,2] 2 20 plan7x7x7x7x2 = true := by decide +kernel

def plan7x7x7x7x1 : Plan :=
  .route 1

theorem pass7x7x7x7x1 : verify book 62 [7,7,7,7,1] 1 21 plan7x7x7x7x1 = true := by decide +kernel

def plan7x7x7x7 : Plan :=
  .fork [plan7x7x7x7x7,plan7x7x7x7x6,plan7x7x7x7x5,plan7x7x7x7x4,plan7x7x7x7x3,plan7x7x7x7x2,plan7x7x7x7x1]

theorem pass7x7x7x7 : verify book 63 [7,7,7,7] 7 22 plan7x7x7x7 = true := by
  refine verify_fork (by decide) ?_
  refine branches_step ?_ ?_
  · exact pass7x7x7x7x7
  refine branches_step ?_ ?_
  · exact pass7x7x7x7x6
  refine branches_step ?_ ?_
  · exact pass7x7x7x7x5
  refine branches_step ?_ ?_
  · exact pass7x7x7x7x4
  refine branches_step ?_ ?_
  · exact pass7x7x7x7x3
  refine branches_step ?_ ?_
  · exact pass7x7x7x7x2
  refine branches_step ?_ ?_
  · exact pass7x7x7x7x1
  exact branches_done

def plan7x7x7x6 : Plan :=
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 7 (.link 0 (.leaf 449) (.link 3 (.leaf 71) (.leaf 27))) (.leaf 32)) (.leaf 32)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 449) (.leaf 47)) (.leaf 32)) (.leaf 184)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 0 (.link 5 (.link 0 (.leaf 176) (.leaf 47)) (.leaf 32)) (.link 4 (.leaf 16) (.leaf 47))) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 6 (.leaf 385) (.leaf 449)) (.link 5 (.leaf 16) (.leaf 109))) (.leaf 1))]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 378) (.link 4 (.leaf 16) (.leaf 47))) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.leaf 181) (.link 6 (.leaf 276) (.link 5 (.leaf 27) (.leaf 178)))) (.leaf 1))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 385) (.link 5 (.leaf 16) (.leaf 178))) (.leaf 322)) (.leaf 1))]]]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.leaf 394) (.link 7 (.leaf 409) (.link 4 (.leaf 27) (.leaf 32)))) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 444) (.leaf 47)) (.link 4 (.leaf 16) (.leaf 47))) (.leaf 9)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 7 (.link 5 (.leaf 371) (.leaf 32)) (.link 4 (.leaf 27) (.leaf 92))) (.leaf 32)) (.leaf 1))]],
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 198) (.leaf 47)) (.leaf 184)) (.leaf 9)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 7 (.link 5 (.leaf 371) (.leaf 92)) (.link 4 (.leaf 16) (.leaf 47))) (.leaf 32)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 449) (.leaf 276)) (.leaf 184)) (.leaf 9)) (.leaf 1))]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 367) (.link 5 (.leaf 92) (.leaf 178))) (.leaf 92)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 385) (.leaf 276)) (.link 4 (.leaf 16) (.leaf 47))) (.leaf 9)) (.leaf 1))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 367) (.link 5 (.leaf 32) (.leaf 178))) (.leaf 322)) (.leaf 1))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 367) (.link 5 (.leaf 16) (.leaf 178))) (.leaf 361)) (.leaf 1))]]]]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 400) (.link 5 (.leaf 400) (.leaf 47))) (.leaf 32)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 5 (.leaf 191) (.leaf 416)) (.link 4 (.leaf 9) (.leaf 32))) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.link 5 (.leaf 387) (.leaf 27)) (.leaf 276)) (.link 4 (.leaf 9) (.leaf 32))) (.leaf 1))]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 415) (.link 4 (.leaf 358) (.leaf 9))) (.leaf 92)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 7 (.link 4 (.leaf 358) (.leaf 9)) (.leaf 423)) (.leaf 32)) (.leaf 1)),
  .rank],.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 400) (.leaf 9)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 9)) (.leaf 1)),
  .rank],.rank,.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 449) (.leaf 47)) (.leaf 32)) (.link 3 (.leaf 6) (.leaf 47))) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 416) (.link 4 (.leaf 6) (.leaf 32))) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 1))]],
  .fork [.unit (.link 0 (.link 0 (.leaf 170) (.link 5 (.leaf 415) (.leaf 448))) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 447) (.leaf 92)) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 6)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 4 (.leaf 273) (.leaf 16)) (.link 7 (.leaf 276) (.link 4 (.leaf 27) (.leaf 32)))) (.leaf 6))]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 338) (.leaf 199)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 382) (.leaf 32)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 6)) (.leaf 1)),
  .rank],.rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 198) (.leaf 47)) (.link 3 (.leaf 6) (.leaf 47))) (.leaf 9)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 170) (.link 3 (.leaf 47) (.leaf 47))) (.leaf 92)) (.leaf 9)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 444) (.leaf 9)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 6)) (.leaf 1)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 445) (.leaf 9)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 6)) (.leaf 1)),
  .rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 151) (.leaf 92)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 6)) (.leaf 1)),
  .rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 6 (.leaf 183) (.leaf 6)) (.link 5 (.leaf 415) (.leaf 92))) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.leaf 170) (.link 7 (.leaf 441) (.leaf 423))) (.leaf 1)),.rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 4 (.leaf 88) (.leaf 16)) (.link 7 (.leaf 423) (.leaf 92))) (.leaf 1)),
  .rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.link 5 (.leaf 415) (.leaf 4)) (.link 4 (.leaf 32) (.leaf 47))) (.leaf 32)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 7 (.link 5 (.leaf 416) (.leaf 4)) (.link 4 (.leaf 32) (.leaf 47))) (.leaf 32)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.leaf 159) (.link 7 (.link 0 (.leaf 291) (.link 4 (.leaf 27) (.leaf 276))) (.leaf 27)))]]],
  .fork [.unit (.link 0 (.link 9 (.leaf 199) (.link 5 (.leaf 269) (.leaf 415))) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 9 (.link 5 (.leaf 415) (.leaf 92)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 4)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 9 (.link 5 (.leaf 416) (.leaf 92)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 4)) (.leaf 1)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 9 (.link 6 (.leaf 422) (.leaf 47)) (.leaf 184)) (.leaf 4)) (.leaf 1)),
  .rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 6 (.link 5 (.leaf 400) (.leaf 4)) (.leaf 92)) (.link 5 (.leaf 47) (.leaf 59))) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 154) (.link 6 (.leaf 92) (.link 3 (.leaf 9) (.leaf 47)))) (.leaf 92)) (.leaf 1)),
  .rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 263) (.leaf 92)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 9)) (.leaf 1)),
  .rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 9 (.link 6 (.leaf 422) (.leaf 47)) (.link 3 (.leaf 6) (.leaf 47))) (.leaf 4)) (.leaf 1)),
  .rank],
  .fork [.unit (.link 0 (.link 9 (.link 9 (.link 5 (.leaf 416) (.leaf 92)) (.link 4 (.leaf 6) (.leaf 92))) (.leaf 4)) (.leaf 1)),
  .rank,.rank],.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.leaf 442) (.link 5 (.leaf 92) (.link 0 (.leaf 92) (.link 3 (.leaf 4) (.leaf 47))))) (.leaf 1)),
  .rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.route 1,
  .route 1]

theorem pass7x7x7x6 : verify book 63 [7,7,7,6] 6 23 plan7x7x7x6 = true := by decide +kernel

def plan7x7x7x5 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.leaf 199) (.link 5 (.leaf 270) (.leaf 415))) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 7 (.link 5 (.leaf 415) (.leaf 1)) (.link 4 (.leaf 27) (.leaf 92))) (.leaf 32)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 7 (.link 5 (.leaf 416) (.leaf 1)) (.link 4 (.leaf 27) (.leaf 92))) (.leaf 32)) (.leaf 1)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 198) (.link 4 (.leaf 447) (.leaf 1))) (.leaf 92)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 447) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 283)) (.leaf 1)),
  .rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 369) (.link 5 (.leaf 92) (.leaf 178))) (.leaf 92)) (.leaf 1)),
  .rank,.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 415) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 432)) (.leaf 1)),
  .rank],
  .fork [.unit (.link 0 (.link 9 (.link 7 (.link 4 (.leaf 360) (.leaf 9)) (.leaf 423)) (.leaf 32)) (.leaf 1)),
  .rank,.rank],.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 307) (.leaf 92)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 6)) (.leaf 1)),
  .rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.leaf 17) (.link 8 (.leaf 423) (.link 4 (.leaf 92) (.leaf 92)))) (.leaf 1)),
  .rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,
  .route 1]

theorem pass7x7x7x5 : verify book 63 [7,7,7,5] 5 24 plan7x7x7x5 = true := by decide +kernel

def plan7x7x7x4 : Plan :=
  .fork [.rank,.rank,.rank,
  .rank]

theorem pass7x7x7x4 : verify book 63 [7,7,7,4] 4 25 plan7x7x7x4 = true := by decide +kernel

def plan7x7x7x3 : Plan :=
  .route 0

theorem pass7x7x7x3 : verify book 63 [7,7,7,3] 3 26 plan7x7x7x3 = true := by decide +kernel

def plan7x7x7x2 : Plan :=
  .route 0

theorem pass7x7x7x2 : verify book 63 [7,7,7,2] 2 27 plan7x7x7x2 = true := by decide +kernel

def plan7x7x7x1 : Plan :=
  .route 0

theorem pass7x7x7x1 : verify book 63 [7,7,7,1] 1 28 plan7x7x7x1 = true := by decide +kernel

def plan7x7x7 : Plan :=
  .fork [plan7x7x7x7,plan7x7x7x6,plan7x7x7x5,plan7x7x7x4,plan7x7x7x3,plan7x7x7x2,plan7x7x7x1]

theorem pass7x7x7 : verify book 64 [7,7,7] 7 29 plan7x7x7 = true := by
  refine verify_fork (by decide) ?_
  refine branches_step ?_ ?_
  · exact pass7x7x7x7
  refine branches_step ?_ ?_
  · exact pass7x7x7x6
  refine branches_step ?_ ?_
  · exact pass7x7x7x5
  refine branches_step ?_ ?_
  · exact pass7x7x7x4
  refine branches_step ?_ ?_
  · exact pass7x7x7x3
  refine branches_step ?_ ?_
  · exact pass7x7x7x2
  refine branches_step ?_ ?_
  · exact pass7x7x7x1
  exact branches_done

def plan7x7x6 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 7 (.leaf 79) (.link 6 (.leaf 449) (.link 3 (.leaf 27) (.leaf 27)))) (.leaf 32)),
  .fork [.unit (.link 0 (.link 7 (.leaf 133) (.link 6 (.leaf 449) (.leaf 402))) (.leaf 32))],
  .fork [.unit (.link 0 (.link 7 (.leaf 79) (.link 6 (.leaf 382) (.link 3 (.leaf 47) (.leaf 47)))) (.leaf 32)),
  .fork [.unit (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 321) (.leaf 27)) (.leaf 185)) (.leaf 32)) (.leaf 32))]],
  .fork [.unit (.link 0 (.leaf 135) (.link 7 (.leaf 198) (.link 6 (.leaf 16) (.leaf 185)))),
  .fork [.unit (.link 0 (.link 7 (.link 7 (.leaf 382) (.link 3 (.leaf 45) (.leaf 47))) (.leaf 92)) (.leaf 32))],
  .fork [.fork [.unit (.link 0 (.link 7 (.leaf 56) (.link 8 (.leaf 185) (.link 4 (.leaf 32) (.leaf 276)))) (.leaf 32))]]],
  .fork [.fork [.unit (.link 0 (.leaf 56) (.link 8 (.leaf 185) (.link 8 (.leaf 16) (.link 4 (.leaf 92) (.leaf 92))))),
  .fork [.unit (.link 0 (.link 6 (.link 0 (.leaf 45) (.leaf 185)) (.leaf 16)) (.link 5 (.leaf 59) (.leaf 276)))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 7 (.link 7 (.link 4 (.leaf 56) (.leaf 16)) (.leaf 178)) (.leaf 322)) (.leaf 32))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 6 (.link 0 (.leaf 45) (.leaf 185)) (.leaf 16)) (.link 5 (.leaf 16) (.leaf 363)))]]]]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.link 4 (.leaf 135) (.leaf 27)) (.link 4 (.leaf 32) (.leaf 47))) (.leaf 32)) (.leaf 9)),
  .fork [.unit (.link 0 (.link 8 (.link 5 (.leaf 153) (.leaf 27)) (.link 6 (.leaf 449) (.leaf 32))) (.leaf 9))]],
  .fork [.unit (.link 0 (.link 8 (.link 7 (.link 4 (.leaf 135) (.leaf 47)) (.link 4 (.leaf 16) (.leaf 47))) (.leaf 32)) (.leaf 9)),
  .fork [.unit (.link 0 (.link 8 (.link 7 (.link 4 (.leaf 328) (.leaf 27)) (.link 4 (.leaf 16) (.leaf 47))) (.leaf 32)) (.leaf 9))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.link 4 (.leaf 91) (.leaf 27)) (.leaf 276)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 9))]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.leaf 143) (.link 6 (.leaf 198) (.leaf 178))) (.leaf 9))],
  .fork [.unit (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 153) (.leaf 27)) (.leaf 178)) (.leaf 92)) (.leaf 9)),
  .rank],.rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 8 (.leaf 133) (.link 6 (.leaf 198) (.link 3 (.leaf 9) (.leaf 47)))) (.leaf 9)),
  .fork [.unit (.link 0 (.link 8 (.leaf 91) (.link 7 (.leaf 400) (.link 4 (.leaf 47) (.leaf 92)))) (.leaf 9))],
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 150) (.leaf 92)) (.link 3 (.leaf 27) (.leaf 27))) (.leaf 9)) (.leaf 9)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 51) (.leaf 47)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 9)) (.leaf 9)),
  .rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 26) (.leaf 92)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 9)) (.leaf 9)),
  .rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 7 (.leaf 137) (.link 6 (.leaf 441) (.link 3 (.leaf 27) (.leaf 47)))) (.leaf 32)),
  .fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 335) (.link 4 (.leaf 32) (.leaf 47))) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 6))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 4 (.leaf 79) (.leaf 276)) (.link 4 (.leaf 27) (.link 0 (.leaf 32) (.leaf 32)))) (.leaf 6))]]],
  .fork [.unit (.link 0 (.leaf 56) (.link 8 (.leaf 198) (.link 6 (.leaf 198) (.leaf 6)))),
  .fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 274) (.link 4 (.leaf 32) (.leaf 47))) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 6))],
  .fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 328) (.link 4 (.leaf 27) (.leaf 32))) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 6)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 335) (.link 4 (.leaf 16) (.leaf 47))) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 6)),
  .rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 400) (.link 4 (.leaf 135) (.leaf 47))) (.leaf 92)) (.leaf 6))],
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 133) (.leaf 27)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 9)) (.leaf 6)),
  .rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 45) (.leaf 92)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 9)) (.leaf 6)),
  .rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.leaf 425) (.link 6 (.leaf 18) (.leaf 198))) (.leaf 6)),
  .rank],
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 146) (.leaf 27)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 6)) (.leaf 6)),
  .rank,.rank],.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.leaf 134) (.link 7 (.leaf 415) (.link 4 (.leaf 32) (.leaf 47)))) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.leaf 91) (.link 7 (.leaf 415) (.link 4 (.leaf 27) (.leaf 92)))) (.leaf 4))],
  .fork [.unit (.link 0 (.link 9 (.link 7 (.link 4 (.leaf 91) (.leaf 27)) (.leaf 423)) (.leaf 32)) (.leaf 4)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 415) (.link 4 (.leaf 51) (.leaf 47))) (.leaf 92)) (.leaf 4))],
  .fork [.unit (.link 0 (.link 9 (.link 7 (.link 4 (.leaf 51) (.leaf 47)) (.leaf 423)) (.leaf 32)) (.leaf 4)),
  .rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 9 (.leaf 143) (.link 6 (.leaf 422) (.leaf 178))) (.leaf 4)),.rank,.rank],
  .rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 415) (.link 4 (.leaf 26) (.leaf 92))) (.leaf 92)) (.leaf 4)),
  .rank],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 143) (.leaf 92)) (.link 4 (.leaf 27) (.leaf 92))) (.leaf 9)) (.leaf 4)),
  .rank,.rank],.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.link 4 (.leaf 18) (.leaf 47)) (.leaf 423)) (.leaf 92)) (.leaf 4)),
  .rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.leaf 396) (.link 7 (.leaf 335) (.leaf 423))) (.leaf 4)),
  .rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.route 1,
  .route 1],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.leaf 199) (.link 5 (.leaf 134) (.leaf 415))) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 415) (.link 4 (.leaf 135) (.leaf 27))) (.leaf 92)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 7 (.link 4 (.leaf 135) (.leaf 27)) (.leaf 423)) (.leaf 32)) (.leaf 1)),
  .rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 9 (.leaf 56) (.link 8 (.leaf 415) (.link 4 (.leaf 92) (.leaf 92)))) (.leaf 1)),
  .rank],
  .fork [.unit (.link 0 (.link 9 (.link 7 (.link 4 (.leaf 56) (.leaf 92)) (.leaf 423)) (.leaf 32)) (.leaf 1)),
  .rank,.rank],.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.leaf 321) (.link 7 (.leaf 400) (.leaf 423))) (.leaf 1)),.rank,
  .rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 143) (.leaf 92)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 6)) (.leaf 1)),
  .rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,
  .rank,.route 1],.fork [.rank,.rank,.route 4,.route 4],.fork [.rank,.rank,.route 4],.route 0,
  .route 0]

theorem pass7x7x6 : verify book 64 [7,7,6] 6 30 plan7x7x6 = true := by decide +kernel

def plan7x7x5 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.leaf 199) (.link 5 (.leaf 415) (.leaf 92))) (.leaf 3))],
  .fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 415) (.link 4 (.leaf 27) (.leaf 92))) (.leaf 92)) (.leaf 3)),
  .rank],
  .fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 423) (.link 4 (.leaf 27) (.leaf 92))) (.leaf 32)) (.leaf 3)),
  .rank,.rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.leaf 56) (.link 8 (.link 7 (.leaf 153) (.link 4 (.leaf 47) (.leaf 92))) (.leaf 92))),
  .rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.leaf 424) (.link 5 (.leaf 153) (.leaf 153))) (.leaf 9)),.rank,
  .rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank,.rank],.rank,.rank,
  .route 5,.route 1],.fork [.rank,.rank,.rank,.route 5],.fork [.rank,.rank,.route 4],.fork [.rank,.rank],
  .route 0]

theorem pass7x7x5 : verify book 64 [7,7,5] 5 31 plan7x7x5 = true := by decide +kernel

def plan7x7x4 : Plan :=
  .fork [.fork [.rank,.rank,.rank,.route 5],.fork [.rank,.rank,.rank],.fork [.rank,.rank],
  .fork [.rank]]

theorem pass7x7x4 : verify book 64 [7,7,4] 4 32 plan7x7x4 = true := by decide +kernel

def plan7x7x3 : Plan :=
  .fork [.fork [.rank,.rank,.rank],.fork [.rank,.rank],
  .fork [.rank]]

theorem pass7x7x3 : verify book 64 [7,7,3] 3 33 plan7x7x3 = true := by decide +kernel

def plan7x7x2 : Plan :=
  .fork [.fork [.rank,.rank],
  .fork [.rank]]

theorem pass7x7x2 : verify book 64 [7,7,2] 2 34 plan7x7x2 = true := by decide +kernel

def plan7x7x1 : Plan :=
  .fork [.fork [.rank]]

theorem pass7x7x1 : verify book 64 [7,7,1] 1 35 plan7x7x1 = true := by decide +kernel

def plan7x7 : Plan :=
  .fork [plan7x7x7,plan7x7x6,plan7x7x5,plan7x7x4,plan7x7x3,plan7x7x2,plan7x7x1]

theorem pass7x7 : start book 7 7 plan7x7 = true := by
  refine verify_fork (by decide) ?_
  refine branches_step ?_ ?_
  · exact pass7x7x7
  refine branches_step ?_ ?_
  · exact pass7x7x6
  refine branches_step ?_ ?_
  · exact pass7x7x5
  refine branches_step ?_ ?_
  · exact pass7x7x4
  refine branches_step ?_ ?_
  · exact pass7x7x3
  refine branches_step ?_ ?_
  · exact pass7x7x2
  refine branches_step ?_ ?_
  · exact pass7x7x1
  exact branches_done

#print axioms pass7x7
end
end KiwiLean.S0047.FiniteCore.Prefix.Fifty
