import KiwiLean.S0047.FinitePrefixBranches
import KiwiLean.S0047.FinitePrefix48Book

namespace KiwiLean.S0047.FiniteCore.Prefix.FortyEight
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan8x7x7x7x7 : Plan :=
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 378) (.link 6 (.leaf 358) (.leaf 185))) (.leaf 9)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 378) (.link 6 (.leaf 358) (.link 3 (.leaf 9) (.leaf 27)))) (.leaf 9)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 358) (.leaf 9)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 9)) (.leaf 9)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 382) (.leaf 47)) (.leaf 337)) (.leaf 9)) (.leaf 9)) (.leaf 0))]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 400) (.leaf 27)) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 9)) (.leaf 9)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 358) (.leaf 147)) (.leaf 92)) (.leaf 9)) (.leaf 9)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 318) (.leaf 276)) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 9)) (.leaf 9)) (.leaf 0))]]]]],
  .fork [.unit (.link 0 (.link 10 (.link 8 (.leaf 378) (.link 5 (.leaf 382) (.leaf 382))) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.link 5 (.leaf 176) (.leaf 27)) (.leaf 185)) (.leaf 9)) (.leaf 6)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.link 5 (.leaf 176) (.leaf 27)) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 9)) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.leaf 382) (.link 4 (.leaf 358) (.leaf 47))) (.leaf 9)) (.leaf 6)) (.leaf 0))]],
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.link 5 (.leaf 387) (.leaf 27)) (.leaf 337)) (.leaf 27)) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 8 (.leaf 151) (.link 6 (.link 5 (.leaf 371) (.leaf 27)) (.leaf 47))) (.leaf 6)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 393) (.link 4 (.leaf 9) (.leaf 147))) (.leaf 92)) (.leaf 6)) (.leaf 0))]]],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 333) (.leaf 343)) (.leaf 419)) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 318) (.link 4 (.leaf 27) (.leaf 147))) (.leaf 92)) (.leaf 6)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.leaf 297) (.link 4 (.leaf 358) (.leaf 276))) (.leaf 9)) (.leaf 9)) (.leaf 0))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.link 4 (.leaf 318) (.leaf 9)) (.leaf 322)) (.leaf 345)) (.leaf 6)) (.leaf 0))]]]]]],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.leaf 338) (.link 5 (.leaf 385) (.leaf 27))) (.leaf 27)) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 8 (.leaf 179) (.link 5 (.leaf 382) (.leaf 177))) (.leaf 6)) (.leaf 0))]],
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.leaf 338) (.link 5 (.leaf 387) (.leaf 27))) (.leaf 27)) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.link 5 (.leaf 176) (.leaf 47)) (.leaf 372)) (.leaf 9)) (.leaf 6)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.link 5 (.leaf 371) (.leaf 6)) (.leaf 185)) (.leaf 92)) (.leaf 6)) (.leaf 0))]]],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.link 5 (.leaf 177) (.leaf 27)) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 9)) (.leaf 6)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 333) (.leaf 158)) (.leaf 419)) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 0 (.link 3 (.leaf 303) (.leaf 9)) (.link 4 (.leaf 32) (.leaf 92))) (.leaf 9)) (.leaf 6)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 393) (.link 4 (.leaf 6) (.leaf 147))) (.leaf 276)) (.leaf 6)) (.leaf 0))]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 395) (.link 4 (.leaf 9) (.leaf 147))) (.leaf 92)) (.leaf 6)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 0 (.link 3 (.leaf 262) (.leaf 9)) (.link 4 (.leaf 32) (.leaf 276))) (.leaf 9)) (.leaf 6)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 0 (.link 4 (.leaf 358) (.leaf 322)) (.leaf 301)) (.leaf 9)) (.leaf 6)) (.leaf 0))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 0 (.link 4 (.leaf 318) (.leaf 361)) (.leaf 301)) (.leaf 9)) (.leaf 6)) (.leaf 0))]]]]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 7 (.leaf 170) (.link 3 (.leaf 27) (.leaf 69))) (.leaf 32)) (.leaf 27)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.link 5 (.leaf 177) (.leaf 6)) (.leaf 402)) (.leaf 27)) (.leaf 6)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.link 5 (.leaf 176) (.leaf 47)) (.leaf 47)) (.leaf 122)) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.leaf 382) (.link 4 (.leaf 92) (.leaf 94))) (.leaf 27)) (.leaf 6)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 5 (.leaf 176) (.leaf 16)) (.link 5 (.leaf 110) (.leaf 276))) (.leaf 6)) (.leaf 0))]]]],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.link 5 (.leaf 177) (.leaf 47)) (.leaf 372)) (.leaf 9)) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 359) (.link 4 (.leaf 27) (.leaf 281))) (.leaf 92)) (.leaf 6)) (.leaf 0))]],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 358) (.link 4 (.leaf 47) (.leaf 101))) (.leaf 92)) (.leaf 6)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.link 5 (.leaf 371) (.leaf 6)) (.leaf 372)) (.leaf 276)) (.leaf 6)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.leaf 393) (.link 4 (.leaf 94) (.leaf 322))) (.leaf 9)) (.leaf 6)) (.leaf 0))]]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 0 (.link 3 (.leaf 262) (.leaf 6)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 9)) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 395) (.link 4 (.leaf 6) (.leaf 147))) (.leaf 276)) (.leaf 6)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 0 (.link 4 (.leaf 359) (.leaf 322)) (.leaf 301)) (.leaf 9)) (.leaf 6)) (.leaf 0))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 0 (.link 4 (.leaf 358) (.leaf 361)) (.leaf 118)) (.leaf 9)) (.leaf 6)) (.leaf 0))]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 5 (.leaf 289) (.leaf 151)) (.link 5 (.leaf 6) (.leaf 381))) (.leaf 6)) (.leaf 0))]]]]]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.link 5 (.leaf 177) (.leaf 47)) (.leaf 47)) (.leaf 122)) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.leaf 177) (.link 4 (.leaf 92) (.leaf 101))) (.leaf 27)) (.leaf 6)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 359) (.link 4 (.leaf 27) (.leaf 101))) (.leaf 276)) (.leaf 6)) (.leaf 0))]]],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 4 (.leaf 88) (.leaf 16)) (.link 6 (.leaf 401) (.leaf 92))) (.leaf 6)) (.leaf 0)),
  reserve1],reserve1],reserve1],reserve1,reserve1],reserve1,
  reserve1]

theorem pass8x7x7x7x7 : verify book 62 [8,7,7,7,7] 7 12 plan8x7x7x7x7 = true := by decide +kernel

def plan8x7x7x7x6 : Plan :=
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 382) (.leaf 16)) (.leaf 185)) (.leaf 27)) (.leaf 4)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.leaf 371) (.link 5 (.leaf 382) (.leaf 32))) (.leaf 27)) (.leaf 4)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 6 (.leaf 393) (.leaf 185)) (.link 5 (.leaf 9) (.leaf 59))) (.leaf 4)) (.leaf 0))]],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 4 (.leaf 358) (.leaf 32)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 9)) (.leaf 4)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 5 (.link 0 (.leaf 382) (.leaf 47)) (.leaf 32)) (.leaf 337)) (.leaf 4)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 393) (.link 4 (.leaf 9) (.leaf 92))) (.link 4 (.leaf 9) (.leaf 16))) (.leaf 4)) (.leaf 0))]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 4 (.leaf 318) (.leaf 32)) (.link 4 (.leaf 32) (.leaf 47))) (.leaf 9)) (.leaf 4)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 371) (.leaf 415)) (.leaf 9)) (.leaf 9)) (.leaf 4)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 371) (.leaf 416)) (.leaf 9)) (.leaf 9)) (.leaf 4)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 382) (.leaf 276)) (.leaf 337)) (.leaf 9)) (.leaf 4)) (.leaf 0))]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 400) (.leaf 92)) (.leaf 345)) (.leaf 9)) (.leaf 4)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 318) (.leaf 276)) (.link 4 (.leaf 9) (.leaf 32))) (.leaf 9)) (.leaf 4)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 367) (.leaf 322)) (.leaf 345)) (.leaf 9)) (.leaf 4)) (.leaf 0))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.leaf 333) (.link 4 (.leaf 324) (.leaf 361))) (.leaf 9)) (.leaf 4)) (.leaf 0))]]]]]]],
  .fork [.fork [.route 11,.fork [.route 11],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 338) (.leaf 16)) (.leaf 185)) (.leaf 92)) (.leaf 4)) (.leaf 0))]]],
  .fork [.route 11,.fork [.route 11],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 262) (.link 6 (.leaf 415) (.leaf 185))) (.leaf 4)) (.leaf 0)),
  .route 11],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.leaf 338) (.link 5 (.leaf 382) (.leaf 276))) (.leaf 9)) (.leaf 4)) (.leaf 0))]]]],
  .fork [.fork [.route 11,.route 11],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 318) (.leaf 47)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 6)) (.leaf 4)) (.leaf 0))],
  .route 11],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 382) (.leaf 322)) (.leaf 345)) (.leaf 6)) (.leaf 4)) (.leaf 0))]]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.leaf 401) (.link 4 (.leaf 318) (.leaf 92))) (.leaf 9)) (.leaf 4)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 400) (.leaf 276)) (.leaf 293)) (.leaf 9)) (.leaf 4)) (.leaf 0))]],
  .route 11],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.leaf 333) (.link 4 (.leaf 358) (.leaf 361))) (.leaf 6)) (.leaf 4)) (.leaf 0))]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 5 (.leaf 151) (.leaf 6)) (.link 6 (.leaf 345) (.leaf 381))) (.leaf 4)) (.leaf 0))]]]]]]]],
  .fork [.fork [.fork [.route 11],.fork [.route 11,.route 11],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 319) (.leaf 47)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 6)) (.leaf 4)) (.leaf 0))],
  .route 11],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 331) (.leaf 322)) (.leaf 185)) (.leaf 6)) (.leaf 4)) (.leaf 0))]]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.leaf 297) (.link 5 (.leaf 415) (.leaf 47))) (.leaf 6)) (.leaf 4)) (.leaf 0)),
  .route 11,.route 11],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.leaf 401) (.link 4 (.leaf 319) (.leaf 92))) (.leaf 9)) (.leaf 4)) (.leaf 0)),
  .rank],.route 11],.rank],.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.leaf 401) (.leaf 419)) (.leaf 118)) (.leaf 4)) (.leaf 0))],
  .route 11,.route 11],.rank,.rank],.rank,.rank],.rank,
  .rank]

theorem pass8x7x7x7x6 : verify book 62 [8,7,7,7,6] 6 13 plan8x7x7x7x6 = true := by decide +kernel

def plan8x7x7x7x5 : Plan :=
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 0 (.link 5 (.leaf 269) (.leaf 405)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 4)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 382) (.leaf 32)) (.link 3 (.leaf 4) (.leaf 47))) (.leaf 27)) (.leaf 4)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 263) (.link 6 (.leaf 415) (.leaf 185))) (.leaf 4)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 382) (.leaf 92)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 4)) (.leaf 4)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 298) (.leaf 16)) (.leaf 184)) (.leaf 276)) (.leaf 4)) (.leaf 0))]]]],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 9 (.link 6 (.leaf 169) (.leaf 394)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 4)) (.leaf 0))],
  .fork [.route 105,
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 4 (.leaf 172) (.leaf 27)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 9)) (.leaf 4)) (.leaf 0))]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 269) (.leaf 47)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 9)) (.leaf 4)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.leaf 154) (.link 5 (.leaf 382) (.leaf 276))) (.leaf 9)) (.leaf 4)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 290) (.leaf 322)) (.leaf 185)) (.leaf 9)) (.leaf 4)) (.leaf 0))]]]]],
  .fork [.fork [.route 105,
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 416) (.link 3 (.leaf 4) (.leaf 47))) (.leaf 9)) (.leaf 9)) (.leaf 4)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.leaf 154) (.link 5 (.leaf 151) (.leaf 276))) (.leaf 27)) (.leaf 4)) (.leaf 0))]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 269) (.leaf 92)) (.link 4 (.leaf 9) (.leaf 92))) (.leaf 9)) (.leaf 4)) (.leaf 0)),
  .rank],.rank],.rank],.rank,.rank],.fork [.fork [.fork [.route 11,.route 11],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 331) (.leaf 47)) (.leaf 419)) (.leaf 4)) (.leaf 4)) (.leaf 0)),
  .route 11,.route 11],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 382) (.leaf 92)) (.link 4 (.leaf 6) (.leaf 92))) (.leaf 4)) (.leaf 4)) (.leaf 0)),
  .rank],.route 11],.rank],.fork [.fork [.fork [.route 105],.route 11,.route 11],.rank,.rank],.rank,.rank],
  .route 5,.route 5,
  .route 5]

theorem pass8x7x7x7x5 : verify book 62 [8,7,7,7,5] 5 14 plan8x7x7x7x5 = true := by decide +kernel

def plan8x7x7x7x4 : Plan :=
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 199) (.link 5 (.leaf 409) (.leaf 40))) (.leaf 4)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 5 (.leaf 409) (.leaf 40)) (.leaf 418)) (.leaf 4)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 4 (.leaf 326) (.leaf 32)) (.link 4 (.leaf 4) (.leaf 276))) (.leaf 27)) (.leaf 4)) (.leaf 0))]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 199) (.link 5 (.leaf 92) (.link 4 (.leaf 4) (.leaf 282)))) (.leaf 4)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 154) (.leaf 92)) (.leaf 282)) (.leaf 92)) (.leaf 4)) (.leaf 0)),
  .rank],.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 423) (.link 3 (.leaf 4) (.leaf 47))) (.leaf 70)) (.leaf 4)) (.leaf 0)),
  .route 105],.rank,.rank],.rank,.rank],.rank,.rank],.route 27,.route 5,
  .route 5]

theorem pass8x7x7x7x4 : verify book 62 [8,7,7,7,4] 4 15 plan8x7x7x7x4 = true := by decide +kernel

def plan8x7x7x7x3 : Plan :=
  .rank

theorem pass8x7x7x7x3 : verify book 62 [8,7,7,7,3] 3 16 plan8x7x7x7x3 = true := by decide +kernel

def plan8x7x7x7x2 : Plan :=
  .rank

theorem pass8x7x7x7x2 : verify book 62 [8,7,7,7,2] 2 17 plan8x7x7x7x2 = true := by decide +kernel

def plan8x7x7x7x1 : Plan :=
  .rank

theorem pass8x7x7x7x1 : verify book 62 [8,7,7,7,1] 1 18 plan8x7x7x7x1 = true := by decide +kernel

def plan8x7x7x7 : Plan :=
  .fork [plan8x7x7x7x7,plan8x7x7x7x6,plan8x7x7x7x5,plan8x7x7x7x4,plan8x7x7x7x3,plan8x7x7x7x2,plan8x7x7x7x1]

theorem pass8x7x7x7 : verify book 63 [8,7,7,7] 7 19 plan8x7x7x7 = true := by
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

def plan8x7x7x6 : Plan :=
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 385) (.leaf 32)) (.leaf 185)) (.leaf 27)) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.leaf 257) (.link 8 (.leaf 393) (.link 6 (.leaf 59) (.leaf 185)))) (.leaf 0))]],
  .fork [.route 12,.fork [.route 12],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 176) (.leaf 92)) (.leaf 185)) (.leaf 9)) (.leaf 1)) (.leaf 0))]]],
  .fork [.route 12,.fork [.route 12],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 6 (.leaf 179) (.link 3 (.leaf 9) (.leaf 47))) (.link 5 (.leaf 9) (.leaf 59))) (.leaf 1)) (.leaf 0)),
  .route 12],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.leaf 382) (.link 4 (.leaf 358) (.leaf 276))) (.leaf 9)) (.leaf 1)) (.leaf 0))]]]],
  .fork [.fork [.route 12,.route 12],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 151) (.link 7 (.link 5 (.leaf 371) (.leaf 92)) (.leaf 47))) (.leaf 1)) (.leaf 0))],
  .route 12],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 385) (.leaf 322)) (.leaf 345)) (.leaf 9)) (.leaf 1)) (.leaf 0))]]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 9 (.link 7 (.link 4 (.leaf 318) (.leaf 9)) (.leaf 423)) (.leaf 9)) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 9 (.link 7 (.link 5 (.leaf 400) (.leaf 337)) (.leaf 276)) (.leaf 9)) (.leaf 1)) (.leaf 0))]],
  .route 12],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 318) (.leaf 361)) (.link 4 (.leaf 9) (.leaf 16))) (.leaf 9)) (.leaf 1)) (.leaf 0))]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 9 (.link 4 (.leaf 145) (.leaf 9)) (.link 6 (.leaf 343) (.leaf 381))) (.leaf 1)) (.leaf 0))]]]]]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 331) (.link 4 (.leaf 27) (.leaf 32))) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 177) (.leaf 32)) (.leaf 178)) (.leaf 27)) (.leaf 1)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 199) (.link 5 (.leaf 331) (.leaf 382))) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.leaf 338) (.link 5 (.leaf 385) (.leaf 92))) (.leaf 27)) (.leaf 1)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 6 (.leaf 181) (.leaf 6)) (.link 5 (.leaf 176) (.leaf 276))) (.leaf 1)) (.leaf 0))]]]],
  .fork [.fork [.route 12],.fork [.route 12,.route 12],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 177) (.leaf 92)) (.leaf 185)) (.leaf 9)) (.leaf 1)) (.leaf 0))],
  .route 12],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 393) (.link 4 (.leaf 9) (.leaf 322))) (.link 4 (.leaf 6) (.leaf 16))) (.leaf 1)) (.leaf 0))]]]]],
  .fork [.fork [.route 106,.route 12,.route 12],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 4 (.leaf 318) (.leaf 16)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 6)) (.leaf 1)) (.leaf 0)),
  .rank],.route 12],.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 409) (.leaf 47)) (.leaf 122)) (.leaf 27)) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 359) (.leaf 92)) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 6)) (.leaf 1)) (.leaf 0))]],
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.link 5 (.leaf 331) (.leaf 1)) (.leaf 47)) (.leaf 419)) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 177) (.link 4 (.leaf 6) (.leaf 92))) (.link 4 (.leaf 16) (.leaf 32))) (.leaf 1)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 319) (.leaf 276)) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 6)) (.leaf 1)) (.leaf 0))]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 4 (.leaf 325) (.leaf 92)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 6)) (.leaf 1)) (.leaf 0)),
  .rank],.rank],.rank],.fork [.fork [.fork [.route 106],.route 12,.route 12],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 6 (.leaf 395) (.leaf 401)) (.link 5 (.leaf 6) (.leaf 109))) (.leaf 1)) (.leaf 0)),
  .rank],.rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 9 (.link 5 (.leaf 405) (.leaf 27)) (.link 5 (.leaf 32) (.link 3 (.leaf 4) (.leaf 27)))) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 266) (.link 6 (.leaf 409) (.link 3 (.leaf 27) (.leaf 27)))) (.leaf 1)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 9 (.link 5 (.leaf 385) (.leaf 415)) (.leaf 27)) (.leaf 4)) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 9 (.link 5 (.leaf 385) (.leaf 416)) (.leaf 27)) (.leaf 4)) (.leaf 1)) (.leaf 0))]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 298) (.link 8 (.link 5 (.leaf 385) (.leaf 92)) (.leaf 47))) (.leaf 1)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 6 (.leaf 159) (.leaf 16)) (.link 5 (.leaf 176) (.leaf 276))) (.leaf 1)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 6 (.leaf 142) (.leaf 16)) (.link 5 (.leaf 385) (.leaf 322))) (.leaf 1)) (.leaf 0))]]]]],
  .fork [.fork [.route 12,.route 12],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 298) (.link 8 (.link 5 (.leaf 415) (.leaf 9)) (.leaf 47))) (.leaf 1)) (.leaf 0)),
  .route 12,.route 12],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 371) (.leaf 92)) (.leaf 282)) (.leaf 92)) (.leaf 1)) (.leaf 0)),
  .rank],.route 12],.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 415) (.leaf 4)) (.leaf 337)) (.leaf 92)) (.leaf 1)) (.leaf 0))],
  .route 12,.route 12],.rank,.rank],.rank,.rank],.fork [.fork [.fork [.route 11,.route 11,.route 11],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 4 (.leaf 272) (.leaf 92)) (.leaf 419)) (.leaf 6)) (.leaf 1)) (.leaf 0))],
  .route 11,.route 11],.rank,.rank],.route 6,.route 6,.route 6],.route 29,.route 29,.route 29],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 199) (.link 5 (.leaf 415) (.leaf 428))) (.leaf 4)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 154) (.link 5 (.leaf 415) (.leaf 4))) (.leaf 92)) (.leaf 1)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 154) (.link 5 (.leaf 416) (.leaf 4))) (.leaf 92)) (.leaf 1)) (.leaf 0)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 6 (.leaf 413) (.leaf 4)) (.link 5 (.leaf 109) (.link 3 (.leaf 4) (.leaf 47)))) (.leaf 1)) (.leaf 0)),
  .rank],.rank,.rank],.rank,.rank],.route 32,.route 32,.route 32],.rank,.route 5,.route 5],.route 4,.route 4,
  .route 4]

theorem pass8x7x7x6 : verify book 63 [8,7,7,6] 6 20 plan8x7x7x6 = true := by decide +kernel

def plan8x7x7x5 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 267) (.link 6 (.leaf 409) (.link 3 (.leaf 27) (.leaf 27)))) (.leaf 1)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.leaf 409) (.link 3 (.leaf 253) (.leaf 47))) (.leaf 27)) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 270) (.link 4 (.leaf 27) (.leaf 32))) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 1)) (.leaf 0))]],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 382) (.link 7 (.link 5 (.leaf 415) (.leaf 1)) (.leaf 47))) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 409) (.leaf 178)) (.leaf 92)) (.leaf 1)) (.leaf 1)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 5 (.leaf 176) (.leaf 276)) (.link 6 (.leaf 32) (.link 4 (.leaf 1) (.leaf 32)))) (.leaf 1)) (.leaf 0))]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 382) (.leaf 92)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 1)) (.leaf 1)) (.leaf 0)),
  .rank],.rank],.rank],.fork [.fork [.route 12,.route 12,.route 12],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 307) (.leaf 47)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 9)) (.leaf 1)) (.leaf 0))],
  .route 12,.route 12],.rank,.rank],.route 7,.route 7,.route 7],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 4 (.leaf 316) (.leaf 47)) (.leaf 419)) (.leaf 6)) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 4 (.leaf 357) (.leaf 27)) (.leaf 419)) (.leaf 6)) (.leaf 1)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 360) (.leaf 92)) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 6)) (.leaf 1)) (.leaf 0)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 315) (.leaf 92)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 6)) (.leaf 1)) (.leaf 0)),
  .rank],.rank,.rank],.rank,.rank],.route 34,.route 7,.route 7],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 415) (.leaf 4)) (.link 3 (.leaf 1) (.leaf 47))) (.leaf 92)) (.leaf 1)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 360) (.leaf 92)) (.link 5 (.leaf 27) (.leaf 59))) (.leaf 4)) (.leaf 1)) (.leaf 0)),
  .rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 360) (.link 4 (.leaf 92) (.leaf 282))) (.leaf 92)) (.leaf 1)) (.leaf 0)),
  .rank,.rank],.rank,.rank],.rank,.rank],.rank,.route 7,.route 7],.rank,.route 29,.route 29],.route 3,.route 3,
  .route 3]

theorem pass8x7x7x5 : verify book 63 [8,7,7,5] 5 21 plan8x7x7x5 = true := by decide +kernel

def plan8x7x7x4 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 364) (.leaf 92)) (.leaf 419)) (.leaf 1)) (.leaf 1)) (.leaf 0)),
  .rank],.route 46,.route 46,.route 46],.rank,.rank,.rank],.rank,.route 7,.route 7],.rank,.rank,.rank],.route 20,
  .route 3,
  .route 3]

theorem pass8x7x7x4 : verify book 63 [8,7,7,4] 4 22 plan8x7x7x4 = true := by decide +kernel

def plan8x7x7x3 : Plan :=
  reserve0

theorem pass8x7x7x3 : verify book 63 [8,7,7,3] 3 23 plan8x7x7x3 = true := by decide +kernel

def plan8x7x7x2 : Plan :=
  .route 21

theorem pass8x7x7x2 : verify book 63 [8,7,7,2] 2 24 plan8x7x7x2 = true := by decide +kernel

def plan8x7x7x1 : Plan :=
  .route 21

theorem pass8x7x7x1 : verify book 63 [8,7,7,1] 1 25 plan8x7x7x1 = true := by decide +kernel

def plan8x7x7 : Plan :=
  .fork [plan8x7x7x7,plan8x7x7x6,plan8x7x7x5,plan8x7x7x4,plan8x7x7x3,plan8x7x7x2,plan8x7x7x1]

theorem pass8x7x7 : verify book 64 [8,7,7] 7 26 plan8x7x7 = true := by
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

def plan8x7x6 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.route 13,.fork [.route 13],
  .fork [.fork [.unit (.link 0 (.link 10 (.leaf 45) (.link 7 (.leaf 378) (.link 5 (.leaf 92) (.leaf 178)))) (.leaf 0))]]],
  .fork [.route 13,.fork [.route 13],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 199) (.link 5 (.leaf 56) (.leaf 385))) (.leaf 9)) (.leaf 0)),
  .route 13],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 56) (.link 8 (.leaf 185) (.link 4 (.leaf 16) (.leaf 276)))) (.leaf 9)) (.leaf 0))]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 135) (.leaf 27)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 9)) (.leaf 9)) (.leaf 0))],
  .fork [.route 13,.route 13],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 134) (.leaf 92)) (.leaf 185)) (.leaf 9)) (.leaf 9)) (.leaf 0))],
  .route 13],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 45) (.leaf 322)) (.leaf 185)) (.leaf 9)) (.leaf 9)) (.leaf 0))]]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 151) (.link 7 (.link 4 (.leaf 135) (.leaf 47)) (.leaf 47))) (.leaf 9)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 134) (.leaf 92)) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 9)) (.leaf 9)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 34) (.leaf 276)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 9)) (.leaf 9)) (.leaf 0))]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 3 (.leaf 45) (.leaf 9)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 9)) (.leaf 9)) (.leaf 0)),
  .rank],.route 13],.rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 365) (.link 3 (.leaf 27) (.leaf 75))) (.leaf 27)) (.leaf 27)) (.leaf 0)),
  .fork [.route 13],.fork [.route 13,.route 13],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 0 (.leaf 382) (.link 4 (.link 0 (.leaf 56) (.leaf 92)) (.leaf 47))) (.leaf 6)) (.leaf 0))],
  .route 13],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 0 (.link 4 (.leaf 49) (.leaf 16)) (.link 4 (.leaf 171) (.leaf 322))) (.leaf 6)) (.leaf 0))]]]]],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.leaf 409) (.link 5 (.leaf 26) (.leaf 409))) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 149) (.link 3 (.leaf 9) (.leaf 27))) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 6)) (.leaf 0))]],
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 5 (.leaf 138) (.leaf 16)) (.link 5 (.leaf 415) (.leaf 9))) (.leaf 6)) (.leaf 0)),
  .route 13,.route 13],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.link 4 (.leaf 56) (.leaf 9)) (.leaf 92)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 6)) (.leaf 0)),
  .rank],.route 13],.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 335) (.leaf 343)) (.leaf 419)) (.leaf 6)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.leaf 150) (.link 4 (.leaf 92) (.leaf 147))) (.leaf 27)) (.leaf 6)) (.leaf 0)),
  .rank],.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 4 (.leaf 134) (.leaf 32)) (.link 6 (.leaf 198) (.leaf 6))) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 138) (.leaf 401)) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 6)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 112) (.leaf 170)) (.link 4 (.leaf 32) (.leaf 276))) (.leaf 6)) (.leaf 0))]]],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 198) (.leaf 14)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 6)) (.leaf 0))],
  .route 13,.route 13],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.leaf 425) (.link 5 (.leaf 297) (.leaf 287))) (.leaf 6)) (.leaf 0)),
  .rank],.rank,.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 4 (.leaf 146) (.leaf 6)) (.link 6 (.leaf 401) (.leaf 92))) (.leaf 6)) (.leaf 0)),
  .rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 0 (.link 5 (.leaf 134) (.leaf 405)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 4)) (.leaf 0))],
  .fork [.route 13,.route 13],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 199) (.link 5 (.leaf 274) (.leaf 176))) (.leaf 4)) (.leaf 0)),
  .route 13,.route 13],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 45) (.link 7 (.leaf 423) (.leaf 185))) (.leaf 4)) (.leaf 0)),
  .rank],.route 13],.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 4 (.leaf 274) (.leaf 27)) (.leaf 419)) (.leaf 9)) (.leaf 4)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 134) (.leaf 92)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 9)) (.leaf 4)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 4 (.leaf 36) (.leaf 276)) (.leaf 27)) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 4)) (.leaf 0))]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 134) (.leaf 47)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 9)) (.leaf 4)) (.leaf 0))],
  .route 13,.route 13],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 134) (.leaf 92)) (.link 4 (.leaf 9) (.leaf 92))) (.leaf 9)) (.leaf 4)) (.leaf 0)),
  .rank],.rank,.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 4 (.leaf 133) (.leaf 47)) (.leaf 419)) (.leaf 6)) (.leaf 4)) (.leaf 0)),
  .route 11,.route 11,.route 11],.route 8,.route 8,.route 8],.route 35,.route 35,.route 35],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 150) (.leaf 47)) (.leaf 419)) (.leaf 4)) (.leaf 4)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 153) (.leaf 92)) (.link 3 (.leaf 4) (.leaf 47))) (.leaf 27)) (.leaf 4)) (.leaf 0)),
  .rank],.rank,.rank],.route 39,.route 39,.route 39],.rank,.rank,.rank],.rank,.route 5,.route 5],.route 24,
  .route 24,.route 24],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 133) (.link 6 (.leaf 409) (.link 3 (.leaf 27) (.leaf 27)))) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 150) (.link 4 (.leaf 27) (.leaf 32))) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 1)) (.leaf 0))]],
  .fork [.route 13,.route 13,.route 13],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 138) (.link 7 (.leaf 47) (.link 5 (.leaf 92) (.leaf 178)))) (.leaf 1)) (.leaf 0))],
  .route 13,.route 13],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 4 (.leaf 135) (.leaf 47)) (.leaf 419)) (.leaf 9)) (.leaf 1)) (.leaf 0)),
  .route 12,.route 12,.route 12],.route 9,.route 9,.route 9],.route 36,.route 36,.route 36],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 4 (.leaf 146) (.leaf 47)) (.leaf 419)) (.leaf 6)) (.leaf 1)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 134) (.leaf 92)) (.link 4 (.leaf 32) (.leaf 92))) (.leaf 6)) (.leaf 1)) (.leaf 0)),
  .rank],.rank,.rank],.route 41,.route 41,.route 41],.rank,.route 36,.route 36],.rank,.rank,.rank],.route 1,
  .route 1,.route 1,.route 1],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 0 (.link 4 (.link 0 (.leaf 328) (.leaf 92)) (.leaf 1)) (.link 5 (.leaf 59) (.leaf 92))) (.leaf 1)) (.leaf 0)),
  .rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.route 7,.route 7],.rank,.rank,.rank],.route 1,
  .route 1,.route 1],reserve0,.route 19,
  .route 19]

theorem pass8x7x6 : verify book 64 [8,7,6] 6 27 plan8x7x6 = true := by decide +kernel

def plan8x7x5 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.leaf 409) (.link 5 (.leaf 409) (.leaf 47))) (.leaf 2)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 409) (.link 3 (.leaf 27) (.leaf 27))) (.leaf 92)) (.leaf 2)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 112) (.link 0 (.leaf 96) (.link 4 (.leaf 27) (.leaf 276)))) (.leaf 27)) (.leaf 0))]]],
  .fork [.unit (.link 0 (.link 10 (.leaf 137) (.link 6 (.leaf 51) (.link 0 (.leaf 47) (.link 3 (.leaf 47) (.leaf 47))))) (.leaf 0)),
  .route 13,.route 13,.route 13],.route 10,.route 10,.route 10],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 9 (.link 5 (.leaf 415) (.leaf 9)) (.link 5 (.leaf 59) (.leaf 92))) (.leaf 5)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 10 (.link 0 (.link 4 (.leaf 398) (.leaf 92)) (.link 5 (.leaf 32) (.leaf 109))) (.leaf 5)) (.leaf 0)),
  .rank],.rank,.rank],.route 43,.route 10,.route 10],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 425) (.link 6 (.leaf 198) (.leaf 6))) (.leaf 5)) (.leaf 0)),
  .rank],.route 47,.route 47,.route 47],.rank,.route 10,.route 10],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 423) (.link 3 (.leaf 2) (.leaf 47))) (.leaf 92)) (.leaf 4)) (.leaf 0)),
  .rank,.rank],.rank,.rank,.rank],.rank,.route 10,.route 10],.rank,.rank,.rank],.rank,.route 28,.route 28],.rank,
  .route 24,.route 24],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 0 (.link 4 (.leaf 146) (.leaf 143)) (.link 5 (.leaf 109) (.leaf 92))) (.leaf 1)) (.leaf 0)),
  .rank,.rank,.rank],.rank,.rank,.rank],.rank,.route 10,.route 10],.rank,.route 36,.route 36],.rank,.route 63,
  .route 63],.route 1,.route 1,.route 1],.route 0,.route 0,
  .route 0]

theorem pass8x7x5 : verify book 64 [8,7,5] 5 28 plan8x7x5 = true := by decide +kernel

def plan8x7x4 : Plan :=
  reserve0

theorem pass8x7x4 : verify book 64 [8,7,4] 4 29 plan8x7x4 = true := by decide +kernel

def plan8x7x3 : Plan :=
  reserve0

theorem pass8x7x3 : verify book 64 [8,7,3] 3 30 plan8x7x3 = true := by decide +kernel

def plan8x7x2 : Plan :=
  reserve0

theorem pass8x7x2 : verify book 64 [8,7,2] 2 31 plan8x7x2 = true := by decide +kernel

def plan8x7x1 : Plan :=
  reserve0

theorem pass8x7x1 : verify book 64 [8,7,1] 1 32 plan8x7x1 = true := by decide +kernel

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
end KiwiLean.S0047.FiniteCore.Prefix.FortyEight
