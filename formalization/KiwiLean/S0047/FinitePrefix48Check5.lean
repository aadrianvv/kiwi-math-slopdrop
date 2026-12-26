import KiwiLean.S0047.FinitePrefixBranches
import KiwiLean.S0047.FinitePrefix48Book

namespace KiwiLean.S0047.FiniteCore.Prefix.FortyEight
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan8x8x8x8x8 : Plan :=
  .fork [.short,
  .fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 343) (.link 4 (.leaf 318) (.leaf 358))) (.leaf 9)) (.leaf 6))],
  .fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 289) (.link 4 (.leaf 358) (.leaf 358))) (.leaf 9)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 145) (.leaf 9)) (.link 4 (.leaf 145) (.leaf 27))) (.leaf 6)) (.leaf 6))]],
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 358) (.leaf 176)) (.leaf 301)) (.leaf 6)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 394) (.link 4 (.leaf 268) (.leaf 358))) (.leaf 6)) (.leaf 6))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 145) (.leaf 6)) (.link 4 (.leaf 145) (.leaf 47))) (.leaf 6)) (.leaf 6))]]],
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 382) (.leaf 176)) (.leaf 128)) (.leaf 6)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 359) (.leaf 176)) (.leaf 301)) (.leaf 6)) (.leaf 6))],
  .fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 394) (.link 4 (.leaf 268) (.leaf 359))) (.leaf 6)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 331) (.leaf 400)) (.leaf 301)) (.leaf 6)) (.leaf 6))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 145) (.leaf 6)) (.link 4 (.leaf 271) (.leaf 92))) (.leaf 6)) (.leaf 6))]]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 331) (.link 4 (.leaf 359) (.leaf 359))) (.leaf 6)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 382) (.leaf 177)) (.leaf 128)) (.leaf 6)) (.leaf 6))]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 297) (.leaf 409)) (.leaf 118)) (.leaf 6)) (.leaf 6))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 338) (.leaf 109)) (.link 3 (.leaf 9) (.leaf 66))) (.leaf 6)) (.leaf 6))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 145) (.leaf 6)) (.link 4 (.leaf 88) (.leaf 276))) (.leaf 6)) (.leaf 6))]]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 5 (.link 0 (.leaf 177) (.leaf 98)) (.leaf 47)) (.leaf 118)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 76) (.leaf 94)) (.link 4 (.leaf 32) (.leaf 92))) (.leaf 6)) (.leaf 6))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 88) (.leaf 16)) (.link 4 (.leaf 88) (.leaf 276))) (.leaf 6)) (.leaf 6))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 297) (.leaf 330)) (.link 3 (.leaf 6) (.leaf 66))) (.leaf 6)) (.leaf 6))]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 5 (.leaf 113) (.link 0 (.leaf 118) (.leaf 361))) (.leaf 118)) (.leaf 6))]]]]]]]]

theorem pass8x8x8x8x8 : verify book 62 [8,8,8,8,8] 8 8 plan8x8x8x8x8 = true := by decide +kernel

def plan8x8x8x8x7 : Plan :=
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 333) (.link 5 (.leaf 378) (.leaf 147))) (.leaf 9)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 394) (.leaf 324)) (.leaf 345)) (.leaf 9)) (.leaf 4))]],
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.link 5 (.leaf 371) (.leaf 178)) (.leaf 9)) (.leaf 9)) (.leaf 6)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 343) (.link 0 (.leaf 343) (.leaf 402))) (.leaf 6)) (.leaf 4))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 151) (.link 4 (.leaf 47) (.leaf 147))) (.leaf 9)) (.leaf 6)) (.leaf 4))]]],
  .fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 262) (.link 6 (.leaf 185) (.leaf 178))) (.leaf 6)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 393) (.link 4 (.leaf 27) (.leaf 147))) (.leaf 6)) (.leaf 6)) (.leaf 4))],
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 394) (.link 4 (.leaf 27) (.leaf 147))) (.leaf 6)) (.leaf 6)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.link 5 (.leaf 371) (.leaf 47)) (.leaf 337)) (.leaf 6)) (.leaf 6)) (.leaf 4))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 343) (.link 0 (.leaf 401) (.link 3 (.leaf 9) (.leaf 9)))) (.leaf 6)) (.leaf 4))]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 8 (.link 3 (.leaf 303) (.leaf 6)) (.leaf 185)) (.leaf 27)) (.leaf 6)) (.leaf 4))],
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.link 5 (.leaf 371) (.leaf 27)) (.leaf 372)) (.leaf 6)) (.leaf 6)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 297) (.link 5 (.leaf 47) (.leaf 178))) (.leaf 6)) (.leaf 6)) (.leaf 4))]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 395) (.link 4 (.leaf 27) (.leaf 147))) (.leaf 6)) (.leaf 6)) (.leaf 4))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 158) (.link 0 (.leaf 401) (.link 3 (.leaf 9) (.leaf 9)))) (.leaf 6)) (.leaf 4))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 265) (.leaf 6)) (.link 5 (.leaf 151) (.leaf 276))) (.leaf 6)) (.leaf 4))]]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 170) (.link 4 (.leaf 27) (.leaf 94))) (.leaf 27)) (.leaf 6)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.link 5 (.leaf 338) (.leaf 47)) (.leaf 122)) (.leaf 27)) (.leaf 6)) (.leaf 4))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 401) (.link 5 (.leaf 382) (.leaf 80))) (.leaf 6)) (.leaf 4))]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 8 (.link 3 (.leaf 262) (.leaf 47)) (.leaf 47)) (.leaf 122)) (.leaf 6)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 401) (.link 4 (.leaf 27) (.leaf 101))) (.leaf 9)) (.leaf 6)) (.leaf 4))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 319) (.leaf 6)) (.link 4 (.leaf 264) (.leaf 276))) (.leaf 6)) (.leaf 4))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 268) (.leaf 322)) (.link 5 (.leaf 9) (.leaf 118))) (.leaf 6)) (.leaf 4))]]]]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 113) (.leaf 109)) (.link 3 (.leaf 47) (.leaf 69))) (.leaf 6)) (.leaf 4))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 170) (.leaf 276)) (.link 3 (.leaf 6) (.leaf 67))) (.leaf 6)) (.leaf 4))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 331) (.leaf 330)) (.link 3 (.leaf 6) (.leaf 69))) (.leaf 6)) (.leaf 4))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 268) (.leaf 361)) (.link 5 (.leaf 6) (.leaf 118))) (.leaf 6)) (.leaf 4))]]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.link 4 (.leaf 88) (.leaf 6)) (.leaf 381)) (.link 4 (.leaf 6) (.leaf 98))) (.leaf 4))]]]]]]]]]

theorem pass8x8x8x8x7 : verify book 62 [8,8,8,8,7] 7 9 plan8x8x8x8x7 = true := by decide +kernel

def plan8x8x8x8x6 : Plan :=
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 378) (.leaf 185)) (.leaf 123)) (.leaf 9)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 378) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 123)) (.leaf 9)) (.leaf 4))],
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 326) (.leaf 394)) (.leaf 345)) (.leaf 9)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 272) (.link 5 (.leaf 400) (.leaf 324))) (.leaf 9)) (.leaf 4))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 396) (.leaf 324)) (.leaf 345)) (.leaf 9)) (.leaf 4))]]]],
  .fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 263) (.link 6 (.leaf 185) (.leaf 178))) (.leaf 6)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 173) (.leaf 281)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 4)) (.leaf 4))],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 174) (.leaf 281)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 4)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 145) (.leaf 16)) (.link 5 (.leaf 331) (.leaf 47))) (.leaf 4)) (.leaf 4))]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 264) (.leaf 151)) (.link 4 (.leaf 32) (.leaf 47))) (.leaf 4)) (.leaf 4))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 264) (.leaf 367)) (.link 4 (.leaf 9) (.leaf 92))) (.leaf 4)) (.leaf 4))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 264) (.leaf 151)) (.link 4 (.leaf 9) (.leaf 276))) (.leaf 4)) (.leaf 4))]]]]],
  .route 5,.route 5,.route 5,
  .route 5]

theorem pass8x8x8x8x6 : verify book 62 [8,8,8,8,6] 6 10 plan8x8x8x8x6 = true := by decide +kernel

def plan8x8x8x8x5 : Plan :=
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 173) (.leaf 282)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 4)) (.leaf 4))],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 174) (.leaf 282)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 4)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 173) (.leaf 47)) (.link 4 (.leaf 16) (.leaf 102))) (.leaf 4)) (.leaf 4))]],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 174) (.leaf 102)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 4)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 119) (.leaf 398)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 4)) (.leaf 4))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 77) (.leaf 382)) (.link 4 (.leaf 9) (.leaf 92))) (.leaf 4)) (.leaf 4))]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 114) (.link 5 (.leaf 333) (.leaf 415))) (.leaf 4)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 114) (.link 5 (.leaf 333) (.leaf 416))) (.leaf 4)) (.leaf 4))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 367) (.link 5 (.leaf 276) (.link 4 (.leaf 9) (.leaf 37)))) (.leaf 9)) (.leaf 4))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 310) (.leaf 4)) (.link 5 (.leaf 318) (.leaf 330))) (.leaf 4)) (.leaf 4))]]]]]],
  .fork [.fork [.route 89,
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.leaf 154) (.link 6 (.leaf 47) (.leaf 184))) (.leaf 6)) (.leaf 4)) (.leaf 4))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 173) (.leaf 282)) (.link 4 (.leaf 6) (.leaf 92))) (.leaf 4)) (.leaf 4))]]],
  .fork [.fork [.route 89],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 52) (.link 5 (.leaf 367) (.leaf 415))) (.leaf 4)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 52) (.link 5 (.leaf 367) (.leaf 416))) (.leaf 4)) (.leaf 4))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 298) (.leaf 16)) (.link 4 (.leaf 262) (.leaf 276))) (.leaf 4)) (.leaf 4))]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 119) (.leaf 398)) (.link 4 (.leaf 6) (.leaf 92))) (.leaf 4)) (.leaf 4))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.link 5 (.leaf 154) (.leaf 147)) (.leaf 276)) (.leaf 6)) (.leaf 4)) (.leaf 4))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 89) (.leaf 6)) (.link 5 (.leaf 358) (.leaf 330))) (.leaf 4)) (.leaf 4))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 64) (.link 6 (.leaf 363) (.link 4 (.leaf 9) (.leaf 147)))) (.leaf 4)) (.leaf 4))]]]]]]],
  .route 5,.route 5,
  .route 5]

theorem pass8x8x8x8x5 : verify book 62 [8,8,8,8,5] 5 11 plan8x8x8x8x5 = true := by decide +kernel

def plan8x8x8x8x4 : Plan :=
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.link 0 (.leaf 154) (.leaf 32)) (.leaf 4)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 4)) (.leaf 4)),
  .fork [.route 95],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 385) (.leaf 415)) (.leaf 23)) (.leaf 4)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 385) (.leaf 416)) (.leaf 23)) (.leaf 4)) (.leaf 4))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 298) (.leaf 16)) (.link 4 (.leaf 263) (.leaf 276))) (.leaf 4)) (.leaf 4))]]]],
  .fork [.fork [.route 95,
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 387) (.leaf 416)) (.leaf 23)) (.leaf 4)) (.leaf 4))]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 269) (.leaf 47)) (.link 5 (.leaf 99) (.leaf 109))) (.leaf 4)) (.leaf 4))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.link 0 (.leaf 298) (.leaf 32)) (.leaf 4)) (.link 4 (.leaf 9) (.leaf 276))) (.leaf 4)) (.leaf 4))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 77) (.leaf 4)) (.link 5 (.leaf 176) (.leaf 330))) (.leaf 4)) (.leaf 4))]]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.leaf 422) (.leaf 337)) (.leaf 35)) (.leaf 4)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 400) (.link 4 (.leaf 4) (.leaf 276))) (.leaf 35)) (.leaf 9)) (.leaf 4))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 28) (.leaf 27)) (.link 5 (.leaf 318) (.leaf 330))) (.leaf 4)) (.leaf 4))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 296) (.link 5 (.leaf 363) (.link 4 (.leaf 4) (.leaf 147)))) (.leaf 4)) (.leaf 4))]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 310) (.leaf 4)) (.link 5 (.leaf 89) (.leaf 381))) (.leaf 4)) (.leaf 4))]]]]]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 64) (.leaf 47)) (.leaf 419)) (.leaf 25)) (.leaf 4)),
  .fork [.route 95],.route 89],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.leaf 338) (.leaf 422)) (.leaf 35)) (.leaf 4)) (.leaf 4)),
  reserve1],reserve1],reserve1],reserve1,reserve1],.route 5,
  .route 5]

theorem pass8x8x8x8x4 : verify book 62 [8,8,8,8,4] 4 12 plan8x8x8x8x4 = true := by decide +kernel

def plan8x8x8x8x3 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 415) (.link 4 (.leaf 21) (.leaf 92))) (.leaf 25)) (.leaf 4))],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.leaf 154) (.leaf 422)) (.leaf 35)) (.leaf 4)) (.leaf 4)),
  .route 95],reserve1],reserve1,reserve1],reserve1,reserve1],reserve1,
  .route 5]

theorem pass8x8x8x8x3 : verify book 62 [8,8,8,8,3] 3 13 plan8x8x8x8x3 = true := by decide +kernel

def plan8x8x8x8x2 : Plan :=
  reserve1

theorem pass8x8x8x8x2 : verify book 62 [8,8,8,8,2] 2 14 plan8x8x8x8x2 = true := by decide +kernel

def plan8x8x8x8x1 : Plan :=
  reserve1

theorem pass8x8x8x8x1 : verify book 62 [8,8,8,8,1] 1 15 plan8x8x8x8x1 = true := by decide +kernel

def plan8x8x8x8 : Plan :=
  .fork [plan8x8x8x8x8,plan8x8x8x8x7,plan8x8x8x8x6,plan8x8x8x8x5,plan8x8x8x8x4,plan8x8x8x8x3,plan8x8x8x8x2,plan8x8x8x8x1]

theorem pass8x8x8x8 : verify book 63 [8,8,8,8] 8 16 plan8x8x8x8 = true := by
  refine verify_fork (by decide) ?_
  refine branches_step ?_ ?_
  · exact pass8x8x8x8x8
  refine branches_step ?_ ?_
  · exact pass8x8x8x8x7
  refine branches_step ?_ ?_
  · exact pass8x8x8x8x6
  refine branches_step ?_ ?_
  · exact pass8x8x8x8x5
  refine branches_step ?_ ?_
  · exact pass8x8x8x8x4
  refine branches_step ?_ ?_
  · exact pass8x8x8x8x3
  refine branches_step ?_ ?_
  · exact pass8x8x8x8x2
  refine branches_step ?_ ?_
  · exact pass8x8x8x8x1
  exact branches_done

def plan8x8x8x7x7 : Plan :=
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.link 5 (.leaf 371) (.leaf 178)) (.leaf 9)) (.leaf 9)) (.leaf 9)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 343) (.link 0 (.leaf 343) (.leaf 402))) (.leaf 9)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 151) (.link 4 (.leaf 47) (.leaf 147))) (.leaf 9)) (.leaf 9)) (.leaf 1))]]],
  .fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 333) (.link 5 (.leaf 382) (.leaf 382))) (.leaf 6)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 393) (.link 4 (.leaf 27) (.leaf 147))) (.leaf 9)) (.leaf 6)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 394) (.link 4 (.leaf 27) (.leaf 147))) (.leaf 9)) (.leaf 6)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.link 5 (.leaf 371) (.leaf 47)) (.leaf 337)) (.leaf 9)) (.leaf 6)) (.leaf 1))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 145) (.leaf 9)) (.link 5 (.leaf 151) (.leaf 92))) (.leaf 6)) (.leaf 1))]]]],
  .fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 158) (.link 5 (.leaf 382) (.leaf 176))) (.leaf 6)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 338) (.link 6 (.leaf 27) (.link 5 (.leaf 9) (.leaf 178)))) (.leaf 6)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.link 5 (.leaf 371) (.leaf 27)) (.leaf 372)) (.leaf 9)) (.leaf 6)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 297) (.link 5 (.leaf 47) (.leaf 178))) (.leaf 9)) (.leaf 6)) (.leaf 1))]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 395) (.link 4 (.leaf 27) (.leaf 147))) (.leaf 9)) (.leaf 6)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 262) (.leaf 324)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 6)) (.leaf 1))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 145) (.leaf 6)) (.link 5 (.leaf 151) (.leaf 276))) (.leaf 6)) (.leaf 1))]]]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 378) (.link 4 (.leaf 359) (.leaf 359))) (.leaf 6)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 158) (.link 5 (.leaf 382) (.leaf 177))) (.leaf 6)) (.leaf 1))]],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 265) (.leaf 359)) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 6)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 367) (.leaf 409)) (.leaf 118)) (.leaf 6)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 401) (.link 5 (.leaf 268) (.leaf 176))) (.leaf 6)) (.leaf 1))]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 265) (.leaf 6)) (.link 5 (.leaf 415) (.leaf 9))) (.leaf 6)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 265) (.leaf 6)) (.link 5 (.leaf 416) (.leaf 9))) (.leaf 6)) (.leaf 1))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 76) (.leaf 16)) (.link 4 (.leaf 318) (.leaf 276))) (.leaf 6)) (.leaf 1))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 265) (.leaf 6)) (.link 5 (.leaf 337) (.leaf 330))) (.leaf 6)) (.leaf 1))]]]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 368) (.leaf 409)) (.leaf 118)) (.leaf 6)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 311) (.leaf 118)) (.leaf 419)) (.leaf 6)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 359) (.leaf 67)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 6)) (.leaf 1))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 76) (.leaf 16)) (.link 4 (.leaf 319) (.leaf 276))) (.leaf 6)) (.leaf 1))]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 401) (.link 5 (.leaf 268) (.leaf 177))) (.leaf 6)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 268) (.leaf 276)) (.link 4 (.leaf 32) (.leaf 84))) (.leaf 6)) (.leaf 1))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 76) (.leaf 6)) (.link 5 (.leaf 371) (.leaf 330))) (.leaf 6)) (.leaf 1))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 318) (.leaf 361)) (.link 5 (.leaf 6) (.leaf 122))) (.leaf 6)) (.leaf 1))]]]]]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 401) (.leaf 92)) (.link 3 (.leaf 6) (.leaf 67))) (.leaf 6)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 88) (.leaf 276)) (.link 5 (.leaf 59) (.leaf 101))) (.leaf 6)) (.leaf 1))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 359) (.leaf 322)) (.link 5 (.leaf 6) (.leaf 122))) (.leaf 6)) (.leaf 1))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 331) (.leaf 363)) (.link 3 (.leaf 6) (.leaf 67))) (.leaf 6)) (.leaf 1))]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 289) (.leaf 381)) (.link 3 (.leaf 6) (.leaf 66))) (.leaf 6)) (.leaf 1))]]]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 113) (.link 0 (.leaf 128) (.leaf 399))) (.leaf 94)) (.leaf 1))]]]]]]]]]]

theorem pass8x8x8x7x7 : verify book 62 [8,8,8,7,7] 7 10 plan8x8x8x7x7 = true := by decide +kernel

def plan8x8x8x7x6 : Plan :=
  .fork [.fork [.unit (.link 0 (.link 9 (.link 9 (.link 5 (.leaf 173) (.leaf 178)) (.link 4 (.leaf 9) (.leaf 16))) (.leaf 4)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 9 (.link 6 (.leaf 371) (.link 6 (.leaf 9) (.leaf 184))) (.leaf 27)) (.leaf 4)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 9 (.link 5 (.leaf 371) (.leaf 174)) (.link 4 (.leaf 9) (.leaf 32))) (.leaf 4)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 358) (.leaf 16)) (.link 5 (.leaf 191) (.leaf 9))) (.leaf 4)) (.leaf 1))]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 333) (.link 5 (.leaf 409) (.leaf 324))) (.leaf 4)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 367) (.leaf 396)) (.leaf 345)) (.leaf 9)) (.leaf 1))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 343) (.link 0 (.link 3 (.leaf 9) (.leaf 9)) (.link 4 (.leaf 4) (.leaf 276)))) (.leaf 9)) (.leaf 1))]]]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 9 (.link 5 (.leaf 173) (.leaf 178)) (.link 4 (.leaf 6) (.leaf 32))) (.leaf 4)) (.leaf 1))],
  .route 6,.route 6,.route 6,.route 6],.fork [.fork [.route 90,
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.leaf 338) (.link 6 (.leaf 47) (.leaf 402))) (.leaf 6)) (.leaf 4)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.link 5 (.leaf 338) (.leaf 178)) (.leaf 92)) (.leaf 6)) (.leaf 4)) (.leaf 1))]]],
  .route 6,.route 6,.route 6],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.leaf 409) (.link 4 (.leaf 47) (.leaf 94))) (.leaf 6)) (.leaf 4)) (.leaf 1)),
  .route 90],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 9 (.link 5 (.leaf 311) (.leaf 177)) (.link 4 (.leaf 6) (.leaf 92))) (.leaf 4)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 162) (.leaf 6)) (.link 4 (.leaf 319) (.leaf 276))) (.leaf 4)) (.leaf 1))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 88) (.leaf 6)) (.link 5 (.leaf 378) (.leaf 322))) (.leaf 4)) (.leaf 1))]]]]],
  .route 6,.route 6],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 48) (.leaf 92)) (.link 4 (.leaf 80) (.leaf 276))) (.leaf 6)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.leaf 180) (.leaf 322)) (.link 3 (.leaf 6) (.leaf 69))) (.leaf 4)) (.leaf 1))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 365) (.leaf 361)) (.link 4 (.leaf 6) (.leaf 84))) (.leaf 4)) (.leaf 1))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 325) (.leaf 381)) (.link 4 (.leaf 6) (.leaf 84))) (.leaf 4)) (.leaf 1))]]]]]]],
  .route 6],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 113) (.leaf 6)) (.link 4 (.leaf 66) (.leaf 404))) (.leaf 4)) (.leaf 1))]]]]]]]]]]]

theorem pass8x8x8x7x6 : verify book 62 [8,8,8,7,6] 6 11 plan8x8x8x7x6 = true := by decide +kernel

def plan8x8x8x7x5 : Plan :=
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 190) (.leaf 282)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 4)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 3 (.leaf 263) (.leaf 47)) (.link 6 (.leaf 181) (.leaf 16))) (.leaf 4)) (.leaf 1))]],
  .fork [.route 91,
  .fork [.unit (.link 0 (.link 9 (.link 9 (.link 6 (.leaf 154) (.link 6 (.leaf 47) (.leaf 184))) (.leaf 9)) (.leaf 4)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 9 (.link 5 (.leaf 383) (.leaf 382)) (.link 4 (.leaf 9) (.leaf 16))) (.leaf 4)) (.leaf 1))]]],
  .fork [.fork [.route 91],
  .fork [.unit (.link 0 (.link 9 (.link 9 (.leaf 89) (.link 5 (.leaf 367) (.leaf 415))) (.leaf 4)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 9 (.leaf 89) (.link 5 (.leaf 367) (.leaf 416))) (.leaf 4)) (.leaf 1))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 9 (.link 5 (.leaf 77) (.leaf 176)) (.link 4 (.leaf 9) (.leaf 276))) (.leaf 4)) (.leaf 1))]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.link 0 (.leaf 400) (.leaf 9)) (.leaf 4)) (.link 4 (.leaf 9) (.leaf 92))) (.leaf 4)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 9 (.link 6 (.link 5 (.leaf 154) (.leaf 147)) (.leaf 276)) (.leaf 9)) (.leaf 4)) (.leaf 1))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 86) (.leaf 9)) (.link 5 (.leaf 358) (.leaf 330))) (.leaf 4)) (.leaf 1))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 9 (.leaf 119) (.link 6 (.leaf 363) (.link 4 (.leaf 9) (.leaf 147)))) (.leaf 4)) (.leaf 1))]]]]]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 55) (.leaf 405)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 4)) (.leaf 1)),
  .fork [.route 96],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 52) (.link 5 (.leaf 382) (.leaf 415))) (.leaf 4)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.link 5 (.leaf 154) (.leaf 178)) (.leaf 92)) (.leaf 6)) (.leaf 4)) (.leaf 1))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 298) (.link 5 (.leaf 276) (.link 5 (.leaf 4) (.leaf 178)))) (.leaf 6)) (.leaf 1))]]]],
  .route 6,.route 6,.route 6],.route 5,.route 5,
  .route 5]

theorem pass8x8x8x7x5 : verify book 62 [8,8,8,7,5] 5 12 plan8x8x8x7x5 = true := by decide +kernel

def plan8x8x8x7x4 : Plan :=
  .route 4

theorem pass8x8x8x7x4 : verify book 62 [8,8,8,7,4] 4 13 plan8x8x8x7x4 = true := by decide +kernel

def plan8x8x8x7x3 : Plan :=
  .route 4

theorem pass8x8x8x7x3 : verify book 62 [8,8,8,7,3] 3 14 plan8x8x8x7x3 = true := by decide +kernel

def plan8x8x8x7x2 : Plan :=
  .route 4

theorem pass8x8x8x7x2 : verify book 62 [8,8,8,7,2] 2 15 plan8x8x8x7x2 = true := by decide +kernel

def plan8x8x8x7x1 : Plan :=
  .route 4

theorem pass8x8x8x7x1 : verify book 62 [8,8,8,7,1] 1 16 plan8x8x8x7x1 = true := by decide +kernel

def plan8x8x8x7 : Plan :=
  .fork [plan8x8x8x7x7,plan8x8x8x7x6,plan8x8x8x7x5,plan8x8x8x7x4,plan8x8x8x7x3,plan8x8x8x7x2,plan8x8x8x7x1]

theorem pass8x8x8x7 : verify book 63 [8,8,8,7] 7 17 plan8x8x8x7 = true := by
  refine verify_fork (by decide) ?_
  refine branches_step ?_ ?_
  · exact pass8x8x8x7x7
  refine branches_step ?_ ?_
  · exact pass8x8x8x7x6
  refine branches_step ?_ ?_
  · exact pass8x8x8x7x5
  refine branches_step ?_ ?_
  · exact pass8x8x8x7x4
  refine branches_step ?_ ?_
  · exact pass8x8x8x7x3
  refine branches_step ?_ ?_
  · exact pass8x8x8x7x2
  refine branches_step ?_ ?_
  · exact pass8x8x8x7x1
  exact branches_done

def plan8x8x8x6 : Plan :=
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.leaf 90) (.link 7 (.leaf 185) (.link 6 (.leaf 16) (.leaf 185)))) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 358) (.leaf 16)) (.leaf 185)) (.leaf 27)) (.leaf 1)) (.leaf 1))],
  .route 7,.route 7,.route 7,.route 7],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 359) (.leaf 16)) (.leaf 185)) (.leaf 27)) (.leaf 1)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 334) (.link 5 (.leaf 382) (.leaf 382))) (.leaf 6)) (.leaf 1))]],
  .fork [.route 92,
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 319) (.leaf 47)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 9)) (.leaf 1)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 319) (.leaf 92)) (.leaf 185)) (.leaf 9)) (.leaf 1)) (.leaf 1))]]],
  .route 7,.route 7,.route 7],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 405) (.leaf 118)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 1)) (.leaf 1)),
  .fork [.route 97],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 199) (.link 5 (.leaf 382) (.leaf 118))) (.leaf 1)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.leaf 338) (.link 4 (.leaf 325) (.leaf 92))) (.leaf 27)) (.leaf 1)) (.leaf 1))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 305) (.leaf 6)) (.link 5 (.leaf 176) (.leaf 276))) (.leaf 1)) (.leaf 1))]]]],
  .fork [.fork [.route 97,.route 92],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 319) (.leaf 47)) (.link 4 (.leaf 6) (.leaf 92))) (.leaf 9)) (.leaf 1)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.leaf 338) (.link 4 (.leaf 359) (.leaf 276))) (.leaf 9)) (.leaf 1)) (.leaf 1))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 268) (.leaf 322)) (.leaf 185)) (.leaf 6)) (.leaf 1)) (.leaf 1))]]]]],
  .route 7,.route 7],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 199) (.link 5 (.leaf 177) (.leaf 94))) (.leaf 1)) (.leaf 1)),
  .fork [.route 97],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 365) (.leaf 80)) (.link 4 (.leaf 32) (.leaf 276))) (.leaf 1)) (.leaf 1))]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 7 (.leaf 338) (.link 4 (.leaf 92) (.leaf 101))) (.leaf 92)) (.leaf 1)) (.leaf 1)),
  reserve1],reserve1],reserve1],reserve1,.route 7],reserve1,reserve1],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 326) (.leaf 32)) (.leaf 185)) (.leaf 27)) (.leaf 1)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 382) (.link 7 (.leaf 47) (.link 4 (.leaf 32) (.leaf 282)))) (.leaf 1)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 173) (.leaf 282)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 1)) (.leaf 1))]]],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 326) (.leaf 32)) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 27)) (.leaf 1)) (.leaf 1)),
  .fork [.route 99],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 119) (.link 8 (.leaf 185) (.leaf 419))) (.leaf 1)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 172) (.leaf 9)) (.leaf 185)) (.leaf 27)) (.leaf 1)) (.leaf 1))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 367) (.link 5 (.leaf 276) (.link 5 (.leaf 4) (.leaf 178)))) (.leaf 1)) (.leaf 1))]]]],
  .route 7,.route 7,.route 7],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 359) (.leaf 32)) (.link 3 (.leaf 4) (.leaf 47))) (.leaf 27)) (.leaf 1)) (.leaf 1))],
  .fork [.route 102,
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.leaf 154) (.link 4 (.leaf 325) (.leaf 92))) (.leaf 27)) (.leaf 1)) (.leaf 1))]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 298) (.link 8 (.link 4 (.leaf 325) (.leaf 92)) (.leaf 47))) (.leaf 1)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 64) (.link 6 (.leaf 276) (.link 5 (.leaf 27) (.leaf 178)))) (.leaf 1)) (.leaf 1))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 269) (.leaf 322)) (.leaf 185)) (.leaf 6)) (.leaf 1)) (.leaf 1))]]]]],
  .route 6,.route 6,.route 6],.fork [.fork [.fork [.fork [.route 102],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 423) (.link 4 (.leaf 27) (.leaf 80))) (.leaf 4)) (.leaf 1)) (.leaf 1)),
  .route 97],.route 90],.rank,.rank],.route 6,.route 6],.rank,.rank],.route 3,.route 3,.route 3,
  .route 3]

theorem pass8x8x8x6 : verify book 63 [8,8,8,6] 6 18 plan8x8x8x6 = true := by decide +kernel

def plan8x8x8x5 : Plan :=
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 120) (.leaf 405)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 1)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 327) (.leaf 32)) (.leaf 185)) (.leaf 27)) (.leaf 1)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 120) (.link 8 (.leaf 185) (.leaf 419))) (.leaf 1)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 360) (.leaf 16)) (.leaf 185)) (.leaf 27)) (.leaf 1)) (.leaf 1))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 7 (.link 4 (.leaf 103) (.leaf 16)) (.leaf 184)) (.leaf 276)) (.leaf 1)) (.leaf 1))]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 315) (.leaf 27)) (.link 4 (.leaf 9) (.leaf 32))) (.leaf 27)) (.leaf 1)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 3 (.leaf 254) (.leaf 27)) (.leaf 419)) (.leaf 9)) (.leaf 1)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 360) (.leaf 27)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 9)) (.leaf 1)) (.leaf 1))]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 3 (.leaf 71) (.leaf 47)) (.link 4 (.leaf 9) (.leaf 16))) (.leaf 92)) (.leaf 1)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 176) (.leaf 276)) (.link 4 (.leaf 32) (.leaf 232))) (.leaf 1)) (.leaf 1))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 90) (.leaf 322)) (.leaf 185)) (.leaf 9)) (.leaf 1)) (.leaf 1))]]]]],
  .route 7,.route 7,.route 7],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 4 (.link 0 (.leaf 359) (.leaf 47)) (.leaf 32)) (.link 3 (.leaf 1) (.leaf 47))) (.leaf 1)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.link 4 (.leaf 359) (.leaf 1)) (.leaf 416)) (.leaf 27)) (.leaf 1)) (.leaf 1))]],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 3 (.leaf 253) (.leaf 47)) (.leaf 419)) (.leaf 6)) (.leaf 1)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 325) (.leaf 92)) (.link 3 (.leaf 1) (.leaf 47))) (.leaf 27)) (.leaf 1)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 259) (.leaf 276)) (.leaf 372)) (.leaf 27)) (.leaf 1)) (.leaf 1))]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 7 (.leaf 338) (.link 4 (.leaf 103) (.leaf 92))) (.leaf 92)) (.leaf 1)) (.leaf 1)),
  .rank],.rank],.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 297) (.link 8 (.link 4 (.leaf 327) (.leaf 92)) (.leaf 47))) (.leaf 1)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 360) (.leaf 92)) (.leaf 372)) (.leaf 9)) (.leaf 1)) (.leaf 1)),
  .rank],.route 92],.rank,.rank],.route 7,.route 7],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 360) (.leaf 92)) (.leaf 47)) (.leaf 122)) (.leaf 1)) (.leaf 1)),
  .rank],.rank,.rank],.rank,.rank],.rank,.route 7],.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 199) (.link 5 (.leaf 270) (.link 3 (.leaf 4) (.leaf 47)))) (.leaf 1)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.leaf 154) (.link 4 (.leaf 327) (.leaf 92))) (.leaf 27)) (.leaf 1)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 17) (.leaf 405)) (.link 4 (.leaf 32) (.leaf 276))) (.leaf 1)) (.leaf 1))]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 298) (.link 8 (.link 4 (.leaf 327) (.leaf 92)) (.leaf 47))) (.leaf 1)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 82) (.leaf 27)) (.leaf 423)) (.leaf 4)) (.leaf 1)) (.leaf 1)),
  .rank],.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 360) (.leaf 92)) (.leaf 47)) (.leaf 123)) (.leaf 1)) (.leaf 1)),
  .rank],.rank,.rank],.rank,.rank],.route 7,.route 7],.route 25,.route 25,.route 25],.route 3,.route 3,
  .route 3]

theorem pass8x8x8x5 : verify book 63 [8,8,8,5] 5 19 plan8x8x8x5 = true := by decide +kernel

def plan8x8x8x4 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 334) (.link 5 (.leaf 315) (.leaf 415))) (.leaf 1)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 327) (.leaf 92)) (.link 3 (.leaf 1) (.leaf 47))) (.leaf 27)) (.leaf 1)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 5 (.leaf 364) (.link 3 (.leaf 1) (.leaf 27))) (.leaf 418)) (.leaf 1)) (.leaf 1)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 7 (.link 4 (.leaf 103) (.leaf 92)) (.link 3 (.leaf 1) (.leaf 47))) (.leaf 92)) (.leaf 1)) (.leaf 1)),
  .rank],.rank,.rank],.rank,.rank],.route 30,.route 7,.route 7],.rank,.rank,.rank],.rank,.route 3,
  .route 3]

theorem pass8x8x8x4 : verify book 63 [8,8,8,4] 4 20 plan8x8x8x4 = true := by decide +kernel

def plan8x8x8x3 : Plan :=
  .route 21

theorem pass8x8x8x3 : verify book 63 [8,8,8,3] 3 21 plan8x8x8x3 = true := by decide +kernel

def plan8x8x8x2 : Plan :=
  .route 21

theorem pass8x8x8x2 : verify book 63 [8,8,8,2] 2 22 plan8x8x8x2 = true := by decide +kernel

def plan8x8x8x1 : Plan :=
  .route 21

theorem pass8x8x8x1 : verify book 63 [8,8,8,1] 1 23 plan8x8x8x1 = true := by decide +kernel

def plan8x8x8 : Plan :=
  .fork [plan8x8x8x8,plan8x8x8x7,plan8x8x8x6,plan8x8x8x5,plan8x8x8x4,plan8x8x8x3,plan8x8x8x2,plan8x8x8x1]

theorem pass8x8x8 : verify book 64 [8,8,8] 8 24 plan8x8x8 = true := by
  refine verify_fork (by decide) ?_
  refine branches_step ?_ ?_
  · exact pass8x8x8x8
  refine branches_step ?_ ?_
  · exact pass8x8x8x7
  refine branches_step ?_ ?_
  · exact pass8x8x8x6
  refine branches_step ?_ ?_
  · exact pass8x8x8x5
  refine branches_step ?_ ?_
  · exact pass8x8x8x4
  refine branches_step ?_ ?_
  · exact pass8x8x8x3
  refine branches_step ?_ ?_
  · exact pass8x8x8x2
  refine branches_step ?_ ?_
  · exact pass8x8x8x1
  exact branches_done

def plan8x8x7x7x7 : Plan :=
  .fork [.fork [.unit (.link 0 (.link 0 (.link 5 (.leaf 36) (.link 0 (.leaf 385) (.leaf 176))) (.leaf 9)) (.leaf 9)),
  .fork [.unit (.link 0 (.link 0 (.link 5 (.leaf 36) (.link 0 (.leaf 387) (.leaf 176))) (.leaf 9)) (.leaf 9))],
  .fork [.unit (.link 0 (.link 0 (.link 5 (.leaf 34) (.link 0 (.leaf 387) (.leaf 387))) (.leaf 9)) (.leaf 9)),
  .fork [.unit (.link 0 (.link 0 (.link 5 (.leaf 138) (.link 0 (.leaf 151) (.leaf 371))) (.leaf 9)) (.leaf 9))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 343) (.link 4 (.leaf 143) (.leaf 147))) (.leaf 9)) (.leaf 9))]]]],
  .fork [.unit (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 45) (.leaf 176)) (.leaf 185)) (.leaf 9)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 45) (.leaf 176)) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 9)) (.leaf 6))],
  .fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 394) (.link 4 (.leaf 91) (.leaf 358))) (.leaf 9)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 36) (.link 5 (.leaf 382) (.leaf 400))) (.leaf 9)) (.leaf 6))]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 34) (.link 5 (.leaf 387) (.leaf 400))) (.leaf 9)) (.leaf 6))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 343) (.link 4 (.leaf 321) (.leaf 358))) (.leaf 9)) (.leaf 6))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 145) (.leaf 9)) (.link 4 (.leaf 22) (.leaf 276))) (.leaf 9)) (.leaf 6))]]]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.leaf 12) (.link 7 (.link 5 (.leaf 176) (.leaf 27)) (.leaf 185))) (.leaf 6))],
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 53) (.leaf 358)) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 6)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 56) (.link 5 (.leaf 382) (.leaf 400))) (.leaf 6)) (.leaf 6))]],
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 91) (.leaf 324)) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 6)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 394) (.link 4 (.leaf 134) (.leaf 358))) (.leaf 6)) (.leaf 6))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 150) (.link 4 (.leaf 358) (.leaf 358))) (.leaf 6)) (.leaf 6))]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 34) (.link 5 (.leaf 297) (.leaf 415))) (.leaf 9)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 30) (.leaf 32)) (.link 4 (.leaf 92) (.leaf 324))) (.leaf 6)) (.leaf 6))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 145) (.leaf 9)) (.link 4 (.leaf 51) (.leaf 276))) (.leaf 6)) (.leaf 6))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 145) (.leaf 9)) (.link 4 (.leaf 24) (.leaf 322))) (.leaf 6)) (.leaf 6))]]]]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 53) (.leaf 359)) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 6)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 393) (.link 4 (.leaf 134) (.leaf 359))) (.leaf 6)) (.leaf 6))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 331) (.leaf 150)) (.leaf 185)) (.leaf 6)) (.leaf 6))]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 394) (.link 4 (.leaf 134) (.leaf 359))) (.leaf 6)) (.leaf 6))],
  .fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 395) (.link 4 (.leaf 134) (.leaf 358))) (.leaf 6)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 150) (.link 4 (.leaf 358) (.leaf 359))) (.leaf 6)) (.leaf 6))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 51) (.leaf 16)) (.link 4 (.leaf 279) (.leaf 276))) (.leaf 6)) (.leaf 6))]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 150) (.leaf 400)) (.leaf 301)) (.leaf 6)) (.leaf 6))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 30) (.leaf 32)) (.link 4 (.leaf 279) (.leaf 276))) (.leaf 6)) (.leaf 6))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 268) (.leaf 16)) (.link 4 (.leaf 24) (.leaf 322))) (.leaf 6)) (.leaf 6))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 145) (.leaf 6)) (.link 4 (.leaf 24) (.leaf 361))) (.leaf 6)) (.leaf 6))]]]]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 395) (.link 4 (.leaf 134) (.leaf 359))) (.leaf 6)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 150) (.link 4 (.leaf 359) (.leaf 359))) (.leaf 6)) (.leaf 6))]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 88) (.leaf 16)) (.link 4 (.leaf 146) (.leaf 47))) (.leaf 6)) (.leaf 6))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 88) (.leaf 16)) (.link 4 (.leaf 91) (.leaf 276))) (.leaf 6)) (.leaf 6))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 393) (.link 4 (.leaf 314) (.leaf 322))) (.leaf 6)) (.leaf 6))]]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 146) (.leaf 6)) (.link 4 (.leaf 271) (.leaf 92))) (.leaf 6)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 177) (.leaf 276)) (.link 3 (.leaf 6) (.leaf 13))) (.leaf 9)) (.leaf 6))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 394) (.link 4 (.leaf 314) (.leaf 322))) (.leaf 6)) (.leaf 6))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 30) (.leaf 16)) (.link 4 (.leaf 98) (.leaf 361))) (.leaf 6)) (.leaf 6))]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 336) (.leaf 381)) (.leaf 301)) (.leaf 9)) (.leaf 6))]]]]]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 18) (.leaf 84)) (.link 4 (.leaf 92) (.leaf 276))) (.leaf 6)) (.leaf 6))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 395) (.link 4 (.leaf 314) (.leaf 322))) (.leaf 6)) (.leaf 6))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 15) (.leaf 32)) (.link 4 (.leaf 98) (.leaf 361))) (.leaf 6)) (.leaf 6))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 338) (.leaf 381)) (.leaf 118)) (.leaf 14)) (.leaf 6))]]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 342) (.link 4 (.leaf 80) (.leaf 399))) (.leaf 9)) (.leaf 6))]]]]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 336) (.leaf 407)) (.leaf 128)) (.leaf 6)) (.leaf 6))]]]]]]]]]]]

theorem pass8x8x7x7x7 : verify book 62 [8,8,7,7,7] 7 11 plan8x8x7x7x7 = true := by decide +kernel

def plan8x8x7x7x6 : Plan :=
  .fork [.fork [.unit (.link 0 (.link 9 (.leaf 56) (.link 8 (.link 6 (.leaf 393) (.leaf 16)) (.leaf 184))) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 116) (.link 5 (.leaf 378) (.leaf 178))) (.leaf 9)) (.leaf 4))],
  .fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 116) (.link 5 (.leaf 387) (.leaf 382))) (.leaf 9)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 53) (.link 5 (.leaf 385) (.leaf 400))) (.leaf 9)) (.leaf 4))]],
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 91) (.leaf 394)) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 9)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 53) (.link 5 (.leaf 387) (.leaf 400))) (.leaf 9)) (.leaf 4))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 335) (.link 5 (.leaf 378) (.leaf 147))) (.leaf 9)) (.leaf 4))]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 36) (.link 5 (.leaf 415) (.leaf 324))) (.leaf 9)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 36) (.link 5 (.leaf 416) (.leaf 324))) (.leaf 9)) (.leaf 4))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 53) (.leaf 9)) (.link 5 (.leaf 151) (.leaf 276))) (.leaf 9)) (.leaf 4))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.link 4 (.leaf 36) (.leaf 9)) (.leaf 322)) (.leaf 345)) (.leaf 9)) (.leaf 4))]]]]]],
  .fork [.fork [.route 8,.route 8],.fork [.route 8,.route 8,.route 8],.fork [.fork [.route 93],.route 8,
  .route 8],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 153) (.link 4 (.leaf 47) (.leaf 147))) (.leaf 9)) (.leaf 6)) (.leaf 4))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 7 (.link 3 (.leaf 22) (.leaf 27)) (.leaf 147)) (.leaf 276)) (.leaf 6)) (.leaf 4))]]],
  .route 8],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 34) (.leaf 145)) (.link 5 (.leaf 9) (.leaf 363))) (.leaf 6)) (.leaf 4))]]]]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 170) (.link 4 (.leaf 27) (.leaf 96))) (.leaf 27)) (.leaf 6)) (.leaf 4)),
  .route 8,.route 8,.route 8],.fork [.fork [.route 98,.route 93],.route 8,.route 8],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 401) (.link 5 (.leaf 150) (.leaf 318))) (.leaf 6)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 7 (.link 3 (.leaf 22) (.leaf 47)) (.leaf 281)) (.leaf 276)) (.leaf 6)) (.leaf 4))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.link 3 (.leaf 26) (.leaf 27)) (.leaf 330)) (.leaf 301)) (.leaf 6)) (.leaf 4))]]]],
  .route 8],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 6 (.link 3 (.leaf 26) (.leaf 9)) (.leaf 293)) (.leaf 381)) (.leaf 6)) (.leaf 4))]]]]]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 113) (.link 0 (.leaf 134) (.link 3 (.leaf 47) (.leaf 47)))) (.leaf 6)) (.leaf 4)),
  .fork [.route 98],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 368) (.link 5 (.leaf 368) (.leaf 276))) (.leaf 13)) (.leaf 4))]]],
  .route 8,.route 8],reserve1,reserve1],reserve1,
  reserve1]

theorem pass8x8x7x7x6 : verify book 62 [8,8,7,7,6] 6 12 plan8x8x7x7x6 = true := by decide +kernel

def plan8x8x7x7x5 : Plan :=
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 79) (.leaf 382)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 4)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 133) (.leaf 382)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 4)) (.leaf 4))],
  .fork [.fork [.unit (.link 0 (.link 9 (.leaf 8) (.link 8 (.link 6 (.leaf 393) (.leaf 92)) (.leaf 185))) (.leaf 4))]]],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 36) (.leaf 405)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 4)) (.leaf 4)),
  .fork [.route 100],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 24) (.link 5 (.leaf 385) (.leaf 415))) (.leaf 4)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 24) (.link 5 (.leaf 385) (.leaf 416))) (.leaf 4)) (.leaf 4))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.leaf 8) (.link 8 (.leaf 367) (.link 5 (.leaf 382) (.leaf 276)))) (.leaf 4))]]]],
  .fork [.fork [.route 100,
  .fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 24) (.link 5 (.leaf 387) (.leaf 416))) (.leaf 4)) (.leaf 4))]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 137) (.leaf 358)) (.link 4 (.leaf 9) (.leaf 92))) (.leaf 4)) (.leaf 4))],
  .fork [.fork [.unit (.link 0 (.link 9 (.leaf 8) (.link 8 (.link 5 (.leaf 151) (.leaf 276)) (.link 4 (.leaf 16) (.leaf 27)))) (.leaf 4))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 53) (.leaf 9)) (.link 5 (.leaf 358) (.leaf 330))) (.leaf 4)) (.leaf 4))]]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 36) (.link 6 (.leaf 422) (.leaf 337))) (.leaf 4)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 137) (.leaf 318)) (.link 4 (.leaf 9) (.leaf 276))) (.leaf 4)) (.leaf 4))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 91) (.leaf 9)) (.link 5 (.leaf 318) (.leaf 330))) (.leaf 4)) (.leaf 4))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 53) (.leaf 9)) (.link 5 (.leaf 318) (.leaf 363))) (.leaf 4)) (.leaf 4))]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 3 (.leaf 22) (.leaf 9)) (.link 5 (.leaf 89) (.leaf 381))) (.leaf 9)) (.leaf 4))]]]]]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 91) (.leaf 6)) (.link 5 (.leaf 409) (.leaf 32))) (.leaf 4)) (.leaf 4))],
  .route 8,.route 8,.route 8],.fork [.fork [.route 103,.fork [.route 100],.route 93],.route 8,.route 8],.rank,
  .rank],.route 5,.route 5,
  .route 5]

theorem pass8x8x7x7x5 : verify book 62 [8,8,7,7,5] 5 13 plan8x8x7x7x5 = true := by decide +kernel

def plan8x8x7x7x4 : Plan :=
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 326) (.leaf 415)) (.leaf 27)) (.leaf 10)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 159) (.link 3 (.leaf 27) (.leaf 27))) (.leaf 92)) (.leaf 10)) (.leaf 4))]],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 269) (.leaf 47)) (.link 5 (.leaf 135) (.leaf 59))) (.leaf 4)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 269) (.leaf 27)) (.link 5 (.leaf 321) (.leaf 59))) (.leaf 4)) (.leaf 4))],
  .fork [.fork [.unit (.link 0 (.link 9 (.leaf 8) (.link 8 (.link 5 (.leaf 296) (.leaf 32)) (.link 4 (.leaf 27) (.leaf 276)))) (.leaf 4))]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 51) (.leaf 263)) (.leaf 423)) (.leaf 4)) (.leaf 4)),
  .rank],.rank],.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 114) (.link 5 (.leaf 335) (.leaf 415))) (.leaf 4)) (.leaf 4))],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 36) (.link 6 (.leaf 154) (.leaf 422))) (.leaf 4)) (.leaf 4)),
  .route 100],.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.leaf 422) (.link 3 (.leaf 4) (.leaf 47))) (.leaf 14)) (.leaf 4)) (.leaf 4)),
  .route 103],.rank,.route 89],.route 8,.route 8],.rank,.rank],.route 5,
  .route 5]

theorem pass8x8x7x7x4 : verify book 62 [8,8,7,7,4] 4 14 plan8x8x7x7x4 = true := by decide +kernel

def plan8x8x7x7x3 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.link 0 (.leaf 144) (.leaf 4)) (.leaf 4)) (.leaf 423)) (.leaf 4)) (.leaf 4)),
  .rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank],.rank,
  .route 5]

theorem pass8x8x7x7x3 : verify book 62 [8,8,7,7,3] 3 15 plan8x8x7x7x3 = true := by decide +kernel

def plan8x8x7x7x2 : Plan :=
  .rank

theorem pass8x8x7x7x2 : verify book 62 [8,8,7,7,2] 2 16 plan8x8x7x7x2 = true := by decide +kernel

def plan8x8x7x7x1 : Plan :=
  .rank

theorem pass8x8x7x7x1 : verify book 62 [8,8,7,7,1] 1 17 plan8x8x7x7x1 = true := by decide +kernel

def plan8x8x7x7 : Plan :=
  .fork [plan8x8x7x7x7,plan8x8x7x7x6,plan8x8x7x7x5,plan8x8x7x7x4,plan8x8x7x7x3,plan8x8x7x7x2,plan8x8x7x7x1]

theorem pass8x8x7x7 : verify book 63 [8,8,7,7] 7 18 plan8x8x7x7 = true := by
  refine verify_fork (by decide) ?_
  refine branches_step ?_ ?_
  · exact pass8x8x7x7x7
  refine branches_step ?_ ?_
  · exact pass8x8x7x7x6
  refine branches_step ?_ ?_
  · exact pass8x8x7x7x5
  refine branches_step ?_ ?_
  · exact pass8x8x7x7x4
  refine branches_step ?_ ?_
  · exact pass8x8x7x7x3
  refine branches_step ?_ ?_
  · exact pass8x8x7x7x2
  refine branches_step ?_ ?_
  · exact pass8x8x7x7x1
  exact branches_done

def plan8x8x7x6 : Plan :=
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 62) (.link 0 (.leaf 382) (.leaf 185))) (.leaf 27)) (.leaf 1))],
  .fork [.route 9,.route 9],.fork [.route 9,.route 9,.route 9],.fork [.fork [.route 94],.route 9,.route 9],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 153) (.link 4 (.leaf 47) (.leaf 147))) (.leaf 9)) (.leaf 9)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 7 (.link 3 (.leaf 22) (.leaf 27)) (.leaf 147)) (.leaf 276)) (.leaf 9)) (.leaf 1))]]],
  .route 9],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.link 4 (.leaf 34) (.leaf 9)) (.leaf 361)) (.leaf 345)) (.leaf 9)) (.leaf 1))]]]]]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 91) (.leaf 32)) (.link 5 (.leaf 382) (.leaf 32))) (.leaf 6)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 382) (.link 5 (.leaf 56) (.leaf 409))) (.leaf 6)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 335) (.link 5 (.leaf 382) (.leaf 382))) (.leaf 6)) (.leaf 1))]]],
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 79) (.leaf 27)) (.link 5 (.leaf 387) (.leaf 32))) (.leaf 6)) (.leaf 1)),
  .route 9,.route 9,.route 9],.fork [.fork [.route 101,.route 94],.route 9,.route 9],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 145) (.leaf 9)) (.link 4 (.leaf 143) (.leaf 92))) (.leaf 6)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 7 (.link 3 (.leaf 22) (.leaf 47)) (.leaf 281)) (.leaf 276)) (.leaf 9)) (.leaf 1))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 36) (.link 6 (.leaf 322) (.link 4 (.leaf 27) (.leaf 147)))) (.leaf 6)) (.leaf 1))]]]],
  .route 9],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 145) (.leaf 9)) (.link 5 (.leaf 36) (.leaf 381))) (.leaf 6)) (.leaf 1))]]]]]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 133) (.leaf 359)) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 6)) (.leaf 1))],
  .fork [.route 104,
  .fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 56) (.link 5 (.leaf 359) (.leaf 416))) (.leaf 6)) (.leaf 1))]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 150) (.leaf 395)) (.leaf 185)) (.leaf 6)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 79) (.leaf 16)) (.link 4 (.leaf 319) (.leaf 276))) (.leaf 6)) (.leaf 1))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 49) (.leaf 6)) (.link 5 (.leaf 330) (.leaf 178))) (.leaf 6)) (.leaf 1))]]]]],
  .fork [.fork [.route 104,.fork [.route 101],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 87) (.leaf 32)) (.link 4 (.leaf 268) (.leaf 276))) (.leaf 6)) (.leaf 1))]]],
  .route 9,.route 9],.rank,.rank],.fork [.fork [.fork [.fork [.route 104],
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 146) (.leaf 6)) (.link 5 (.leaf 368) (.leaf 92))) (.leaf 6)) (.leaf 1)),
  .rank],.rank],.rank,.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 405) (.leaf 96)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 4)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 116) (.link 5 (.leaf 385) (.leaf 409))) (.leaf 4)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 53) (.link 5 (.leaf 382) (.leaf 415))) (.leaf 4)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 53) (.link 5 (.leaf 382) (.leaf 416))) (.leaf 4)) (.leaf 1))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.leaf 8) (.link 8 (.leaf 382) (.link 5 (.leaf 382) (.leaf 276)))) (.leaf 1))]]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 116) (.link 5 (.leaf 387) (.leaf 409))) (.leaf 4)) (.leaf 1))],
  .route 9,.route 9,.route 9],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 9 (.leaf 274) (.link 5 (.leaf 415) (.leaf 324))) (.leaf 4)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 9 (.leaf 274) (.link 5 (.leaf 416) (.leaf 324))) (.leaf 4)) (.leaf 1))],
  .route 94],.route 9,.route 9],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.leaf 409) (.link 4 (.leaf 47) (.leaf 96))) (.leaf 6)) (.leaf 4)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 9 (.link 6 (.link 4 (.leaf 18) (.leaf 27)) (.leaf 416)) (.leaf 27)) (.leaf 4)) (.leaf 1))]],
  .route 8,.route 8,.route 8],.route 6,.route 6,.route 6],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 9 (.leaf 336) (.link 6 (.leaf 422) (.leaf 47))) (.leaf 4)) (.leaf 1)),
  .route 104],.rank,.route 90],.route 8,.route 8],.route 6,.route 6],.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 9 (.link 6 (.link 4 (.leaf 274) (.leaf 4)) (.leaf 415)) (.leaf 27)) (.leaf 4)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 9 (.link 6 (.link 4 (.leaf 274) (.leaf 4)) (.leaf 416)) (.leaf 27)) (.leaf 4)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.leaf 8) (.link 0 (.link 4 (.leaf 32) (.leaf 276)) (.link 4 (.leaf 4) (.link 0 (.leaf 27) (.leaf 32))))) (.leaf 1))]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 9 (.leaf 272) (.link 5 (.leaf 328) (.leaf 415))) (.leaf 4)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 9 (.link 6 (.leaf 422) (.link 3 (.leaf 4) (.leaf 46))) (.leaf 27)) (.leaf 4)) (.leaf 1)),
  .rank],.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 9 (.leaf 26) (.link 6 (.leaf 422) (.link 3 (.leaf 4) (.leaf 47)))) (.leaf 4)) (.leaf 1)),
  .rank],.rank,.route 91],.route 9,.route 9],.rank,.rank],.route 26,.route 5,.route 5],.route 4,.route 4,
  .route 4]

theorem pass8x8x7x6 : verify book 63 [8,8,7,6] 6 19 plan8x8x7x6 = true := by decide +kernel

def plan8x8x7x5 : Plan :=
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 405) (.leaf 27)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 205)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 135) (.leaf 32)) (.leaf 402)) (.leaf 27)) (.leaf 1)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 56) (.link 8 (.leaf 402) (.leaf 419))) (.leaf 1)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 328) (.leaf 32)) (.leaf 185)) (.leaf 27)) (.leaf 1)) (.leaf 1))]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 133) (.leaf 382)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 1)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 378) (.link 6 (.leaf 276) (.leaf 402))) (.leaf 205)) (.leaf 1))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 56) (.link 8 (.leaf 184) (.link 4 (.leaf 16) (.leaf 322)))) (.leaf 1)) (.leaf 1))]]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 34) (.link 8 (.link 3 (.leaf 27) (.leaf 27)) (.leaf 419))) (.leaf 1)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 321) (.leaf 27)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 9)) (.leaf 1)) (.leaf 1))]],
  .route 9,.route 9,.route 9],.route 7,.route 7,.route 7],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 199) (.link 5 (.leaf 177) (.leaf 96))) (.leaf 1)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 7 (.link 4 (.leaf 135) (.leaf 27)) (.leaf 27)) (.link 4 (.leaf 6) (.leaf 92))) (.leaf 1)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 18) (.leaf 405)) (.link 4 (.leaf 32) (.leaf 276))) (.leaf 1)) (.leaf 1))]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.leaf 338) (.link 4 (.link 0 (.leaf 135) (.leaf 92)) (.leaf 47))) (.leaf 1)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.leaf 338) (.link 4 (.leaf 328) (.leaf 92))) (.leaf 27)) (.leaf 1)) (.leaf 1)),
  .rank],.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 321) (.leaf 47)) (.link 4 (.leaf 6) (.leaf 92))) (.leaf 9)) (.leaf 1)) (.leaf 1)),
  .rank],.rank,.route 92],.route 9,.route 9],.route 7,.route 7],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 423) (.link 6 (.leaf 150) (.leaf 128))) (.leaf 1)) (.leaf 1)),
  .rank,.route 104],.rank,.rank],.rank,.rank],.rank,.route 7],.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 199) (.link 5 (.leaf 134) (.link 3 (.leaf 4) (.leaf 47)))) (.leaf 1)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 135) (.leaf 92)) (.link 3 (.leaf 4) (.leaf 47))) (.leaf 27)) (.leaf 1)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.leaf 154) (.link 4 (.leaf 328) (.leaf 92))) (.leaf 27)) (.leaf 1)) (.leaf 1)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 298) (.link 8 (.link 4 (.leaf 328) (.leaf 92)) (.leaf 47))) (.leaf 1)) (.leaf 1)),
  .rank],.rank,.rank],.rank,.rank],.route 31,.route 7,.route 7],.rank,.rank,.rank],.route 3,.route 3,
  .route 3]

theorem pass8x8x7x5 : verify book 63 [8,8,7,5] 5 20 plan8x8x7x5 = true := by decide +kernel

def plan8x8x7x4 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 4 (.link 0 (.leaf 135) (.leaf 92)) (.leaf 47)) (.link 3 (.leaf 1) (.leaf 47))) (.leaf 1)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 328) (.leaf 92)) (.link 3 (.leaf 1) (.leaf 47))) (.leaf 27)) (.leaf 1)) (.leaf 1)),
  .rank],.rank,.rank],.route 37,.route 37,.route 37],.rank,.route 7,.route 7],.rank,.rank,.rank],.route 22,
  .route 3,
  .route 3]

theorem pass8x8x7x4 : verify book 63 [8,8,7,4] 4 21 plan8x8x7x4 = true := by decide +kernel

def plan8x8x7x3 : Plan :=
  .route 19

theorem pass8x8x7x3 : verify book 63 [8,8,7,3] 3 22 plan8x8x7x3 = true := by decide +kernel

def plan8x8x7x2 : Plan :=
  .route 19

theorem pass8x8x7x2 : verify book 63 [8,8,7,2] 2 23 plan8x8x7x2 = true := by decide +kernel

def plan8x8x7x1 : Plan :=
  .route 19

theorem pass8x8x7x1 : verify book 63 [8,8,7,1] 1 24 plan8x8x7x1 = true := by decide +kernel

def plan8x8x7 : Plan :=
  .fork [plan8x8x7x7,plan8x8x7x6,plan8x8x7x5,plan8x8x7x4,plan8x8x7x3,plan8x8x7x2,plan8x8x7x1]

theorem pass8x8x7 : verify book 64 [8,8,7] 7 25 plan8x8x7 = true := by
  refine verify_fork (by decide) ?_
  refine branches_step ?_ ?_
  · exact pass8x8x7x7
  refine branches_step ?_ ?_
  · exact pass8x8x7x6
  refine branches_step ?_ ?_
  · exact pass8x8x7x5
  refine branches_step ?_ ?_
  · exact pass8x8x7x4
  refine branches_step ?_ ?_
  · exact pass8x8x7x3
  refine branches_step ?_ ?_
  · exact pass8x8x7x2
  refine branches_step ?_ ?_
  · exact pass8x8x7x1
  exact branches_done

def plan8x8x6 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.route 10,.route 10],.fork [.route 10,.route 10,.route 10],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 405) (.leaf 27)) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 9)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 190) (.leaf 47)) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 27)) (.leaf 5))],
  .route 10,.route 10],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 198) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 9)) (.leaf 9)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 151) (.link 5 (.leaf 416) (.leaf 27))) (.leaf 9)) (.leaf 5))]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 367) (.leaf 400)) (.leaf 92)) (.leaf 9)) (.leaf 5))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 358) (.link 5 (.leaf 151) (.leaf 27))) (.leaf 276)) (.leaf 5))]]],
  .route 10],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 151) (.leaf 9)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 9)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 318) (.link 5 (.leaf 400) (.leaf 9))) (.leaf 276)) (.leaf 5))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 343) (.link 5 (.leaf 387) (.leaf 322))) (.leaf 9)) (.leaf 5))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 5 (.leaf 151) (.leaf 16)) (.link 6 (.leaf 343) (.leaf 363))) (.leaf 5))]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 343) (.link 5 (.leaf 337) (.leaf 381))) (.leaf 9)) (.leaf 5))]]]]]]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.leaf 365) (.link 6 (.leaf 27) (.link 6 (.leaf 27) (.leaf 402)))) (.leaf 5)),
  .route 10,.route 10,.route 10],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 365) (.link 3 (.leaf 27) (.leaf 47))) (.leaf 27)) (.leaf 9)) (.leaf 5))],
  .fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 319) (.link 5 (.leaf 400) (.leaf 47))) (.leaf 32)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 367) (.leaf 92)) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 6)) (.leaf 5))]],
  .route 10,.route 10],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 177) (.leaf 415)) (.leaf 9)) (.leaf 9)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 398) (.leaf 9)) (.link 4 (.leaf 32) (.leaf 92))) (.leaf 6)) (.leaf 5))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 145) (.leaf 276)) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 6)) (.leaf 5))]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 310) (.leaf 92)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 6)) (.leaf 5)),
  .rank],.rank],.route 10],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 170) (.link 5 (.leaf 415) (.leaf 6))) (.leaf 27)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 368) (.leaf 92)) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 6)) (.leaf 5))]],
  .fork [.unit (.link 0 (.link 9 (.leaf 338) (.link 8 (.leaf 180) (.leaf 419))) (.leaf 5)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 409) (.leaf 6)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 6)) (.leaf 5))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 331) (.leaf 32)) (.link 4 (.leaf 32) (.leaf 276))) (.leaf 6)) (.leaf 5))]]],
  .route 10,.route 10],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 415) (.leaf 101)) (.leaf 92)) (.leaf 9)) (.leaf 5))],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 265) (.leaf 92)) (.link 4 (.leaf 32) (.leaf 92))) (.leaf 6)) (.leaf 5)),
  .rank],.rank],.rank,.route 10],.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 177) (.leaf 423)) (.leaf 69)) (.leaf 5)),
  .rank],.rank,.rank],.rank,.route 10],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 4 (.leaf 87) (.leaf 32)) (.link 7 (.leaf 27) (.link 4 (.leaf 32) (.leaf 96)))) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.leaf 169) (.link 6 (.leaf 190) (.link 3 (.leaf 27) (.leaf 27)))) (.leaf 5))],
  .route 10,.route 10,.route 10],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.link 5 (.leaf 415) (.leaf 4)) (.link 4 (.leaf 9) (.leaf 32))) (.leaf 32)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 383) (.link 3 (.leaf 27) (.leaf 27))) (.leaf 27)) (.leaf 9)) (.leaf 5))]],
  .fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 298) (.link 6 (.leaf 198) (.leaf 47))) (.leaf 9)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 367) (.link 7 (.leaf 47) (.link 4 (.leaf 27) (.leaf 92)))) (.leaf 4)) (.leaf 5))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 298) (.leaf 276)) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 9)) (.leaf 5))]]],
  .route 10,.route 10],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 151) (.link 7 (.leaf 47) (.link 4 (.leaf 47) (.leaf 92)))) (.leaf 4)) (.leaf 5))],
  .fork [.unit (.link 0 (.link 9 (.link 9 (.link 6 (.leaf 422) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 9)) (.leaf 4)) (.leaf 5)),
  .rank],.rank],.rank,.route 10],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 162) (.leaf 47)) (.leaf 419)) (.leaf 4)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 170) (.link 4 (.leaf 47) (.leaf 92))) (.leaf 27)) (.leaf 4)) (.leaf 5))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 170) (.link 4 (.leaf 27) (.leaf 276))) (.leaf 27)) (.leaf 4)) (.leaf 5))]]],
  .route 8,.route 8,.route 8],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 5 (.leaf 177) (.leaf 9)) (.leaf 422)) (.leaf 4)) (.leaf 5)),
  .rank],.rank,.route 93],.route 8,.route 8],.rank,.rank],.route 28,.route 28,.route 28],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 198) (.link 6 (.leaf 198) (.leaf 4))) (.leaf 4)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 169) (.link 6 (.leaf 92) (.link 3 (.leaf 27) (.leaf 47)))) (.leaf 4)) (.leaf 5))],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 7 (.leaf 154) (.link 4 (.leaf 27) (.leaf 92))) (.leaf 92)) (.leaf 4)) (.leaf 5)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 9 (.leaf 298) (.link 6 (.leaf 422) (.leaf 47))) (.leaf 4)) (.leaf 5)),
  .rank],.rank,.rank],.route 10,.route 10],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 425) (.link 4 (.leaf 35) (.leaf 92))) (.leaf 9)) (.leaf 5)),
  .rank,.rank],.rank,.rank],.rank,.route 10],.rank,.rank],.rank,.route 5,.route 5],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 409) (.leaf 32)) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 5)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 138) (.link 0 (.leaf 138) (.leaf 402))) (.leaf 27)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 116) (.link 0 (.leaf 150) (.leaf 402))) (.leaf 27)) (.leaf 1))]],
  .route 10,.route 10,.route 10],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 174) (.leaf 47)) (.leaf 419)) (.leaf 3)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 153) (.link 4 (.leaf 47) (.leaf 96))) (.leaf 27)) (.leaf 9)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 405) (.leaf 9)) (.link 4 (.leaf 32) (.leaf 276))) (.leaf 5)) (.leaf 1))]]],
  .route 9,.route 9,.route 9],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 9 (.link 5 (.leaf 318) (.leaf 59)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 5)) (.leaf 1)),
  .rank],.rank,.route 94],.route 9,.route 9],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 9 (.link 5 (.leaf 380) (.leaf 47)) (.leaf 419)) (.leaf 5)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 359) (.leaf 415)) (.leaf 92)) (.leaf 5)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 359) (.leaf 416)) (.leaf 92)) (.leaf 5)) (.leaf 1)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.leaf 338) (.link 4 (.leaf 47) (.link 0 (.leaf 92) (.leaf 92)))) (.leaf 5)) (.leaf 1)),
  .rank],.rank,.rank],.route 10,.route 10],.route 33,.route 33,.route 33],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 199) (.link 5 (.leaf 92) (.link 3 (.leaf 4) (.leaf 47)))) (.leaf 5)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 0 (.link 0 (.leaf 154) (.link 4 (.leaf 47) (.link 0 (.leaf 92) (.leaf 92)))) (.leaf 5)) (.leaf 1)),
  .rank],.rank,.rank],.route 38,.route 10,.route 10],.rank,.rank,.rank],.rank,.route 28,.route 28],.route 23,
  .route 4,.route 4],.route 0,.route 0,.route 0,
  .route 0]

theorem pass8x8x6 : verify book 64 [8,8,6] 6 26 plan8x8x6 = true := by decide +kernel

def plan8x8x5 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 91) (.leaf 32)) (.leaf 198)) (.leaf 27)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 149) (.link 4 (.leaf 27) (.leaf 32))) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 5))]],
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 134) (.leaf 16)) (.leaf 198)) (.leaf 27)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 9 (.leaf 138) (.link 7 (.leaf 27) (.link 6 (.leaf 92) (.leaf 402)))) (.leaf 5))],
  .fork [.fork [.unit (.link 0 (.link 9 (.leaf 112) (.link 7 (.leaf 27) (.link 6 (.leaf 276) (.leaf 402)))) (.leaf 5))]]],
  .route 10,.route 10,.route 10],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 5 (.leaf 134) (.leaf 59)) (.link 6 (.leaf 198) (.leaf 9))) (.leaf 5)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 138) (.link 3 (.leaf 27) (.leaf 47))) (.leaf 92)) (.leaf 9)) (.leaf 5))],
  .fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 153) (.link 5 (.leaf 416) (.leaf 27))) (.leaf 9)) (.leaf 5)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 153) (.leaf 47)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 9)) (.leaf 5)),
  .rank],.rank,.rank],.route 10,.route 10],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 153) (.leaf 9)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 9)) (.leaf 5)),
  .rank,.rank],.rank,.rank],.rank,.route 10],.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.link 4 (.leaf 135) (.leaf 6)) (.leaf 198)) (.leaf 92)) (.leaf 5))],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 133) (.leaf 92)) (.link 4 (.leaf 32) (.leaf 92))) (.leaf 6)) (.leaf 5)),
  .rank],.rank,.rank],.route 40,.route 10,.route 10],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 153) (.link 7 (.leaf 47) (.link 4 (.leaf 47) (.leaf 92)))) (.leaf 4)) (.leaf 5)),
  .rank],
  .fork [.unit (.link 0 (.link 9 (.link 9 (.link 5 (.leaf 328) (.leaf 416)) (.leaf 92)) (.leaf 4)) (.leaf 5)),
  .rank,.rank],.rank,.rank],.rank,.route 10,.route 10],.rank,.rank,.rank],.rank,.route 28,.route 28],.rank,.rank,
  .rank],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 9 (.link 4 (.leaf 328) (.leaf 92)) (.link 5 (.leaf 59) (.leaf 92))) (.leaf 5)) (.leaf 1)),
  .rank,.rank],.rank,.rank,.rank],.rank,.route 10,.route 10],.rank,.rank,.rank],.rank,.rank,.rank],.rank,
  .route 23,.route 4],.route 0,.route 0,
  .route 0]

theorem pass8x8x5 : verify book 64 [8,8,5] 5 27 plan8x8x5 = true := by decide +kernel

def plan8x8x4 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.leaf 150) (.link 7 (.leaf 150) (.leaf 423))) (.leaf 5)),
  .rank,.rank,.rank],.rank,.rank,.rank],.rank,.route 10,.route 10],.rank,.rank,.rank],.rank,.route 62,.route 62],
  .rank,.rank,.rank],reserve0,.route 0,
  .route 0]

theorem pass8x8x4 : verify book 64 [8,8,4] 4 28 plan8x8x4 = true := by decide +kernel

def plan8x8x3 : Plan :=
  reserve0

theorem pass8x8x3 : verify book 64 [8,8,3] 3 29 plan8x8x3 = true := by decide +kernel

def plan8x8x2 : Plan :=
  reserve0

theorem pass8x8x2 : verify book 64 [8,8,2] 2 30 plan8x8x2 = true := by decide +kernel

def plan8x8x1 : Plan :=
  reserve0

theorem pass8x8x1 : verify book 64 [8,8,1] 1 31 plan8x8x1 = true := by decide +kernel

def plan8x8 : Plan :=
  .fork [plan8x8x8,plan8x8x7,plan8x8x6,plan8x8x5,plan8x8x4,plan8x8x3,plan8x8x2,plan8x8x1]

theorem pass8x8 : start book 8 8 plan8x8 = true := by
  refine verify_fork (by decide) ?_
  refine branches_step ?_ ?_
  · exact pass8x8x8
  refine branches_step ?_ ?_
  · exact pass8x8x7
  refine branches_step ?_ ?_
  · exact pass8x8x6
  refine branches_step ?_ ?_
  · exact pass8x8x5
  refine branches_step ?_ ?_
  · exact pass8x8x4
  refine branches_step ?_ ?_
  · exact pass8x8x3
  refine branches_step ?_ ?_
  · exact pass8x8x2
  refine branches_step ?_ ?_
  · exact pass8x8x1
  exact branches_done

#print axioms pass8x8
end
end KiwiLean.S0047.FiniteCore.Prefix.FortyEight
