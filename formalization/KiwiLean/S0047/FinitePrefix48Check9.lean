import KiwiLean.S0047.FinitePrefixBranches
import KiwiLean.S0047.FinitePrefix48Book

namespace KiwiLean.S0047.FiniteCore.Prefix.FortyEight
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan9x9x9x9 : Plan :=
  .fork [.fork [.short,
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 371) (.leaf 67)) (.link 3 (.leaf 6) (.leaf 67))) (.leaf 6)) (.leaf 6))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 368) (.leaf 110)) (.link 3 (.leaf 6) (.leaf 66))) (.leaf 6)) (.leaf 6))]]],
  .fork [.short,
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.link 5 (.leaf 297) (.leaf 371)) (.leaf 128)) (.leaf 6)) (.leaf 6)) (.leaf 4))],
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.link 5 (.leaf 338) (.leaf 338)) (.leaf 118)) (.leaf 6)) (.leaf 6)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 394) (.link 4 (.leaf 101) (.leaf 94))) (.leaf 6)) (.leaf 6)) (.leaf 4))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 395) (.link 4 (.leaf 101) (.leaf 94))) (.leaf 6)) (.leaf 6)) (.leaf 4))]]]],
  .fork [.short,.route 5,.route 5,.route 5,.route 5],.fork [.short,
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.link 6 (.leaf 371) (.leaf 345)) (.leaf 123)) (.leaf 6)) (.leaf 4)) (.leaf 4))],
  .route 5,.route 5,.route 5,.route 5],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 114) (.link 5 (.leaf 337) (.link 6 (.leaf 4) (.leaf 184)))) (.leaf 4)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.leaf 310) (.link 4 (.leaf 37) (.leaf 32))) (.leaf 337)) (.leaf 4)) (.leaf 4))]],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.link 6 (.leaf 371) (.leaf 184)) (.leaf 35)) (.leaf 6)) (.leaf 4)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.leaf 114) (.link 5 (.leaf 154) (.leaf 371))) (.leaf 6)) (.leaf 4)) (.leaf 4))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.leaf 114) (.link 5 (.leaf 337) (.link 3 (.leaf 4) (.leaf 47)))) (.leaf 6)) (.leaf 4)) (.leaf 4))]]],
  .route 5,.route 5,.route 5],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 296) (.link 5 (.leaf 294) (.link 6 (.leaf 4) (.leaf 184)))) (.leaf 4)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.leaf 154) (.link 6 (.leaf 9) (.leaf 184))) (.leaf 35)) (.leaf 4)) (.leaf 4))],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.leaf 174) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 351)) (.leaf 4)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 296) (.link 5 (.leaf 47) (.link 6 (.leaf 37) (.leaf 345)))) (.leaf 4)) (.leaf 4))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.leaf 310) (.leaf 396)) (.link 3 (.leaf 9) (.leaf 23))) (.leaf 4)) (.leaf 4))]]]],
  .fork [.fork [.route 89,
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.leaf 142) (.link 5 (.leaf 298) (.link 3 (.leaf 4) (.leaf 47)))) (.leaf 6)) (.leaf 4)) (.leaf 4))]],
  .fork [.fork [.route 139],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.leaf 172) (.link 4 (.leaf 16) (.leaf 37))) (.leaf 293)) (.leaf 4)) (.leaf 4))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.link 5 (.leaf 119) (.leaf 102)) (.link 4 (.leaf 4) (.leaf 276))) (.leaf 6)) (.leaf 4)) (.leaf 4))]]]]],
  .route 5,.route 5],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.link 0 (.leaf 326) (.leaf 40)) (.leaf 4)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 4)) (.leaf 4)),
  .fork [.route 95],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.leaf 172) (.link 4 (.leaf 16) (.leaf 37))) (.leaf 294)) (.leaf 4)) (.leaf 4))]]],
  .fork [.fork [.route 161,
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.leaf 416) (.link 4 (.leaf 9) (.leaf 35))) (.leaf 35)) (.leaf 4)) (.leaf 4))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.link 5 (.leaf 367) (.leaf 37)) (.leaf 276)) (.leaf 35)) (.leaf 4)) (.leaf 4))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 77) (.leaf 4)) (.link 5 (.leaf 330) (.link 4 (.leaf 4) (.leaf 102)))) (.leaf 4)) (.leaf 4))]]]]]],
  .route 134,.route 5],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.link 0 (.leaf 28) (.leaf 25)) (.leaf 4)) (.leaf 423)) (.leaf 4)) (.leaf 4)),
  .route 161],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.link 4 (.leaf 326) (.leaf 4)) (.leaf 330)) (.leaf 351)) (.leaf 4)) (.leaf 4))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 272) (.link 5 (.leaf 37) (.link 0 (.leaf 37) (.leaf 363)))) (.leaf 4)) (.leaf 4))]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 28) (.leaf 25)) (.link 5 (.leaf 89) (.leaf 381))) (.leaf 4)) (.leaf 4))]]]]]]]],
  .route 134],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 28) (.leaf 407)) (.leaf 351)) (.leaf 40)) (.leaf 4))]]]]]]]]]]]]

theorem pass9x9x9x9 : verify book 63 [9,9,9,9] 9 12 plan9x9x9x9 = true := by decide +kernel

def plan9x9x9x8 : Plan :=
  .fork [.fork [.short,
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.link 5 (.leaf 297) (.leaf 371)) (.leaf 128)) (.leaf 9)) (.leaf 6)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.link 5 (.leaf 338) (.leaf 338)) (.leaf 118)) (.leaf 9)) (.leaf 6)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 394) (.link 4 (.leaf 101) (.leaf 94))) (.leaf 9)) (.leaf 6)) (.leaf 1))]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.link 5 (.leaf 338) (.leaf 122)) (.leaf 118)) (.leaf 27)) (.leaf 6)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 395) (.link 4 (.leaf 101) (.leaf 94))) (.leaf 9)) (.leaf 6)) (.leaf 1))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 88) (.leaf 401)) (.link 3 (.leaf 6) (.leaf 67))) (.leaf 6)) (.leaf 1))]]]]],
  .fork [.short,.fork [.route 6],.fork [.route 6,.route 6],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.link 6 (.leaf 338) (.leaf 185)) (.leaf 118)) (.leaf 6)) (.leaf 4)) (.leaf 1)),
  .route 6,.route 6],.fork [.fork [.route 90,
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.link 6 (.leaf 338) (.link 3 (.leaf 6) (.leaf 47))) (.leaf 94)) (.leaf 6)) (.leaf 4)) (.leaf 1))]],
  .route 6],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 76) (.leaf 122)) (.link 4 (.leaf 66) (.leaf 276))) (.leaf 4)) (.leaf 1))]]]]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 9 (.link 6 (.link 6 (.leaf 371) (.leaf 345)) (.leaf 123)) (.leaf 9)) (.leaf 4)) (.leaf 1))],
  .fork [.route 6,.route 6],.route 5,.route 5,.route 5,.route 5],.route 4,.route 4,.route 4,.route 4,
  .route 4]

theorem pass9x9x9x8 : verify book 63 [9,9,9,8] 8 13 plan9x9x9x8 = true := by decide +kernel

def plan9x9x9x7 : Plan :=
  .fork [.fork [.short,.fork [.route 7],.fork [.route 7,.route 7],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 358) (.leaf 80)) (.leaf 185)) (.leaf 6)) (.leaf 1)) (.leaf 1)),
  .route 7,.route 7],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 359) (.leaf 80)) (.leaf 185)) (.leaf 6)) (.leaf 1)) (.leaf 1))],
  .fork [.route 92,
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 319) (.leaf 80)) (.link 3 (.leaf 9) (.leaf 47))) (.leaf 6)) (.leaf 1)) (.leaf 1))]],
  .route 7],.fork [.fork [.fork [.route 97],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 325) (.leaf 92)) (.link 3 (.leaf 6) (.leaf 67))) (.leaf 6)) (.leaf 1)) (.leaf 1))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 279) (.leaf 276)) (.link 3 (.leaf 6) (.leaf 67))) (.leaf 6)) (.leaf 1)) (.leaf 1))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 113) (.link 7 (.leaf 94) (.link 4 (.leaf 94) (.leaf 322)))) (.leaf 1)) (.leaf 1))]]]]]]],
  .fork [.fork [.route 7,.route 7],.fork [.route 6,.route 6,.route 6],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 269) (.leaf 319)) (.leaf 185)) (.leaf 6)) (.leaf 1)) (.leaf 1)),
  .route 6,.route 6,.route 6],.fork [.fork [.route 90,
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 331) (.leaf 47)) (.link 4 (.leaf 16) (.leaf 101))) (.leaf 4)) (.leaf 1)) (.leaf 1))]],
  .route 6,.route 6],.fork [.fork [.fork [.route 102,.route 140],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 44) (.link 7 (.leaf 338) (.link 4 (.leaf 101) (.leaf 276)))) (.leaf 1)) (.leaf 1))]]]],
  .route 6],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 113) (.leaf 6)) (.link 4 (.leaf 101) (.leaf 361))) (.leaf 4)) (.leaf 1)) (.leaf 1))]]]]]]]],
  .route 3,.route 3,.route 3,.route 3,
  .route 3]

theorem pass9x9x9x7 : verify book 63 [9,9,9,7] 7 14 plan9x9x9x7 = true := by decide +kernel

def plan9x9x9x6 : Plan :=
  .fork [.fork [.fork [.route 7,.route 7,.route 7],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 331) (.leaf 178)) (.link 4 (.leaf 9) (.leaf 16))) (.leaf 1)) (.leaf 1)) (.leaf 1)),
  .route 7,.route 7,.route 7],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 331) (.leaf 178)) (.link 4 (.leaf 6) (.leaf 32))) (.leaf 1)) (.leaf 1)) (.leaf 1))],
  .fork [.route 92,
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 338) (.leaf 177)) (.link 4 (.leaf 9) (.leaf 16))) (.leaf 1)) (.leaf 1)) (.leaf 1))]],
  .route 7,.route 7],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 359) (.leaf 27)) (.link 5 (.leaf 32) (.leaf 122))) (.leaf 1)) (.leaf 1)) (.leaf 1)),
  .fork [.route 97],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 382) (.leaf 118)) (.link 4 (.leaf 6) (.leaf 92))) (.leaf 1)) (.leaf 1)) (.leaf 1))]]],
  .fork [.fork [.route 162,.route 142],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 9 (.link 4 (.leaf 319) (.leaf 276)) (.link 3 (.leaf 6) (.link 0 (.leaf 6) (.leaf 9)))) (.leaf 1)) (.leaf 1)) (.leaf 1))]]]],
  .route 7],.fork [.fork [.fork [.fork [.route 162],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 359) (.leaf 276)) (.leaf 94)) (.leaf 430)) (.leaf 1)) (.leaf 1))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 338) (.leaf 322)) (.link 4 (.leaf 6) (.leaf 98))) (.leaf 1)) (.leaf 1)) (.leaf 1))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 297) (.leaf 361)) (.link 4 (.leaf 6) (.leaf 98))) (.leaf 1)) (.leaf 1)) (.leaf 1))]]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.link 4 (.leaf 227) (.leaf 6)) (.leaf 381)) (.link 3 (.leaf 6) (.leaf 67))) (.leaf 1)) (.leaf 1))]]]]]]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 90) (.link 7 (.leaf 185) (.link 4 (.leaf 16) (.leaf 282)))) (.leaf 1)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 382) (.link 3 (.leaf 4) (.leaf 27))) (.link 4 (.leaf 9) (.leaf 16))) (.leaf 1)) (.leaf 1)) (.leaf 1))],
  .route 7,.route 7,.route 7],.route 25,.route 25,.route 25,.route 25],.route 3,.route 3,.route 3,
  .route 3]

theorem pass9x9x9x6 : verify book 63 [9,9,9,6] 6 15 plan9x9x9x6 = true := by decide +kernel

def plan9x9x9x5 : Plan :=
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 120) (.leaf 382)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 1)) (.leaf 1)) (.leaf 1))],
  .route 30,.route 7,.route 7,.route 7],.fork [.fork [.route 151,.fork [.route 83],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 120) (.leaf 382)) (.link 4 (.leaf 6) (.leaf 92))) (.leaf 1)) (.leaf 1)) (.leaf 1))]]],
  .route 30,.route 7,.route 7],.fork [.fork [.fork [.route 83,.route 151],.fork [.fork [.route 83],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.leaf 338) (.link 4 (.leaf 359) (.leaf 276))) (.leaf 209)) (.leaf 1)) (.leaf 1))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 259) (.leaf 6)) (.link 5 (.leaf 338) (.leaf 322))) (.leaf 1)) (.leaf 1)) (.leaf 1))]]]]],
  .route 30,.route 7],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 360) (.leaf 276)) (.leaf 94)) (.leaf 430)) (.leaf 1)) (.leaf 1))],
  .route 83],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 9 (.link 4 (.leaf 267) (.leaf 361)) (.link 3 (.leaf 6) (.leaf 67))) (.leaf 1)) (.leaf 1)) (.leaf 1))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 6 (.link 4 (.leaf 319) (.leaf 1)) (.leaf 118)) (.link 5 (.leaf 1) (.leaf 381))) (.leaf 1)) (.leaf 1))]]]]]]],
  .route 30],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 9 (.link 4 (.leaf 221) (.leaf 404)) (.link 3 (.leaf 6) (.leaf 433))) (.leaf 1)) (.leaf 1)) (.leaf 1))]]]]]]]]]]],
  .fork [.fork [.fork [.route 138,.fork [.route 138],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 9 (.link 5 (.leaf 382) (.leaf 415)) (.leaf 220)) (.leaf 1)) (.leaf 1)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 9 (.link 5 (.leaf 382) (.leaf 416)) (.leaf 220)) (.leaf 1)) (.leaf 1)) (.leaf 1))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 5 (.leaf 260) (.link 0 (.leaf 276) (.leaf 178))) (.leaf 220)) (.leaf 1)) (.leaf 1))]]]],
  .route 30,.route 7,.route 7],.route 25,.route 25,.route 25],.route 3,.route 3,
  .route 3]

theorem pass9x9x9x5 : verify book 63 [9,9,9,5] 5 16 plan9x9x9x5 = true := by decide +kernel

def plan9x9x9x4 : Plan :=
  .route 21

theorem pass9x9x9x4 : verify book 63 [9,9,9,4] 4 17 plan9x9x9x4 = true := by decide +kernel

def plan9x9x9x3 : Plan :=
  .route 21

theorem pass9x9x9x3 : verify book 63 [9,9,9,3] 3 18 plan9x9x9x3 = true := by decide +kernel

def plan9x9x9x2 : Plan :=
  .route 21

theorem pass9x9x9x2 : verify book 63 [9,9,9,2] 2 19 plan9x9x9x2 = true := by decide +kernel

def plan9x9x9x1 : Plan :=
  .route 21

theorem pass9x9x9x1 : verify book 63 [9,9,9,1] 1 20 plan9x9x9x1 = true := by decide +kernel

def plan9x9x9 : Plan :=
  .fork [plan9x9x9x9,plan9x9x9x8,plan9x9x9x7,plan9x9x9x6,plan9x9x9x5,plan9x9x9x4,plan9x9x9x3,plan9x9x9x2,plan9x9x9x1]

theorem pass9x9x9 : verify book 64 [9,9,9] 9 21 plan9x9x9 = true := by
  refine verify_fork (by decide) ?_
  refine branches_step ?_ ?_
  · exact pass9x9x9x9
  refine branches_step ?_ ?_
  · exact pass9x9x9x8
  refine branches_step ?_ ?_
  · exact pass9x9x9x7
  refine branches_step ?_ ?_
  · exact pass9x9x9x6
  refine branches_step ?_ ?_
  · exact pass9x9x9x5
  refine branches_step ?_ ?_
  · exact pass9x9x9x4
  refine branches_step ?_ ?_
  · exact pass9x9x9x3
  refine branches_step ?_ ?_
  · exact pass9x9x9x2
  refine branches_step ?_ ?_
  · exact pass9x9x9x1
  exact branches_done

def plan9x9x8x8 : Plan :=
  .fork [.fork [.short,
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 30) (.leaf 16)) (.link 4 (.leaf 145) (.leaf 281))) (.leaf 6)) (.leaf 6))],
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 314) (.leaf 176)) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 6)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 394) (.link 4 (.leaf 314) (.leaf 318))) (.leaf 6)) (.leaf 6))]],
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 331) (.leaf 382)) (.link 3 (.leaf 6) (.leaf 13))) (.leaf 6)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 394) (.link 4 (.leaf 314) (.leaf 319))) (.leaf 6)) (.leaf 6))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 314) (.leaf 177)) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 6)) (.leaf 6))]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 15) (.leaf 32)) (.link 4 (.leaf 359) (.leaf 98))) (.leaf 6)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 395) (.link 4 (.leaf 314) (.leaf 319))) (.leaf 6)) (.leaf 6))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 149) (.leaf 293)) (.link 3 (.leaf 6) (.leaf 67))) (.leaf 6)) (.leaf 6))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 18) (.leaf 84)) (.link 4 (.leaf 88) (.leaf 276))) (.leaf 6)) (.leaf 6))]]]]]],
  .fork [.short,.fork [.route 8],.fork [.route 8,
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 394) (.link 4 (.leaf 26) (.leaf 147))) (.leaf 6)) (.leaf 6)) (.leaf 4))]],
  .fork [.route 8,.fork [.route 8],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 134) (.link 4 (.leaf 281) (.leaf 147))) (.leaf 6)) (.leaf 6)) (.leaf 4))]]],
  .fork [.fork [.route 8],.fork [.route 93,.route 8],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 150) (.link 4 (.leaf 94) (.leaf 147))) (.leaf 6)) (.leaf 6)) (.leaf 4))]]]],
  .fork [.fork [.fork [.route 98],.route 8],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.link 4 (.leaf 26) (.leaf 94)) (.leaf 276)) (.leaf 128)) (.leaf 6)) (.leaf 4))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 344) (.link 6 (.leaf 322) (.link 4 (.leaf 6) (.leaf 101)))) (.leaf 6)) (.leaf 4))]]]]]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 36) (.link 6 (.leaf 337) (.link 6 (.leaf 9) (.leaf 184)))) (.leaf 4)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 3 (.leaf 24) (.leaf 9)) (.link 6 (.leaf 310) (.leaf 394))) (.leaf 4)) (.leaf 4))]],
  .fork [.route 8,.fork [.route 8],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.leaf 36) (.link 6 (.leaf 337) (.link 3 (.leaf 9) (.leaf 47)))) (.leaf 6)) (.leaf 4)) (.leaf 4))]]],
  .route 5,.route 5,.route 5,.route 5],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 36) (.link 6 (.leaf 184) (.link 6 (.leaf 4) (.leaf 184)))) (.leaf 4)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 36) (.link 6 (.leaf 154) (.link 6 (.leaf 9) (.leaf 184)))) (.leaf 4)) (.leaf 4))],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.leaf 310) (.leaf 394)) (.link 3 (.leaf 7) (.leaf 27))) (.leaf 4)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 367) (.link 5 (.leaf 36) (.link 0 (.leaf 47) (.leaf 123)))) (.leaf 4)) (.leaf 4))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 3 (.leaf 24) (.leaf 9)) (.link 6 (.leaf 310) (.leaf 396))) (.leaf 4)) (.leaf 4))]]]],
  .fork [.fork [.route 8],.fork [.route 8,.route 8],.fork [.fork [.route 141],.route 8],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.link 5 (.leaf 34) (.leaf 337)) (.link 4 (.leaf 4) (.leaf 276))) (.leaf 6)) (.leaf 4)) (.leaf 4))]]]]],
  .route 5,.route 5,.route 5],.fork [.fork [.fork [.route 146,
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 49) (.leaf 4)) (.link 5 (.leaf 173) (.link 3 (.leaf 4) (.leaf 47)))) (.leaf 4)) (.leaf 4))]],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 79) (.leaf 4)) (.link 5 (.leaf 174) (.link 3 (.leaf 4) (.leaf 27)))) (.leaf 4)) (.leaf 4)),
  .fork [.route 146],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 383) (.leaf 382)) (.link 4 (.leaf 4) (.leaf 224))) (.leaf 4)) (.leaf 4))]]],
  .fork [.fork [.route 164,
  .fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 36) (.link 6 (.leaf 416) (.link 4 (.leaf 9) (.leaf 35)))) (.leaf 4)) (.leaf 4))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 36) (.link 6 (.link 5 (.leaf 367) (.leaf 37)) (.leaf 276))) (.leaf 4)) (.leaf 4))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 318) (.leaf 330)) (.link 4 (.leaf 9) (.leaf 436))) (.leaf 4)) (.leaf 4))]]]]]],
  .fork [.fork [.fork [.route 89],.route 8,.route 8],.route 135,.route 135],.route 5,.route 5],
  .fork [.fork [.fork [.fork [.route 95,
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.leaf 416) (.link 4 (.leaf 10) (.leaf 27))) (.leaf 35)) (.leaf 4)) (.leaf 4))]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 335) (.link 5 (.link 0 (.leaf 296) (.leaf 47)) (.leaf 37))) (.leaf 4)) (.leaf 4))],
  .route 146],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 49) (.leaf 4)) (.link 5 (.leaf 330) (.link 4 (.leaf 4) (.leaf 282)))) (.leaf 4)) (.leaf 4))]]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 77) (.leaf 4)) (.link 5 (.leaf 150) (.leaf 383))) (.leaf 4)) (.leaf 4)),
  .route 164],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 79) (.leaf 4)) (.link 5 (.leaf 330) (.link 4 (.leaf 4) (.leaf 102)))) (.leaf 4)) (.leaf 4))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 24) (.link 5 (.leaf 363) (.link 4 (.leaf 37) (.leaf 282)))) (.leaf 4)) (.leaf 4))]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 89) (.leaf 381)) (.link 4 (.leaf 9) (.leaf 436))) (.leaf 4)) (.leaf 4))]]]]]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.link 5 (.leaf 150) (.leaf 37)) (.link 4 (.leaf 4) (.leaf 276))) (.leaf 6)) (.leaf 4)) (.leaf 4))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 3 (.leaf 41) (.leaf 4)) (.link 6 (.link 4 (.leaf 135) (.leaf 4)) (.leaf 330))) (.leaf 4)) (.leaf 4))]]],
  .route 139],.route 8],.route 135],.route 5],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.link 0 (.leaf 121) (.leaf 276)) (.leaf 37)) (.leaf 276)) (.leaf 4)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.link 4 (.leaf 328) (.leaf 4)) (.leaf 330)) (.leaf 351)) (.leaf 4)) (.leaf 4))]],
  .route 161],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 326) (.leaf 381)) (.link 4 (.leaf 10) (.leaf 23))) (.leaf 4)) (.leaf 4))]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 247) (.leaf 23)) (.link 4 (.leaf 33) (.leaf 399))) (.leaf 4)) (.leaf 4))]]]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 114) (.leaf 407)) (.link 4 (.leaf 4) (.leaf 435))) (.leaf 4)) (.leaf 4))]]]]]]]]]],
  .route 134],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 72) (.leaf 414)) (.leaf 25)) (.leaf 40)) (.leaf 4))]]]]]]]]]]]]]]

theorem pass9x9x8x8 : verify book 63 [9,9,8,8] 8 14 plan9x9x8x8 = true := by decide +kernel

def plan9x9x8x7 : Plan :=
  .fork [.fork [.fork [.route 9],.fork [.route 9,
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 394) (.link 4 (.leaf 26) (.leaf 147))) (.leaf 9)) (.leaf 6)) (.leaf 1))]],
  .fork [.route 9,.fork [.route 9],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 134) (.link 4 (.leaf 281) (.leaf 147))) (.leaf 9)) (.leaf 6)) (.leaf 1))]]],
  .fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 344) (.link 6 (.leaf 393) (.leaf 382))) (.leaf 6)) (.leaf 1)),
  .fork [.route 9],.fork [.route 94,.route 9],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 150) (.link 4 (.leaf 94) (.leaf 147))) (.leaf 9)) (.leaf 6)) (.leaf 1))]]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.link 5 (.leaf 391) (.leaf 27)) (.leaf 27)) (.leaf 122)) (.leaf 6)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 382) (.link 4 (.leaf 47) (.leaf 101))) (.leaf 14)) (.leaf 6)) (.leaf 1))]],
  .fork [.fork [.route 101],.route 9],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.link 4 (.leaf 34) (.leaf 9)) (.leaf 276)) (.link 3 (.leaf 6) (.leaf 67))) (.leaf 6)) (.leaf 1))]]]]],
  .fork [.fork [.fork [.route 104,
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 314) (.leaf 416)) (.leaf 118)) (.leaf 6)) (.leaf 1))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 18) (.leaf 434)) (.link 4 (.leaf 319) (.leaf 276))) (.leaf 6)) (.leaf 1))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 18) (.link 6 (.leaf 322) (.link 4 (.leaf 94) (.leaf 281)))) (.leaf 6)) (.leaf 1))]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 18) (.link 6 (.leaf 361) (.link 4 (.leaf 94) (.leaf 94)))) (.leaf 6)) (.leaf 1))]]]]]]]],
  .fork [.fork [.route 9,.fork [.route 9],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 9 (.link 6 (.leaf 36) (.link 6 (.leaf 337) (.link 3 (.leaf 9) (.leaf 47)))) (.leaf 9)) (.leaf 4)) (.leaf 1))]]],
  .fork [.route 6,.route 6,.route 6,.route 6],.fork [.fork [.route 8],.route 6,.route 6,.route 6],
  .fork [.fork [.route 90,.route 8,.route 8],.route 6,.route 6],.fork [.fork [.fork [.fork [.route 163],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 12) (.leaf 276)) (.link 5 (.leaf 365) (.leaf 80))) (.leaf 4)) (.leaf 1))]]],
  .route 8],.route 6],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 88) (.leaf 6)) (.link 5 (.leaf 314) (.leaf 381))) (.leaf 4)) (.leaf 1))]]]]]]]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 9 (.leaf 45) (.link 5 (.leaf 178) (.link 6 (.leaf 4) (.leaf 184)))) (.leaf 4)) (.leaf 1)),
  .fork [.route 9],.fork [.route 9,.route 9],.fork [.fork [.route 143],.route 9],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 9 (.leaf 8) (.link 6 (.leaf 276) (.link 5 (.leaf 147) (.leaf 337)))) (.leaf 4)) (.leaf 1))]]]]],
  .route 26,.route 5,.route 5,.route 5],.route 4,.route 4,.route 4,
  .route 4]

theorem pass9x9x8x7 : verify book 63 [9,9,8,7] 7 15 plan9x9x8x7 = true := by decide +kernel

def plan9x9x8x6 : Plan :=
  .fork [.fork [.fork [.route 7,.route 7,.route 7,.route 7],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 56) (.link 8 (.link 4 (.leaf 325) (.leaf 16)) (.leaf 185))) (.leaf 1)) (.leaf 1)),
  .fork [.route 9],.route 7,.route 7,.route 7],.fork [.fork [.route 147,
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 3 (.leaf 45) (.leaf 6)) (.link 5 (.leaf 176) (.leaf 47))) (.leaf 6)) (.leaf 1)) (.leaf 1))]],
  .fork [.route 92,.route 9,.route 9],.route 7,.route 7],.fork [.fork [.fork [.route 97],.fork [.route 104,
  .route 147],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.leaf 338) (.link 4 (.leaf 325) (.leaf 276))) (.leaf 13)) (.leaf 1)) (.leaf 1))]]]],
  .fork [.fork [.fork [.route 165],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.leaf 336) (.link 4 (.leaf 359) (.leaf 276))) (.leaf 9)) (.leaf 1)) (.leaf 1))]]],
  .route 9],.route 7],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 328) (.leaf 92)) (.link 3 (.leaf 6) (.leaf 67))) (.leaf 6)) (.leaf 1)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 135) (.leaf 276)) (.link 3 (.leaf 6) (.leaf 67))) (.leaf 6)) (.leaf 1)) (.leaf 1))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.leaf 344) (.link 4 (.leaf 359) (.leaf 322))) (.leaf 6)) (.leaf 1)) (.leaf 1))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.leaf 338) (.link 4 (.leaf 314) (.leaf 361))) (.leaf 6)) (.leaf 1)) (.leaf 1))]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 6 (.link 4 (.leaf 18) (.leaf 101)) (.leaf 293)) (.leaf 381)) (.leaf 1)) (.leaf 1))]]]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.leaf 336) (.link 4 (.leaf 69) (.leaf 399))) (.leaf 6)) (.leaf 1)) (.leaf 1))]]]]]]]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 56) (.leaf 382)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 4)) (.leaf 1)) (.leaf 1))],
  .route 31,.route 7,.route 7,.route 7],.fork [.fork [.route 8,.route 8,.route 8],.route 6,.route 6,.route 6],
  .fork [.fork [.fork [.route 84,.route 90],.route 8,.route 8],.route 6,.route 6],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 64) (.link 8 (.link 4 (.leaf 321) (.leaf 276)) (.leaf 94))) (.leaf 1)) (.leaf 1))],
  .route 84],.route 140],.route 8],.route 6],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 6 (.leaf 344) (.leaf 404)) (.leaf 94)) (.leaf 4)) (.leaf 1)) (.leaf 1))]]]]]]]]]]],
  .route 3,.route 3,.route 3,
  .route 3]

theorem pass9x9x8x6 : verify book 63 [9,9,8,6] 6 16 plan9x9x8x6 = true := by decide +kernel

def plan9x9x8x5 : Plan :=
  .fork [.fork [.fork [.fork [.route 37,.route 37],.fork [.route 9,.route 9,.route 9],.route 7,.route 7,
  .route 7],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 270) (.leaf 27)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 13)) (.leaf 1)) (.leaf 1)),
  .route 37,.route 37,.route 37],.fork [.fork [.route 86,.route 92],.route 9,.route 9],.route 7,.route 7],
  .fork [.fork [.fork [.route 104,.fork [.route 97],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 18) (.link 8 (.link 4 (.leaf 359) (.leaf 276)) (.leaf 283))) (.leaf 1)) (.leaf 1))]]],
  .route 37,.route 37],reserve1,.route 7],reserve1,reserve1],.route 22,.route 3,.route 3,
  .route 3]

theorem pass9x9x8x5 : verify book 63 [9,9,8,5] 5 17 plan9x9x8x5 = true := by decide +kernel

def plan9x9x8x4 : Plan :=
  .route 19

theorem pass9x9x8x4 : verify book 63 [9,9,8,4] 4 18 plan9x9x8x4 = true := by decide +kernel

def plan9x9x8x3 : Plan :=
  .route 19

theorem pass9x9x8x3 : verify book 63 [9,9,8,3] 3 19 plan9x9x8x3 = true := by decide +kernel

def plan9x9x8x2 : Plan :=
  .route 19

theorem pass9x9x8x2 : verify book 63 [9,9,8,2] 2 20 plan9x9x8x2 = true := by decide +kernel

def plan9x9x8x1 : Plan :=
  .route 19

theorem pass9x9x8x1 : verify book 63 [9,9,8,1] 1 21 plan9x9x8x1 = true := by decide +kernel

def plan9x9x8 : Plan :=
  .fork [plan9x9x8x8,plan9x9x8x7,plan9x9x8x6,plan9x9x8x5,plan9x9x8x4,plan9x9x8x3,plan9x9x8x2,plan9x9x8x1]

theorem pass9x9x8 : verify book 64 [9,9,8] 8 22 plan9x9x8 = true := by
  refine verify_fork (by decide) ?_
  refine branches_step ?_ ?_
  · exact pass9x9x8x8
  refine branches_step ?_ ?_
  · exact pass9x9x8x7
  refine branches_step ?_ ?_
  · exact pass9x9x8x6
  refine branches_step ?_ ?_
  · exact pass9x9x8x5
  refine branches_step ?_ ?_
  · exact pass9x9x8x4
  refine branches_step ?_ ?_
  · exact pass9x9x8x3
  refine branches_step ?_ ?_
  · exact pass9x9x8x2
  refine branches_step ?_ ?_
  · exact pass9x9x8x1
  exact branches_done

def plan9x9x7 : Plan :=
  .fork [.fork [.fork [.fork [.route 10,
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 151) (.link 4 (.leaf 27) (.leaf 147))) (.leaf 9)) (.leaf 9)) (.leaf 5))]],
  .fork [.route 10,
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.link 5 (.leaf 371) (.leaf 27)) (.leaf 337)) (.leaf 9)) (.leaf 6)) (.leaf 5))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 191) (.leaf 337)) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 6)) (.leaf 5))]]],
  .fork [.route 10,.fork [.route 10],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 405) (.leaf 337)) (.leaf 301)) (.leaf 6)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 297) (.link 6 (.link 5 (.leaf 371) (.leaf 9)) (.leaf 47))) (.leaf 6)) (.leaf 5))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 406) (.leaf 337)) (.leaf 301)) (.leaf 6)) (.leaf 5))]]]],
  .fork [.fork [.route 10],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 371) (.leaf 405)) (.leaf 128)) (.leaf 6)) (.leaf 5)),
  .route 10],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 151) (.leaf 409)) (.leaf 118)) (.leaf 6)) (.leaf 5))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 371) (.leaf 406)) (.leaf 128)) (.leaf 6)) (.leaf 5))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 145) (.leaf 6)) (.link 4 (.leaf 265) (.leaf 276))) (.leaf 6)) (.leaf 5))]]]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 359) (.leaf 84)) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 6)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 158) (.link 5 (.leaf 359) (.leaf 177))) (.leaf 6)) (.leaf 5))],
  .route 10],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 268) (.leaf 415)) (.leaf 118)) (.leaf 6)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 268) (.leaf 416)) (.leaf 118)) (.leaf 6)) (.leaf 5))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 88) (.leaf 16)) (.link 4 (.leaf 265) (.leaf 276))) (.leaf 6)) (.leaf 5))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 333) (.leaf 330)) (.link 3 (.leaf 6) (.leaf 67))) (.leaf 6)) (.leaf 5))]]]]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 401) (.link 5 (.leaf 177) (.leaf 69))) (.leaf 6)) (.leaf 5))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 88) (.leaf 276)) (.link 4 (.leaf 32) (.leaf 84))) (.leaf 6)) (.leaf 5))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 303) (.leaf 322)) (.link 4 (.leaf 6) (.leaf 101))) (.leaf 6)) (.leaf 5))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 289) (.leaf 363)) (.link 3 (.leaf 6) (.leaf 67))) (.leaf 6)) (.leaf 5))]]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 113) (.leaf 381)) (.link 3 (.leaf 6) (.leaf 66))) (.leaf 6)) (.leaf 5))]]]]]]]]],
  .fork [.fork [.route 10,.fork [.route 10],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 151) (.leaf 27)) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 9)) (.leaf 4)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 367) (.leaf 47)) (.leaf 337)) (.leaf 9)) (.leaf 4)) (.leaf 5))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 343) (.link 4 (.leaf 92) (.leaf 147))) (.leaf 9)) (.leaf 4)) (.leaf 5))]]]],
  .fork [.route 8,.fork [.route 8],.fork [.route 8,.route 8],.fork [.fork [.route 144],.route 8],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 297) (.link 5 (.leaf 276) (.leaf 337))) (.leaf 9)) (.leaf 4)) (.leaf 5))]]]]],
  .route 28,.route 28,.route 28,.route 28],.fork [.fork [.fork [.route 10],.fork [.route 10,.route 10],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 119) (.leaf 32)) (.link 3 (.leaf 27) (.leaf 27))) (.leaf 9)) (.leaf 4)) (.leaf 5)),
  .fork [.route 148],.route 10],.fork [.fork [.route 166,
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 326) (.leaf 147)) (.leaf 92)) (.leaf 9)) (.leaf 4)) (.leaf 5))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 367) (.leaf 147)) (.leaf 276)) (.leaf 4)) (.leaf 4)) (.leaf 5))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 343) (.link 4 (.leaf 9) (.leaf 322))) (.leaf 123)) (.leaf 4)) (.leaf 5))]]]]]],
  .fork [.fork [.route 8,.route 8,.route 8],.fork [.fork [.route 93],.route 8,.route 8],
  .fork [.fork [.fork [.route 166],.route 144],.route 8],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 271) (.leaf 147)) (.leaf 363)) (.leaf 4)) (.leaf 4)) (.leaf 5))]]]]]]],
  .route 5,.route 5,.route 5],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 326) (.leaf 27)) (.link 4 (.leaf 4) (.leaf 32))) (.leaf 27)) (.leaf 4)) (.leaf 5)),
  .fork [.route 171],.route 10,.route 10],.fork [.fork [.route 100,
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 326) (.leaf 4)) (.link 4 (.leaf 27) (.leaf 92))) (.leaf 9)) (.leaf 4)) (.leaf 5))]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 119) (.link 0 (.link 4 (.leaf 272) (.leaf 47)) (.leaf 92))) (.leaf 4)) (.leaf 5))],
  .route 148],.route 10],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 422) (.link 3 (.leaf 9) (.leaf 70))) (.leaf 4)) (.leaf 4)) (.leaf 5)),
  .route 166],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 28) (.link 0 (.link 3 (.leaf 9) (.leaf 27)) (.link 4 (.leaf 9) (.leaf 322)))) (.leaf 4)) (.leaf 5))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 272) (.leaf 147)) (.leaf 363)) (.leaf 4)) (.leaf 4)) (.leaf 5))]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 6 (.leaf 333) (.link 3 (.leaf 4) (.leaf 74))) (.leaf 381)) (.leaf 4)) (.leaf 5))]]]]]]]],
  .fork [.fork [.fork [.route 103,.route 136,.route 89],.route 8,.route 8],reserve0,reserve0],.route 5,.route 5],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 169) (.link 6 (.leaf 92) (.link 3 (.leaf 25) (.leaf 47)))) (.leaf 4)) (.leaf 5))],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 423) (.link 4 (.leaf 27) (.leaf 33))) (.leaf 4)) (.leaf 4)) (.leaf 5)),
  .route 95],reserve0],reserve0,.route 10],.route 124,.route 124],reserve0,.route 5],reserve0,reserve0],
  .fork [.fork [.fork [.route 9,.fork [.route 9],.fork [.route 9,.route 9],.fork [.fork [.route 145],.route 9],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 318) (.leaf 276)) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 9)) (.leaf 5)) (.leaf 1))]]]]],
  .fork [.fork [.route 10],.route 33,.route 33,.route 33,.route 33],.fork [.fork [.route 154,.route 10,
  .route 10],.route 33,.route 33,.route 33],.fork [.fork [.fork [.route 104,.route 154],
  .fork [.fork [.route 168],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.leaf 338) (.link 4 (.leaf 88) (.leaf 276))) (.leaf 27)) (.leaf 5)) (.leaf 1))]]],
  .route 10],.route 33,.route 33],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 104) (.leaf 92)) (.link 4 (.leaf 80) (.leaf 276))) (.leaf 5)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 395) (.link 4 (.leaf 94) (.leaf 322))) (.leaf 6)) (.leaf 5)) (.leaf 1))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 359) (.leaf 361)) (.leaf 118)) (.leaf 6)) (.leaf 5)) (.leaf 1))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 403) (.link 5 (.leaf 331) (.leaf 381))) (.leaf 5)) (.leaf 1))]]]]]]],
  .route 33],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 403) (.link 5 (.leaf 88) (.leaf 407))) (.leaf 5)) (.leaf 1))]]]]]]]]]]],
  .fork [.fork [.fork [.route 10,.route 10],.fork [.route 9,.route 9,.route 9],.fork [.fork [.route 94],.route 9,
  .route 9],.fork [.fork [.fork [.route 87],.route 145],.route 9],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 333) (.link 5 (.leaf 337) (.leaf 361))) (.leaf 4)) (.leaf 5)) (.leaf 1))]]]]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 359) (.leaf 27)) (.link 4 (.leaf 4) (.leaf 32))) (.leaf 27)) (.leaf 5)) (.leaf 1)),
  .route 8,.route 8,.route 8],.route 6,.route 6,.route 6],.route 28,.route 28,.route 28],.route 23,.route 4,
  .route 4,.route 4],.route 0,.route 0,.route 0,.route 0,
  .route 0]

theorem pass9x9x7 : verify book 64 [9,9,7] 7 23 plan9x9x7 = true := by decide +kernel

def plan9x9x6 : Plan :=
  .fork [.fork [.fork [.fork [.route 10,.fork [.route 10],.fork [.route 10,.route 10],
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 151) (.link 4 (.leaf 27) (.leaf 96))) (.leaf 27)) (.leaf 9)) (.leaf 5)),
  .fork [.route 149],.route 10],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.link 3 (.leaf 26) (.leaf 9)) (.leaf 198)) (.leaf 9)) (.leaf 9)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 153) (.link 4 (.leaf 27) (.leaf 147))) (.leaf 9)) (.leaf 9)) (.leaf 5))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 49) (.leaf 9)) (.link 4 (.leaf 145) (.leaf 276))) (.leaf 9)) (.leaf 5))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.link 3 (.leaf 26) (.leaf 9)) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 330)) (.leaf 9)) (.leaf 5))]]]]]],
  .fork [.fork [.route 10,.route 10],.fork [.route 40,.route 10,.route 10],.fork [.fork [.route 159],.route 40,
  .route 10],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 343) (.link 5 (.leaf 150) (.leaf 400))) (.leaf 6)) (.leaf 5))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 30) (.leaf 32)) (.link 4 (.leaf 145) (.leaf 276))) (.leaf 6)) (.leaf 5))]]],
  .route 40],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 145) (.leaf 9)) (.link 5 (.leaf 34) (.leaf 363))) (.leaf 6)) (.leaf 5))]]]]]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 87) (.leaf 359)) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 6)) (.leaf 5)),
  .route 40,.route 10,.route 10],.fork [.fork [.route 174,.route 159],.route 40,.route 10],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 145) (.leaf 6)) (.link 4 (.leaf 144) (.leaf 92))) (.leaf 6)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 145) (.leaf 6)) (.link 4 (.leaf 133) (.leaf 276))) (.leaf 6)) (.leaf 5))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 18) (.link 6 (.leaf 322) (.link 4 (.leaf 27) (.leaf 147)))) (.leaf 6)) (.leaf 5))]]]],
  .route 40],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 145) (.leaf 9)) (.link 5 (.leaf 14) (.leaf 381))) (.leaf 6)) (.leaf 5))]]]]]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 177) (.leaf 415)) (.leaf 13)) (.leaf 6)) (.leaf 5)),
  .fork [.route 174],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 87) (.leaf 32)) (.link 4 (.leaf 88) (.leaf 276))) (.leaf 6)) (.leaf 5))]]],
  .route 40,.route 10],reserve0,reserve0],reserve0,reserve0],.fork [.fork [.fork [.route 10,.route 10,.route 10],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 182) (.link 3 (.leaf 27) (.leaf 75))) (.leaf 27)) (.leaf 4)) (.leaf 5)),
  .fork [.route 176],.route 10,.route 10],.fork [.fork [.route 176,
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 153) (.leaf 27)) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 9)) (.leaf 4)) (.leaf 5))]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 367) (.link 4 (.leaf 328) (.leaf 47))) (.leaf 9)) (.leaf 4)) (.leaf 5))],
  .route 149],.route 10],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 328) (.leaf 147)) (.leaf 92)) (.leaf 9)) (.leaf 4)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 138) (.link 4 (.leaf 276) (.leaf 147))) (.leaf 9)) (.leaf 4)) (.leaf 5))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 36) (.leaf 27)) (.link 4 (.leaf 9) (.leaf 322))) (.leaf 9)) (.leaf 4)) (.leaf 5))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 56) (.leaf 9)) (.link 4 (.leaf 9) (.leaf 361))) (.leaf 9)) (.leaf 4)) (.leaf 5))]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 6 (.leaf 333) (.link 3 (.leaf 26) (.leaf 9))) (.leaf 381)) (.leaf 4)) (.leaf 5))]]]]]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 7 (.link 4 (.leaf 134) (.leaf 27)) (.leaf 372)) (.leaf 32)) (.leaf 4)) (.leaf 5))],
  .route 8,.route 8,.route 8],.fork [.fork [.route 178,.fork [.route 176],.route 93],.route 8,.route 8],reserve0,
  reserve0],.route 28,.route 28,.route 28],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 135) (.leaf 47)) (.link 4 (.leaf 4) (.leaf 32))) (.leaf 27)) (.leaf 4)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 328) (.leaf 27)) (.link 4 (.leaf 4) (.leaf 32))) (.leaf 27)) (.leaf 4)) (.leaf 5))]],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 298) (.link 8 (.link 4 (.leaf 133) (.leaf 47)) (.leaf 47))) (.leaf 4)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 328) (.leaf 47)) (.leaf 294)) (.leaf 32)) (.leaf 4)) (.leaf 5))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 296) (.link 4 (.leaf 96) (.leaf 276))) (.leaf 27)) (.leaf 4)) (.leaf 5))]]],
  .route 10,.route 10],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 4 (.link 0 (.leaf 135) (.leaf 92)) (.leaf 47)) (.leaf 123)) (.leaf 4)) (.leaf 5))],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 34) (.leaf 27)) (.leaf 423)) (.leaf 4)) (.leaf 4)) (.leaf 5)),
  .route 100],reserve0],reserve0,.route 10],.route 125,.route 125],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 396) (.link 4 (.leaf 47) (.leaf 92))) (.leaf 14)) (.leaf 4)) (.leaf 5)),
  .route 103],reserve0,.route 153],.route 8,.route 8],reserve0,.route 125],.route 5,.route 5],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 4 (.leaf 328) (.leaf 4)) (.link 7 (.leaf 423) (.leaf 4))) (.leaf 4)) (.leaf 5)),
  reserve0,reserve0],reserve0,reserve0],reserve0,.route 10],reserve0,.route 125],reserve0,.route 5],reserve0,
  reserve0],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 91) (.leaf 32)) (.leaf 402)) (.leaf 27)) (.leaf 5)) (.leaf 1)),
  .route 10,.route 10,.route 10],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 135) (.leaf 27)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 9)) (.leaf 5)) (.leaf 1))],
  .route 9,.route 9,.route 9],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 151) (.link 7 (.link 4 (.leaf 135) (.leaf 47)) (.leaf 47))) (.leaf 5)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 134) (.leaf 92)) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 9)) (.leaf 5)) (.leaf 1))],
  .route 94],.route 9,.route 9],reserve0,reserve0],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 170) (.link 4 (.leaf 134) (.leaf 47))) (.leaf 27)) (.leaf 5)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 7 (.link 4 (.leaf 321) (.leaf 27)) (.leaf 372)) (.leaf 32)) (.leaf 5)) (.leaf 1))]],
  .route 40,.route 10,.route 10],.route 33,.route 33,.route 33],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 350) (.link 4 (.leaf 47) (.leaf 92))) (.leaf 92)) (.leaf 5)) (.leaf 1)),
  .route 104],reserve0,.route 154],.route 40,.route 10],.route 33,.route 33],reserve0,reserve0],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 169) (.link 6 (.leaf 134) (.link 3 (.leaf 27) (.leaf 47)))) (.leaf 5)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 321) (.leaf 47)) (.link 4 (.leaf 4) (.leaf 32))) (.leaf 27)) (.leaf 5)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.leaf 154) (.link 4 (.leaf 91) (.leaf 276))) (.leaf 27)) (.leaf 5)) (.leaf 1))]]],
  .route 38,.route 10,.route 10],.fork [.fork [.fork [.route 87,.route 87],reserve0,.route 157],.route 9,
  .route 9],reserve0,reserve0],.route 60,.route 28,.route 28],.route 23,.route 4,.route 4],.route 0,.route 0,
  .route 0,
  .route 0]

theorem pass9x9x6 : verify book 64 [9,9,6] 6 24 plan9x9x6 = true := by decide +kernel

def plan9x9x5 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 5 (.link 0 (.leaf 112) (.leaf 112)) (.leaf 27)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 5)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 409) (.leaf 16)) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 5)) (.leaf 5))],
  .route 10,.route 10,.route 10],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 409) (.link 6 (.leaf 394) (.leaf 47))) (.leaf 5)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 153) (.link 4 (.leaf 27) (.leaf 96))) (.leaf 27)) (.leaf 9)) (.leaf 5))]],
  .fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 137) (.link 6 (.leaf 56) (.link 3 (.leaf 47) (.leaf 47)))) (.leaf 9)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 367) (.link 7 (.leaf 47) (.link 4 (.leaf 27) (.leaf 92)))) (.leaf 3)) (.leaf 5))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 112) (.link 0 (.leaf 276) (.link 3 (.leaf 27) (.leaf 46)))) (.leaf 9)) (.leaf 5))]]],
  .route 10,.route 10],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 151) (.link 7 (.leaf 47) (.link 4 (.leaf 47) (.leaf 92)))) (.leaf 3)) (.leaf 5))],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 318) (.leaf 416)) (.leaf 92)) (.leaf 5)) (.leaf 5)),
  reserve0],reserve0],reserve0,.route 10],reserve0,reserve0],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 409) (.link 6 (.leaf 395) (.leaf 47))) (.leaf 5)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 170) (.link 4 (.leaf 47) (.leaf 92))) (.leaf 27)) (.leaf 3)) (.leaf 5))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 170) (.link 4 (.leaf 27) (.leaf 276))) (.leaf 27)) (.leaf 3)) (.leaf 5))]]],
  .route 40,.route 10,.route 10],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.leaf 297) (.link 4 (.leaf 47) (.link 0 (.leaf 92) (.leaf 92)))) (.leaf 5)) (.leaf 5)),
  reserve0],reserve0,.route 159],.route 40,.route 10],reserve0,reserve0],.route 62,.route 62,.route 62],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 198) (.link 6 (.leaf 198) (.leaf 4))) (.leaf 3)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 409) (.link 6 (.leaf 396) (.leaf 47))) (.leaf 5)) (.leaf 5))],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 423) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 4)) (.leaf 5)) (.leaf 5)),
  reserve0],reserve0],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.leaf 298) (.link 4 (.leaf 47) (.link 0 (.leaf 92) (.leaf 92)))) (.leaf 5)) (.leaf 5)),
  reserve0],reserve0,reserve0],.route 10,.route 10],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 423) (.link 4 (.leaf 9) (.leaf 92))) (.leaf 4)) (.leaf 5)) (.leaf 5)),
  reserve0,reserve0],.route 126,.route 126],reserve0,.route 10],reserve0,reserve0],reserve0,.route 28,.route 28],
  reserve0,reserve0,reserve0],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 153) (.link 7 (.link 4 (.leaf 135) (.leaf 47)) (.leaf 47))) (.leaf 5)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 153) (.link 7 (.link 4 (.leaf 328) (.leaf 27)) (.leaf 47))) (.leaf 5)) (.leaf 1)),
  reserve0],reserve0,reserve0],.route 73,.route 10,.route 10],reserve0,reserve0,reserve0],reserve0,.route 62,
  .route 62],.route 57,.route 23,.route 4],.route 0,.route 0,
  .route 0]

theorem pass9x9x5 : verify book 64 [9,9,5] 5 25 plan9x9x5 = true := by decide +kernel

def plan9x9x4 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 153) (.link 7 (.leaf 47) (.link 4 (.leaf 47) (.leaf 92)))) (.leaf 3)) (.leaf 5)),
  reserve0],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 321) (.leaf 416)) (.leaf 92)) (.leaf 5)) (.leaf 5)),
  reserve0,reserve0],reserve0,reserve0],reserve0,.route 10,.route 10],reserve0,reserve0,reserve0],reserve0,
  .route 62,.route 62],reserve0,reserve0,reserve0],reserve0,.route 0,
  .route 0]

theorem pass9x9x4 : verify book 64 [9,9,4] 4 26 plan9x9x4 = true := by decide +kernel

def plan9x9x3 : Plan :=
  reserve0

theorem pass9x9x3 : verify book 64 [9,9,3] 3 27 plan9x9x3 = true := by decide +kernel

def plan9x9x2 : Plan :=
  reserve0

theorem pass9x9x2 : verify book 64 [9,9,2] 2 28 plan9x9x2 = true := by decide +kernel

def plan9x9x1 : Plan :=
  reserve0

theorem pass9x9x1 : verify book 64 [9,9,1] 1 29 plan9x9x1 = true := by decide +kernel

def plan9x9 : Plan :=
  .fork [plan9x9x9,plan9x9x8,plan9x9x7,plan9x9x6,plan9x9x5,plan9x9x4,plan9x9x3,plan9x9x2,plan9x9x1]

theorem pass9x9 : start book 9 9 plan9x9 = true := by
  refine verify_fork (by decide) ?_
  refine branches_step ?_ ?_
  · exact pass9x9x9
  refine branches_step ?_ ?_
  · exact pass9x9x8
  refine branches_step ?_ ?_
  · exact pass9x9x7
  refine branches_step ?_ ?_
  · exact pass9x9x6
  refine branches_step ?_ ?_
  · exact pass9x9x5
  refine branches_step ?_ ?_
  · exact pass9x9x4
  refine branches_step ?_ ?_
  · exact pass9x9x3
  refine branches_step ?_ ?_
  · exact pass9x9x2
  refine branches_step ?_ ?_
  · exact pass9x9x1
  exact branches_done

#print axioms pass9x9
end
end KiwiLean.S0047.FiniteCore.Prefix.FortyEight
