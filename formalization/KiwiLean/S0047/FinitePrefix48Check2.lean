import KiwiLean.S0047.FinitePrefixBranches
import KiwiLean.S0047.FinitePrefix48Book

namespace KiwiLean.S0047.FiniteCore.Prefix.FortyEight
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan7x7x7x7x7 : Plan :=
  .fork [.fork [.unit (.link 0 (.link 8 (.leaf 181) (.link 6 (.leaf 179) (.leaf 185))) (.leaf 9)),
  .fork [.unit (.link 0 (.link 8 (.leaf 181) (.link 6 (.leaf 179) (.link 3 (.leaf 9) (.leaf 27)))) (.leaf 9))],
  .fork [.unit (.link 0 (.link 8 (.link 7 (.link 4 (.leaf 358) (.leaf 9)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 32)) (.leaf 9)),
  .fork [.unit (.link 0 (.link 8 (.leaf 367) (.link 7 (.link 5 (.leaf 382) (.leaf 9)) (.leaf 47))) (.leaf 9))]],
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 145) (.leaf 27)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 9)) (.leaf 9)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 145) (.leaf 47)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 9)) (.leaf 9))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 382) (.leaf 92)) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 9)) (.leaf 9))]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.leaf 151) (.link 7 (.link 5 (.leaf 151) (.leaf 47)) (.leaf 47))) (.leaf 9)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 145) (.leaf 27)) (.link 4 (.leaf 9) (.leaf 92))) (.leaf 9)) (.leaf 9))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 151) (.link 4 (.leaf 358) (.leaf 276))) (.leaf 9)) (.leaf 9))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 343) (.link 4 (.leaf 324) (.leaf 322))) (.leaf 9)) (.leaf 9))]]]]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 393) (.link 4 (.leaf 16) (.leaf 32))) (.leaf 185)) (.leaf 6))],
  .fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 176) (.link 4 (.leaf 358) (.leaf 32))) (.leaf 27)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.leaf 382) (.link 7 (.link 5 (.leaf 385) (.leaf 9)) (.leaf 47))) (.leaf 6))]],
  .fork [.unit (.link 0 (.link 8 (.leaf 182) (.link 6 (.link 5 (.leaf 371) (.leaf 27)) (.leaf 27))) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 358) (.link 4 (.leaf 358) (.leaf 47))) (.leaf 32)) (.leaf 6))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 393) (.link 4 (.leaf 358) (.leaf 92))) (.leaf 9)) (.leaf 6))]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 409) (.leaf 27)) (.leaf 337)) (.leaf 9)) (.leaf 6))],
  .fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 333) (.link 4 (.leaf 9) (.leaf 16))) (.leaf 419)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 394) (.link 4 (.leaf 358) (.leaf 92))) (.leaf 9)) (.leaf 6))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 176) (.leaf 276)) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 9)) (.leaf 6))]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 400) (.link 4 (.leaf 318) (.leaf 9))) (.leaf 92)) (.leaf 6))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 394) (.link 4 (.leaf 318) (.leaf 276))) (.leaf 9)) (.leaf 6))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 343) (.link 4 (.leaf 358) (.leaf 322))) (.leaf 9)) (.leaf 6))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 343) (.link 4 (.leaf 318) (.leaf 361))) (.leaf 9)) (.leaf 6))]]]]]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 176) (.leaf 27)) (.leaf 372)) (.leaf 32)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 395) (.link 4 (.leaf 16) (.leaf 32))) (.leaf 185)) (.leaf 6))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 385) (.leaf 6)) (.leaf 185)) (.leaf 92)) (.leaf 6))]]],
  .fork [.unit (.link 0 (.link 8 (.leaf 170) (.link 7 (.link 5 (.leaf 387) (.leaf 27)) (.leaf 27))) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 338) (.link 5 (.leaf 409) (.leaf 27))) (.leaf 9)) (.leaf 6))],
  .fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 393) (.leaf 419)) (.leaf 293)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 393) (.link 4 (.leaf 359) (.leaf 92))) (.leaf 9)) (.leaf 6))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 393) (.link 4 (.leaf 319) (.leaf 276))) (.leaf 9)) (.leaf 6))]]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 297) (.link 5 (.leaf 415) (.leaf 27))) (.leaf 9)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 145) (.leaf 27)) (.link 4 (.leaf 32) (.leaf 92))) (.leaf 6)) (.leaf 6))]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 145) (.leaf 47)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 6)) (.leaf 6))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 394) (.link 4 (.leaf 319) (.leaf 276))) (.leaf 9)) (.leaf 6))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 382) (.leaf 322)) (.leaf 301)) (.leaf 9)) (.leaf 6))]]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 145) (.leaf 9)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 6)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 177) (.leaf 276)) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 9)) (.leaf 6))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 387) (.leaf 322)) (.leaf 301)) (.leaf 9)) (.leaf 6))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 289) (.link 4 (.leaf 358) (.leaf 361))) (.leaf 9)) (.leaf 6))]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 6 (.leaf 151) (.leaf 343)) (.link 5 (.leaf 6) (.leaf 381))) (.leaf 6))]]]]]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 177) (.leaf 27)) (.leaf 372)) (.leaf 32)) (.leaf 6))],
  .fork [.unit (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 331) (.leaf 6)) (.leaf 27)) (.leaf 419)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 325) (.leaf 92)) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 6)) (.leaf 6))]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 177) (.leaf 6)) (.leaf 184)) (.leaf 92)) (.leaf 6))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 393) (.link 4 (.leaf 98) (.leaf 276))) (.leaf 27)) (.leaf 6))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 393) (.link 4 (.leaf 16) (.leaf 322))) (.leaf 118)) (.leaf 6))]]]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 395) (.leaf 419)) (.leaf 293)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 395) (.link 4 (.leaf 359) (.leaf 92))) (.leaf 9)) (.leaf 6))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 279) (.leaf 276)) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 6)) (.leaf 6))]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 271) (.leaf 92)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 6)) (.leaf 6)),
  .rank],.rank],.rank],.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 177) (.leaf 6)) (.link 3 (.leaf 6) (.leaf 47))) (.leaf 92)) (.leaf 6))],
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 88) (.leaf 92)) (.link 4 (.leaf 32) (.leaf 92))) (.leaf 6)) (.leaf 6)),
  .rank],.rank],.rank,.rank],.rank,.rank],.rank,
  .rank]

theorem pass7x7x7x7x7 : verify book 62 [7,7,7,7,7] 7 13 plan7x7x7x7x7 = true := by decide +kernel

def plan7x7x7x7x6 : Plan :=
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 385) (.link 5 (.leaf 382) (.leaf 32))) (.leaf 27)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 6 (.leaf 181) (.leaf 16)) (.link 5 (.leaf 176) (.leaf 47))) (.leaf 4))]],
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 382) (.leaf 32)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 9)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 393) (.leaf 16)) (.link 3 (.leaf 9) (.leaf 47))) (.leaf 27)) (.leaf 4))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 393) (.leaf 92)) (.leaf 185)) (.leaf 9)) (.leaf 4))]]],
  .fork [.unit (.link 0 (.link 9 (.link 5 (.leaf 405) (.leaf 9)) (.link 6 (.leaf 32) (.link 3 (.leaf 9) (.leaf 27)))) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 398) (.leaf 27)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 9)) (.leaf 4))],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 385) (.leaf 415)) (.leaf 9)) (.leaf 9)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 385) (.leaf 416)) (.leaf 9)) (.leaf 9)) (.leaf 4))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 367) (.link 5 (.leaf 382) (.leaf 276))) (.leaf 9)) (.leaf 4))]]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 387) (.leaf 415)) (.leaf 9)) (.leaf 9)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 387) (.leaf 416)) (.leaf 9)) (.leaf 9)) (.leaf 4))]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 151) (.leaf 16)) (.link 4 (.leaf 47) (.leaf 92))) (.leaf 9)) (.leaf 4))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 151) (.leaf 276)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 9)) (.leaf 4))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 343) (.leaf 322)) (.leaf 185)) (.leaf 9)) (.leaf 4))]]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 151) (.leaf 92)) (.link 4 (.leaf 9) (.leaf 92))) (.leaf 9)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 400) (.leaf 324)) (.leaf 276)) (.leaf 9)) (.leaf 4))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 310) (.leaf 322)) (.link 4 (.leaf 9) (.leaf 32))) (.leaf 9)) (.leaf 4))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 333) (.link 5 (.leaf 367) (.leaf 361))) (.leaf 9)) (.leaf 4))]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 5 (.leaf 333) (.leaf 381)) (.link 6 (.leaf 9) (.leaf 346))) (.leaf 4))]]]]]]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 170) (.leaf 32)) (.leaf 402)) (.leaf 27)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 181) (.link 3 (.leaf 27) (.leaf 47))) (.leaf 27)) (.leaf 6)) (.leaf 4))],
  .fork [.unit (.link 0 (.link 9 (.leaf 199) (.link 5 (.leaf 311) (.leaf 176))) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 401) (.link 5 (.leaf 382) (.leaf 16))) (.leaf 27)) (.leaf 4))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 393) (.link 4 (.leaf 16) (.leaf 282))) (.leaf 276)) (.leaf 6))]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 182) (.link 3 (.leaf 27) (.leaf 47))) (.leaf 27)) (.leaf 6)) (.leaf 4))],
  .fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 325) (.link 5 (.leaf 400) (.leaf 47))) (.leaf 32)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 358) (.leaf 32)) (.link 5 (.leaf 27) (.leaf 109))) (.leaf 6)) (.leaf 4))]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 395) (.leaf 92)) (.leaf 185)) (.leaf 9)) (.leaf 4))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 368) (.link 5 (.leaf 382) (.leaf 276))) (.leaf 9)) (.leaf 4))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 378) (.leaf 9)) (.link 4 (.leaf 16) (.leaf 322))) (.leaf 6)) (.leaf 4))]]]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 289) (.leaf 47)) (.leaf 419)) (.leaf 9)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 343) (.link 3 (.leaf 27) (.leaf 47))) (.leaf 92)) (.leaf 6)) (.leaf 4))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 394) (.leaf 276)) (.leaf 372)) (.leaf 9)) (.leaf 4))]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 367) (.leaf 92)) (.link 4 (.leaf 6) (.leaf 92))) (.leaf 9)) (.leaf 4)),
  .rank],.rank],.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 365) (.link 3 (.leaf 47) (.leaf 47))) (.leaf 27)) (.leaf 6)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 359) (.leaf 32)) (.link 5 (.leaf 27) (.leaf 109))) (.leaf 6)) (.leaf 4))]],
  .fork [.unit (.link 0 (.link 9 (.leaf 199) (.link 5 (.leaf 311) (.leaf 177))) (.leaf 4)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 158) (.link 3 (.leaf 27) (.leaf 47))) (.leaf 92)) (.leaf 6)) (.leaf 4))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.link 5 (.leaf 338) (.leaf 359)) (.leaf 276)) (.leaf 32)) (.leaf 4))]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 385) (.leaf 423)) (.leaf 69)) (.leaf 4)),.rank],.rank],
  .rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 289) (.link 3 (.leaf 47) (.leaf 47))) (.leaf 92)) (.leaf 6)) (.leaf 4))],
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 279) (.leaf 92)) (.link 5 (.leaf 27) (.leaf 109))) (.leaf 6)) (.leaf 4)),
  .rank],.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 180) (.link 4 (.leaf 6) (.leaf 92))) (.link 4 (.leaf 6) (.leaf 92))) (.leaf 4)),
  .rank],.rank,.rank],.rank,.rank],.rank,.rank],.rank,
  .rank]

theorem pass7x7x7x7x6 : verify book 62 [7,7,7,7,6] 6 14 plan7x7x7x7x6 = true := by decide +kernel

def plan7x7x7x7x5 : Plan :=
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.leaf 159) (.link 7 (.link 4 (.leaf 4) (.leaf 32)) (.link 4 (.leaf 27) (.leaf 32)))) (.leaf 27)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 409) (.leaf 32)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 4)) (.leaf 4))],
  .fork [.unit (.link 0 (.link 9 (.leaf 269) (.link 7 (.leaf 415) (.link 4 (.leaf 16) (.leaf 27)))) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 7 (.link 5 (.leaf 298) (.leaf 92)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 32)) (.leaf 4))]],
  .fork [.fork [.unit (.link 0 (.link 9 (.leaf 290) (.link 7 (.leaf 47) (.link 6 (.leaf 92) (.leaf 184)))) (.leaf 4))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.link 5 (.leaf 382) (.leaf 282)) (.leaf 276)) (.leaf 32)) (.leaf 4))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 6 (.leaf 181) (.leaf 4)) (.link 5 (.leaf 176) (.leaf 330))) (.leaf 4))]]]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 326) (.link 5 (.leaf 400) (.leaf 47))) (.leaf 32)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 416) (.link 4 (.leaf 77) (.leaf 27))) (.leaf 27)) (.leaf 4))]],
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 290) (.leaf 47)) (.leaf 419)) (.leaf 9)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 296) (.leaf 32)) (.link 4 (.leaf 47) (.leaf 92))) (.leaf 9)) (.leaf 4))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 296) (.leaf 32)) (.link 4 (.leaf 27) (.leaf 276))) (.leaf 9)) (.leaf 4))]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 396) (.leaf 92)) (.leaf 185)) (.leaf 9)) (.leaf 4)),
  .rank],.rank],.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 415) (.link 4 (.leaf 9) (.leaf 92))) (.leaf 70)) (.leaf 4))],
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 396) (.leaf 92)) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 9)) (.leaf 4)),
  .rank],.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 64) (.leaf 47)) (.leaf 419)) (.leaf 27)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 409) (.leaf 32)) (.link 4 (.leaf 6) (.leaf 92))) (.leaf 4)) (.leaf 4))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.link 5 (.leaf 154) (.leaf 359)) (.leaf 276)) (.leaf 32)) (.leaf 4))]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 290) (.link 3 (.leaf 47) (.leaf 47))) (.leaf 92)) (.leaf 6)) (.leaf 4))],
  .fork [.unit (.link 0 (.link 9 (.link 7 (.link 5 (.leaf 298) (.leaf 92)) (.link 4 (.leaf 6) (.leaf 92))) (.leaf 32)) (.leaf 4)),
  .rank],.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.leaf 262) (.link 6 (.leaf 422) (.link 3 (.leaf 4) (.leaf 47)))) (.leaf 4)),
  .rank],.rank,.rank],.rank,.rank],.rank,.rank],.route 5,.route 5,
  .route 5]

theorem pass7x7x7x7x5 : verify book 62 [7,7,7,7,5] 5 15 plan7x7x7x7x5 = true := by decide +kernel

def plan7x7x7x7x4 : Plan :=
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.leaf 199) (.link 5 (.leaf 415) (.leaf 21))) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 415) (.link 4 (.leaf 21) (.leaf 92))) (.leaf 27)) (.leaf 4))],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 423) (.link 4 (.leaf 4) (.link 0 (.leaf 27) (.leaf 32)))) (.leaf 4)) (.leaf 4)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 9 (.leaf 263) (.link 6 (.leaf 422) (.link 3 (.leaf 4) (.leaf 47)))) (.leaf 4)),
  .rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 423) (.link 4 (.leaf 4) (.link 0 (.leaf 9) (.leaf 92)))) (.leaf 4)) (.leaf 4)),
  .rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank],.rank,.route 5,
  .route 5]

theorem pass7x7x7x7x4 : verify book 62 [7,7,7,7,4] 4 16 plan7x7x7x7x4 = true := by decide +kernel

def plan7x7x7x7x3 : Plan :=
  .rank

theorem pass7x7x7x7x3 : verify book 62 [7,7,7,7,3] 3 17 plan7x7x7x7x3 = true := by decide +kernel

def plan7x7x7x7x2 : Plan :=
  .rank

theorem pass7x7x7x7x2 : verify book 62 [7,7,7,7,2] 2 18 plan7x7x7x7x2 = true := by decide +kernel

def plan7x7x7x7x1 : Plan :=
  .rank

theorem pass7x7x7x7x1 : verify book 62 [7,7,7,7,1] 1 19 plan7x7x7x7x1 = true := by decide +kernel

def plan7x7x7x7 : Plan :=
  .fork [plan7x7x7x7x7,plan7x7x7x7x6,plan7x7x7x7x5,plan7x7x7x7x4,plan7x7x7x7x3,plan7x7x7x7x2,plan7x7x7x7x1]

theorem pass7x7x7x7 : verify book 63 [7,7,7,7] 7 20 plan7x7x7x7 = true := by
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
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 5 (.link 0 (.leaf 176) (.leaf 32)) (.leaf 27)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.leaf 382) (.link 5 (.link 0 (.leaf 382) (.leaf 47)) (.leaf 32))) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 6 (.leaf 393) (.leaf 385)) (.link 5 (.leaf 16) (.leaf 109))) (.leaf 1))]]],
  .fork [.unit (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 291) (.leaf 32)) (.leaf 402)) (.leaf 27)) (.leaf 9)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 181) (.link 3 (.leaf 27) (.leaf 47))) (.leaf 27)) (.leaf 9)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 378) (.link 4 (.leaf 9) (.leaf 16))) (.leaf 419)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 385) (.leaf 92)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 9)) (.leaf 1))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 382) (.link 5 (.leaf 382) (.leaf 276))) (.leaf 9)) (.leaf 1))]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 182) (.link 3 (.leaf 27) (.leaf 47))) (.leaf 27)) (.leaf 9)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 371) (.leaf 198)) (.leaf 27)) (.leaf 9)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 367) (.link 5 (.leaf 416) (.leaf 27))) (.leaf 9)) (.leaf 1))]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 385) (.leaf 400)) (.leaf 92)) (.leaf 9)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 176) (.leaf 32)) (.link 4 (.leaf 9) (.leaf 276))) (.leaf 9)) (.leaf 1))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 382) (.leaf 16)) (.link 4 (.leaf 9) (.leaf 322))) (.leaf 9)) (.leaf 1))]]]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 198) (.leaf 47)) (.leaf 337)) (.leaf 9)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 343) (.link 3 (.leaf 27) (.leaf 47))) (.leaf 92)) (.leaf 9)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 239) (.leaf 276)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 9)) (.leaf 9))]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 5 (.link 0 (.leaf 151) (.leaf 371)) (.leaf 92)) (.leaf 92)) (.leaf 1)),
  .rank],.rank],.rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 5 (.leaf 365) (.leaf 32)) (.link 4 (.leaf 27) (.link 0 (.leaf 32) (.leaf 32)))) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 409) (.link 4 (.leaf 311) (.leaf 27))) (.leaf 27)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 198) (.leaf 6)) (.leaf 185)) (.leaf 27)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 382) (.leaf 32)) (.link 4 (.leaf 32) (.leaf 92))) (.leaf 6)) (.leaf 1))]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.link 5 (.leaf 385) (.leaf 47)) (.leaf 92)) (.link 4 (.leaf 6) (.leaf 16))) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.link 5 (.leaf 338) (.leaf 382)) (.leaf 276)) (.leaf 32)) (.leaf 1))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 6 (.leaf 338) (.leaf 179)) (.link 5 (.leaf 16) (.leaf 330))) (.leaf 1))]]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 365) (.link 3 (.leaf 47) (.leaf 47))) (.leaf 27)) (.leaf 9)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 368) (.link 5 (.leaf 416) (.leaf 27))) (.leaf 9)) (.leaf 1))]],
  .fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 338) (.link 6 (.leaf 198) (.leaf 47))) (.leaf 9)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 398) (.leaf 27)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 6)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.link 5 (.leaf 371) (.leaf 359)) (.leaf 276)) (.leaf 32)) (.leaf 1))]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 367) (.leaf 92)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 6)) (.leaf 1)),
  .rank],.rank],.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 333) (.leaf 92)) (.leaf 419)) (.leaf 6)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 151) (.leaf 92)) (.link 4 (.leaf 32) (.leaf 92))) (.leaf 6)) (.leaf 1)),
  .rank],.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 409) (.leaf 6)) (.leaf 419)) (.leaf 6)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 409) (.link 4 (.leaf 92) (.leaf 73))) (.leaf 27)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 270) (.leaf 32)) (.link 4 (.leaf 32) (.leaf 276))) (.leaf 6)) (.leaf 6))]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 198) (.link 4 (.leaf 16) (.leaf 101))) (.leaf 92)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 368) (.leaf 92)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 6)) (.leaf 1)),
  .rank],.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 401) (.link 5 (.leaf 177) (.leaf 92))) (.leaf 9)) (.leaf 1)),
  .rank],.rank,.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 425) (.link 4 (.leaf 92) (.leaf 98))) (.leaf 6)) (.leaf 1)),
  .rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 6 (.leaf 412) (.leaf 27)) (.link 5 (.leaf 32) (.link 3 (.leaf 4) (.leaf 27)))) (.leaf 1))],
  .fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 198) (.link 6 (.leaf 4) (.leaf 402))) (.leaf 27)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 383) (.leaf 402)) (.leaf 27)) (.leaf 27)) (.leaf 1))]],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 173) (.leaf 47)) (.leaf 419)) (.leaf 4)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 7 (.link 5 (.leaf 382) (.link 3 (.leaf 4) (.leaf 47))) (.leaf 92)) (.leaf 32)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.link 5 (.leaf 154) (.leaf 382)) (.leaf 276)) (.leaf 32)) (.leaf 1))]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 5 (.link 0 (.leaf 298) (.leaf 385)) (.leaf 92)) (.leaf 92)) (.leaf 1)),
  .rank],.rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 174) (.leaf 47)) (.leaf 419)) (.leaf 4)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 159) (.link 3 (.leaf 27) (.leaf 47))) (.leaf 92)) (.leaf 9)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 387) (.leaf 32)) (.link 4 (.leaf 4) (.leaf 276))) (.leaf 27)) (.leaf 1))]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 9 (.link 5 (.leaf 367) (.leaf 415)) (.leaf 92)) (.leaf 4)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 9 (.link 6 (.leaf 371) (.leaf 422)) (.leaf 27)) (.leaf 4)) (.leaf 1)),
  .rank],.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 9 (.link 6 (.leaf 422) (.leaf 47)) (.leaf 337)) (.leaf 4)) (.leaf 1)),
  .rank],.rank,.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 175) (.leaf 47)) (.leaf 419)) (.leaf 4)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 9 (.link 6 (.leaf 401) (.leaf 415)) (.leaf 27)) (.leaf 4)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 9 (.link 6 (.leaf 401) (.leaf 416)) (.leaf 27)) (.leaf 4)) (.leaf 1)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 9 (.leaf 338) (.link 6 (.leaf 422) (.leaf 47))) (.leaf 4)) (.leaf 1)),
  .rank],.rank,.rank],.rank,.rank],.route 6,.route 6,.route 6],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 6 (.leaf 198) (.leaf 92)) (.link 5 (.leaf 35) (.leaf 59))) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 9 (.link 6 (.leaf 422) (.link 3 (.leaf 4) (.leaf 47))) (.leaf 27)) (.leaf 4)) (.leaf 1)),
  .rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 423) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 35)) (.leaf 1)),
  .rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank,.rank],.rank,.route 5,.route 5],.route 4,.route 4,
  .route 4]

theorem pass7x7x7x6 : verify book 63 [7,7,7,6] 6 21 plan7x7x7x6 = true := by decide +kernel

def plan7x7x7x5 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 409) (.link 4 (.leaf 312) (.leaf 27))) (.leaf 27)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 416) (.link 4 (.leaf 270) (.leaf 32))) (.leaf 27)) (.leaf 1))]],
  .fork [.unit (.link 0 (.link 9 (.leaf 315) (.link 7 (.leaf 409) (.link 4 (.leaf 16) (.leaf 47)))) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 409) (.leaf 32)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 1)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 82) (.leaf 1)) (.link 4 (.leaf 32) (.leaf 276))) (.leaf 27)) (.leaf 27))]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 382) (.leaf 415)) (.leaf 92)) (.leaf 1)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 382) (.leaf 416)) (.leaf 92)) (.leaf 1)) (.leaf 1)),
  .rank],.rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 198) (.leaf 47)) (.link 3 (.leaf 1) (.leaf 47))) (.leaf 9)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 364) (.link 3 (.leaf 47) (.leaf 47))) (.leaf 32)) (.leaf 9)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 416) (.link 3 (.leaf 1) (.leaf 27))) (.leaf 92)) (.leaf 9)) (.leaf 1)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 358) (.leaf 92)) (.link 5 (.leaf 59) (.leaf 92))) (.leaf 1)) (.leaf 1)),
  .rank],.rank,.rank],.rank,.rank],.route 7,.route 7,.route 7],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 334) (.leaf 92)) (.leaf 419)) (.leaf 6)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 359) (.leaf 92)) (.link 5 (.leaf 59) (.leaf 92))) (.leaf 1)) (.leaf 1)),
  .rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 319) (.leaf 92)) (.link 5 (.leaf 109) (.leaf 92))) (.leaf 1)) (.leaf 1)),
  .rank,.rank],.rank,.rank],.rank,.rank],.rank,.route 7,.route 7],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 9 (.link 5 (.leaf 369) (.leaf 415)) (.leaf 92)) (.leaf 4)) (.leaf 1)),
  .rank],
  .fork [.unit (.link 0 (.link 9 (.link 9 (.link 5 (.leaf 369) (.leaf 416)) (.leaf 92)) (.leaf 4)) (.leaf 1)),
  .rank,.rank],.rank,.rank],.rank,.rank,.rank],.rank,.route 7,.route 7],.rank,.rank,.rank],.route 3,.route 3,
  .route 3]

theorem pass7x7x7x5 : verify book 63 [7,7,7,5] 5 22 plan7x7x7x5 = true := by decide +kernel

def plan7x7x7x4 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 360) (.leaf 92)) (.link 5 (.leaf 59) (.leaf 92))) (.leaf 1)) (.leaf 1)),
  .rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.route 7,.route 7],.rank,.rank,.rank],.rank,.route 3,
  .route 3]

theorem pass7x7x7x4 : verify book 63 [7,7,7,4] 4 23 plan7x7x7x4 = true := by decide +kernel

def plan7x7x7x3 : Plan :=
  reserve0

theorem pass7x7x7x3 : verify book 63 [7,7,7,3] 3 24 plan7x7x7x3 = true := by decide +kernel

def plan7x7x7x2 : Plan :=
  .route 21

theorem pass7x7x7x2 : verify book 63 [7,7,7,2] 2 25 plan7x7x7x2 = true := by decide +kernel

def plan7x7x7x1 : Plan :=
  .route 21

theorem pass7x7x7x1 : verify book 63 [7,7,7,1] 1 26 plan7x7x7x1 = true := by decide +kernel

def plan7x7x7 : Plan :=
  .fork [plan7x7x7x7,plan7x7x7x6,plan7x7x7x5,plan7x7x7x4,plan7x7x7x3,plan7x7x7x2,plan7x7x7x1]

theorem pass7x7x7 : verify book 64 [7,7,7] 7 27 plan7x7x7 = true := by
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

def plan7x7x6x6 : Plan :=
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 91) (.leaf 32)) (.leaf 185)) (.leaf 27)) (.leaf 32)),
  .fork [.unit (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 134) (.leaf 16)) (.leaf 185)) (.leaf 27)) (.leaf 32))],
  .fork [.unit (.link 0 (.leaf 378) (.link 6 (.link 0 (.leaf 137) (.leaf 184)) (.leaf 47))),
  .fork [.unit (.link 0 (.link 7 (.leaf 56) (.link 8 (.leaf 185) (.link 4 (.leaf 16) (.leaf 92)))) (.leaf 32))]],
  .fork [.fork [.fork [.unit (.link 0 (.leaf 378) (.link 6 (.leaf 51) (.link 0 (.leaf 276) (.leaf 185))))]]]],
  .fork [.unit (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 91) (.leaf 27)) (.link 4 (.leaf 9) (.leaf 32))) (.leaf 27)) (.leaf 32)),
  .fork [.unit (.link 0 (.link 8 (.link 7 (.link 4 (.leaf 135) (.leaf 27)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 32)) (.leaf 9))],
  .fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 382) (.link 4 (.leaf 133) (.leaf 47))) (.leaf 27)) (.leaf 9)),
  .fork [.unit (.link 0 (.link 8 (.link 7 (.link 4 (.leaf 56) (.leaf 92)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 32)) (.leaf 9))]],
  .fork [.fork [.unit (.link 0 (.link 8 (.leaf 45) (.link 7 (.leaf 382) (.link 4 (.leaf 47) (.leaf 92)))) (.leaf 9))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 62) (.leaf 276)) (.leaf 185)) (.leaf 27)) (.leaf 9))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.leaf 26) (.link 8 (.link 6 (.leaf 181) (.leaf 185)) (.leaf 330)))]]]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 134) (.leaf 32)) (.link 4 (.leaf 32) (.leaf 47))) (.leaf 9)) (.leaf 9)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 146) (.leaf 27)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 9)) (.leaf 9))]],
  .fork [.unit (.link 0 (.link 8 (.leaf 199) (.link 5 (.leaf 138) (.leaf 367))) (.leaf 9)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 146) (.leaf 47)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 9)) (.leaf 9))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 91) (.leaf 276)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 9)) (.leaf 9))]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 150) (.leaf 92)) (.leaf 185)) (.leaf 9)) (.leaf 9)),
  .rank],.rank],.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.link 4 (.leaf 135) (.leaf 47)) (.leaf 324)) (.leaf 92)) (.leaf 9))],
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 150) (.leaf 92)) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 9)) (.leaf 9)),
  .rank],.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 116) (.leaf 47)) (.leaf 27)) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 6))],
  .fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 138) (.link 4 (.leaf 32) (.leaf 47))) (.link 4 (.leaf 16) (.leaf 32))) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 153) (.link 4 (.leaf 27) (.leaf 32))) (.link 4 (.leaf 16) (.leaf 32))) (.leaf 6))]],
  .fork [.unit (.link 0 (.leaf 274) (.link 7 (.leaf 199) (.link 5 (.leaf 6) (.leaf 178)))),
  .fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 382) (.link 4 (.leaf 146) (.leaf 47))) (.leaf 27)) (.leaf 6))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 382) (.link 4 (.leaf 91) (.leaf 276))) (.leaf 27)) (.leaf 6))]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.leaf 56) (.link 5 (.leaf 92) (.link 0 (.leaf 92) (.leaf 178)))) (.leaf 6)),
  .rank],.rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 6 (.leaf 133) (.link 3 (.leaf 27) (.leaf 47))) (.link 5 (.leaf 9) (.leaf 59))) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 133) (.leaf 27)) (.link 4 (.leaf 32) (.leaf 92))) (.leaf 9)) (.leaf 6))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 79) (.leaf 27)) (.link 4 (.leaf 32) (.leaf 276))) (.leaf 9)) (.leaf 6))]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 133) (.leaf 47)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 9)) (.leaf 6))],
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 144) (.leaf 27)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 9)) (.leaf 6)),
  .rank],.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 133) (.leaf 9)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 9)) (.leaf 6)),
  .rank],.rank,.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 6 (.leaf 133) (.link 3 (.leaf 47) (.leaf 47))) (.link 5 (.leaf 6) (.leaf 59))) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 177) (.link 4 (.leaf 135) (.leaf 92))) (.leaf 27)) (.leaf 6))],
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 328) (.leaf 92)) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 6)) (.leaf 6)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 146) (.leaf 47)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 6)) (.leaf 6)),
  .rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 146) (.leaf 9)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 6)) (.leaf 6)),
  .rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 415) (.link 4 (.leaf 79) (.leaf 27))) (.leaf 27)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 416) (.link 4 (.leaf 79) (.leaf 27))) (.leaf 27)) (.leaf 4))]],
  .fork [.unit (.link 0 (.link 9 (.leaf 134) (.link 7 (.leaf 415) (.link 4 (.leaf 16) (.leaf 27)))) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.leaf 134) (.link 7 (.leaf 416) (.link 4 (.leaf 16) (.leaf 27)))) (.leaf 4))],
  .fork [.fork [.unit (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 91) (.leaf 276)) (.leaf 294)) (.leaf 27)) (.leaf 32))]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.leaf 138) (.link 7 (.leaf 47) (.link 6 (.leaf 92) (.leaf 184)))) (.leaf 4))],
  .fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 385) (.link 5 (.leaf 153) (.leaf 92))) (.leaf 27)) (.leaf 4)),
  .rank],.rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 138) (.leaf 47)) (.leaf 419)) (.leaf 9)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 335) (.leaf 27)) (.leaf 419)) (.leaf 9)) (.leaf 4))],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 143) (.leaf 92)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 9)) (.leaf 4)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 153) (.leaf 16)) (.link 4 (.leaf 47) (.leaf 92))) (.leaf 9)) (.leaf 4)),
  .rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 143) (.leaf 92)) (.link 4 (.leaf 9) (.leaf 92))) (.leaf 9)) (.leaf 4)),
  .rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 138) (.link 3 (.leaf 47) (.leaf 47))) (.leaf 92)) (.leaf 6)) (.leaf 4))],
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 328) (.leaf 92)) (.link 5 (.leaf 27) (.leaf 59))) (.leaf 6)) (.leaf 4)),
  .rank],.rank,.rank],.route 8,.route 8,.route 8],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 5 (.leaf 153) (.leaf 59)) (.link 6 (.leaf 396) (.leaf 47))) (.leaf 4)),
  .rank],
  .fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 328) (.link 5 (.leaf 154) (.leaf 92))) (.leaf 92)) (.leaf 4)),
  .rank,.rank],.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.route 5,.route 5],.rank,.rank,
  .rank]

theorem pass7x7x6x6 : verify book 63 [7,7,6,6] 6 22 plan7x7x6x6 = true := by decide +kernel

def plan7x7x6x5 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 409) (.link 4 (.leaf 133) (.leaf 47))) (.leaf 27)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 409) (.link 4 (.leaf 144) (.leaf 27))) (.leaf 27)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 8 (.leaf 112) (.link 7 (.leaf 32) (.link 4 (.leaf 283) (.leaf 276)))) (.leaf 27))]]],
  .fork [.unit (.link 0 (.link 9 (.leaf 56) (.link 8 (.leaf 198) (.leaf 419))) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 415) (.link 4 (.leaf 51) (.leaf 92))) (.leaf 27)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 416) (.link 4 (.leaf 51) (.leaf 92))) (.leaf 27)) (.leaf 1)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 5 (.link 0 (.leaf 138) (.leaf 178)) (.leaf 92)) (.leaf 92)) (.leaf 1)),
  .rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 138) (.link 3 (.leaf 47) (.leaf 47))) (.leaf 92)) (.leaf 9)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 134) (.leaf 32)) (.leaf 423)) (.leaf 9)) (.leaf 1)),
  .rank],.rank,.rank],.route 9,.route 9,.route 9],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 335) (.leaf 92)) (.leaf 419)) (.leaf 6)) (.leaf 1)),
  .rank],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 143) (.leaf 92)) (.link 4 (.leaf 32) (.leaf 92))) (.leaf 6)) (.leaf 1)),
  .rank,.rank],.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 5 (.link 0 (.leaf 153) (.link 3 (.leaf 4) (.leaf 47))) (.leaf 92)) (.leaf 92)) (.leaf 1)),
  .rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.route 4,
  .route 4]

theorem pass7x7x6x5 : verify book 63 [7,7,6,5] 5 23 plan7x7x6x5 = true := by decide +kernel

def plan7x7x6x4 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 321) (.leaf 92)) (.link 5 (.leaf 109) (.leaf 92))) (.leaf 1)) (.leaf 1)),
  .rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.route 7,.route 7],.rank,.rank,.rank],.rank,
  .route 3,
  .route 3]

theorem pass7x7x6x4 : verify book 63 [7,7,6,4] 4 24 plan7x7x6x4 = true := by decide +kernel

def plan7x7x6x3 : Plan :=
  reserve0

theorem pass7x7x6x3 : verify book 63 [7,7,6,3] 3 25 plan7x7x6x3 = true := by decide +kernel

def plan7x7x6x2 : Plan :=
  .route 19

theorem pass7x7x6x2 : verify book 63 [7,7,6,2] 2 26 plan7x7x6x2 = true := by decide +kernel

def plan7x7x6x1 : Plan :=
  .route 19

theorem pass7x7x6x1 : verify book 63 [7,7,6,1] 1 27 plan7x7x6x1 = true := by decide +kernel

def plan7x7x6 : Plan :=
  .fork [plan7x7x6x6,plan7x7x6x5,plan7x7x6x4,plan7x7x6x3,plan7x7x6x2,plan7x7x6x1]

theorem pass7x7x6 : verify book 64 [7,7,6] 6 28 plan7x7x6 = true := by
  refine verify_fork (by decide) ?_
  refine branches_step ?_ ?_
  · exact pass7x7x6x6
  refine branches_step ?_ ?_
  · exact pass7x7x6x5
  refine branches_step ?_ ?_
  · exact pass7x7x6x4
  refine branches_step ?_ ?_
  · exact pass7x7x6x3
  refine branches_step ?_ ?_
  · exact pass7x7x6x2
  refine branches_step ?_ ?_
  · exact pass7x7x6x1
  exact branches_done

def plan7x7x5 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 7 (.leaf 135) (.link 7 (.link 4 (.leaf 135) (.leaf 47)) (.leaf 47))) (.leaf 32)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 198) (.link 4 (.leaf 32) (.leaf 92))) (.leaf 27)) (.leaf 5))],
  .fork [.unit (.link 0 (.link 7 (.link 7 (.link 4 (.leaf 328) (.leaf 27)) (.leaf 96)) (.leaf 92)) (.leaf 32)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.leaf 62) (.link 7 (.link 7 (.link 4 (.leaf 135) (.leaf 47)) (.leaf 47)) (.leaf 92)))],
  .fork [.unit (.link 0 (.link 7 (.leaf 328) (.link 7 (.link 4 (.leaf 56) (.leaf 92)) (.leaf 47))) (.leaf 32)),
  .rank],.rank,.rank],.route 10,.route 10,.route 10],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 6 (.leaf 198) (.leaf 9)) (.link 5 (.leaf 109) (.leaf 92))) (.leaf 5)),
  .rank],.fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 394) (.leaf 423)) (.leaf 92)) (.leaf 5)),.rank,.rank],
  .rank,.rank],.rank,.route 10,.route 10],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 395) (.leaf 423)) (.leaf 92)) (.leaf 5)),
  .rank,.rank],.rank,.rank,.rank],.rank,.route 10,.route 10],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 396) (.leaf 423)) (.leaf 92)) (.leaf 5)),
  .rank,.rank,.rank],.rank,.rank,.rank],.rank,.route 10,.route 10],.rank,.rank,.rank],.rank,.route 28,.route 28],
  .rank,.rank,.rank],reserve1,.route 0,.route 0,
  .route 0]

theorem pass7x7x5 : verify book 64 [7,7,5] 5 29 plan7x7x5 = true := by decide +kernel

def plan7x7x4 : Plan :=
  reserve0

theorem pass7x7x4 : verify book 64 [7,7,4] 4 30 plan7x7x4 = true := by decide +kernel

def plan7x7x3 : Plan :=
  reserve0

theorem pass7x7x3 : verify book 64 [7,7,3] 3 31 plan7x7x3 = true := by decide +kernel

def plan7x7x2 : Plan :=
  reserve0

theorem pass7x7x2 : verify book 64 [7,7,2] 2 32 plan7x7x2 = true := by decide +kernel

def plan7x7x1 : Plan :=
  reserve0

theorem pass7x7x1 : verify book 64 [7,7,1] 1 33 plan7x7x1 = true := by decide +kernel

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
end KiwiLean.S0047.FiniteCore.Prefix.FortyEight
