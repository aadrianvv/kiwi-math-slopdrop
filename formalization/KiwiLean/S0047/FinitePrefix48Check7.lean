import KiwiLean.S0047.FinitePrefixBranches
import KiwiLean.S0047.FinitePrefix48Book

namespace KiwiLean.S0047.FiniteCore.Prefix.FortyEight
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan9x7x7x7x7 : Plan :=
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 179) (.leaf 184)) (.leaf 345)) (.leaf 9)) (.leaf 0)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 179) (.link 3 (.leaf 9) (.leaf 27))) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 9)) (.leaf 0)) (.leaf 0))],
  .fork [.route 14,
  .fork [.unit (.link 0 (.link 0 (.link 9 (.leaf 367) (.link 7 (.link 6 (.leaf 343) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 47))) (.leaf 0)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 318) (.leaf 9)) (.link 5 (.leaf 109) (.leaf 337))) (.leaf 9)) (.leaf 0)) (.leaf 0))]]]],
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.leaf 331) (.link 5 (.leaf 378) (.leaf 178))) (.leaf 9)) (.leaf 0)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 6 (.link 5 (.leaf 371) (.leaf 9)) (.leaf 185)) (.leaf 27)) (.leaf 6)) (.leaf 0)) (.leaf 0))],
  .fork [.route 14,
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.leaf 268) (.link 5 (.leaf 385) (.leaf 400))) (.leaf 9)) (.leaf 0)) (.leaf 0))]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 0 (.link 3 (.leaf 262) (.leaf 47)) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 27)) (.leaf 9)) (.leaf 0)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 333) (.leaf 151)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 6)) (.leaf 0)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 343) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 276)) (.leaf 293)) (.leaf 0)) (.leaf 0))]]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 179) (.leaf 185)) (.leaf 122)) (.leaf 27)) (.leaf 0)) (.leaf 0))],
  .fork [.route 14,
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 158) (.leaf 395)) (.leaf 185)) (.leaf 9)) (.leaf 0)) (.leaf 0))]],
  .fork [.route 14,
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.leaf 297) (.link 6 (.link 5 (.leaf 371) (.leaf 27)) (.leaf 47))) (.leaf 6)) (.leaf 0)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 145) (.leaf 6)) (.link 5 (.leaf 385) (.leaf 92))) (.leaf 6)) (.leaf 0)) (.leaf 0))]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 145) (.leaf 6)) (.link 5 (.leaf 415) (.leaf 9))) (.leaf 6)) (.leaf 0)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 145) (.leaf 6)) (.link 5 (.leaf 416) (.leaf 9))) (.leaf 6)) (.leaf 0)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 265) (.leaf 16)) (.link 4 (.leaf 262) (.leaf 276))) (.leaf 9)) (.leaf 0)) (.leaf 0))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 145) (.leaf 6)) (.link 5 (.leaf 337) (.leaf 330))) (.leaf 6)) (.leaf 0)) (.leaf 0))]]]]]],
  .fork [.fork [.route 14,
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 382) (.link 4 (.leaf 47) (.leaf 101))) (.leaf 27)) (.leaf 6)) (.leaf 0)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 88) (.leaf 16)) (.link 5 (.leaf 385) (.leaf 92))) (.leaf 6)) (.leaf 0)) (.leaf 0))]]],
  .fork [.fork [.route 14],
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 88) (.leaf 16)) (.link 5 (.leaf 415) (.leaf 9))) (.leaf 6)) (.leaf 0)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 88) (.leaf 16)) (.link 5 (.leaf 416) (.leaf 9))) (.leaf 6)) (.leaf 0)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 176) (.leaf 276)) (.link 4 (.leaf 6) (.leaf 101))) (.leaf 9)) (.leaf 0)) (.leaf 0))]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 113) (.leaf 109)) (.link 3 (.leaf 9) (.link 0 (.leaf 9) (.leaf 47)))) (.leaf 6)) (.leaf 0)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 265) (.leaf 32)) (.link 4 (.leaf 264) (.leaf 276))) (.leaf 6)) (.leaf 0)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 76) (.leaf 16)) (.link 4 (.leaf 310) (.leaf 322))) (.leaf 6)) (.leaf 0)) (.leaf 0))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 145) (.leaf 6)) (.link 5 (.leaf 297) (.leaf 363))) (.leaf 6)) (.leaf 0)) (.leaf 0))]]]]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 6 (.leaf 76) (.link 6 (.leaf 101) (.link 3 (.leaf 47) (.leaf 47)))) (.leaf 27)) (.leaf 0)) (.leaf 0)),
  .route 14],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 325) (.leaf 92)) (.link 5 (.leaf 59) (.leaf 118))) (.leaf 6)) (.leaf 0)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 7 (.leaf 359) (.link 5 (.leaf 331) (.leaf 122))) (.leaf 276)) (.leaf 0)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 76) (.leaf 16)) (.link 4 (.leaf 311) (.leaf 322))) (.leaf 6)) (.leaf 0)) (.leaf 0))]]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 264) (.leaf 92)) (.link 4 (.leaf 84) (.leaf 92))) (.leaf 6)) (.leaf 0)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 279) (.leaf 276)) (.link 5 (.leaf 59) (.leaf 118))) (.leaf 6)) (.leaf 0)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 76) (.leaf 32)) (.link 4 (.leaf 265) (.leaf 322))) (.leaf 6)) (.leaf 0)) (.leaf 0))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 331) (.leaf 363)) (.link 3 (.leaf 6) (.link 0 (.leaf 6) (.leaf 9)))) (.leaf 6)) (.leaf 0)) (.leaf 0))]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.leaf 268) (.link 5 (.leaf 122) (.link 0 (.leaf 293) (.leaf 381)))) (.leaf 0)) (.leaf 0))]]]]]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 88) (.leaf 276)) (.link 5 (.leaf 122) (.leaf 109))) (.leaf 6)) (.leaf 0)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 113) (.leaf 177)) (.leaf 322)) (.leaf 94)) (.leaf 0)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 76) (.leaf 32)) (.link 4 (.leaf 76) (.leaf 361))) (.leaf 6)) (.leaf 0)) (.leaf 0))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 6 (.link 5 (.leaf 338) (.leaf 6)) (.leaf 392)) (.link 3 (.leaf 6) (.leaf 433))) (.leaf 0)) (.leaf 0))]]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 76) (.leaf 399)) (.link 4 (.leaf 6) (.leaf 434))) (.leaf 9)) (.leaf 0)) (.leaf 0))]]]]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 88) (.leaf 98)) (.link 5 (.leaf 6) (.leaf 407))) (.leaf 6)) (.leaf 0)) (.leaf 0))]]]]]]]]]]]

theorem pass9x7x7x7x7 : verify book 62 [9,7,7,7,7] 7 11 plan9x7x7x7x7 = true := by decide +kernel

def plan9x7x7x7x6 : Plan :=
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.leaf 173) (.link 5 (.leaf 382) (.link 5 (.leaf 4) (.leaf 178)))) (.leaf 0)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 358) (.leaf 16)) (.leaf 185)) (.leaf 27)) (.leaf 4)) (.leaf 0)) (.leaf 0))],
  .fork [.route 14,
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 7 (.link 5 (.leaf 176) (.leaf 47)) (.link 6 (.leaf 16) (.link 3 (.leaf 9) (.leaf 9)))) (.leaf 4)) (.leaf 0)) (.leaf 0))]],
  .fork [.route 14,
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 318) (.leaf 47)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 9)) (.leaf 4)) (.leaf 0)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 318) (.leaf 92)) (.leaf 185)) (.leaf 9)) (.leaf 4)) (.leaf 0)) (.leaf 0))]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 9 (.link 4 (.leaf 318) (.leaf 47)) (.link 5 (.leaf 151) (.leaf 59))) (.leaf 4)) (.leaf 0)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 318) (.leaf 92)) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 9)) (.leaf 4)) (.leaf 0)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 358) (.leaf 276)) (.leaf 337)) (.leaf 9)) (.leaf 4)) (.leaf 0)) (.leaf 0))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 333) (.link 4 (.leaf 4) (.leaf 322))) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 9)) (.leaf 0)) (.leaf 0))]]]]]],
  .fork [.fork [.route 42,.route 42],.fork [.route 42,.route 42,.route 42],.fork [.fork [.route 11],.route 42,
  .route 42],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 318) (.leaf 47)) (.link 4 (.leaf 6) (.leaf 92))) (.leaf 9)) (.leaf 4)) (.leaf 0)) (.leaf 0))],
  .route 11],.route 42],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 318) (.leaf 361)) (.leaf 345)) (.leaf 6)) (.leaf 4)) (.leaf 0)) (.leaf 0))]]]]]]],
  .fork [.fork [.route 11,.route 42,.route 42,.route 42],.fork [.fork [.route 11,.route 11],.route 42,.route 42],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 9 (.link 6 (.leaf 422) (.leaf 345)) (.leaf 118)) (.leaf 4)) (.leaf 0)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 318) (.leaf 276)) (.leaf 47)) (.leaf 122)) (.leaf 4)) (.leaf 0)) (.leaf 0))]],
  .route 11],.route 42],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 9 (.link 4 (.leaf 279) (.leaf 6)) (.link 5 (.leaf 333) (.leaf 381))) (.leaf 4)) (.leaf 0)) (.leaf 0))]]]]]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 7 (.leaf 199) (.link 5 (.leaf 177) (.leaf 94))) (.leaf 4)) (.leaf 0)) (.leaf 0)),
  .route 11,.route 11],.route 42,.route 42],reserve1,reserve1],reserve1,
  reserve1]

theorem pass9x7x7x7x6 : verify book 62 [9,7,7,7,6] 6 12 plan9x7x7x7x6 = true := by decide +kernel

def plan9x7x7x7x5 : Plan :=
  .route 2

theorem pass9x7x7x7x5 : verify book 62 [9,7,7,7,5] 5 13 plan9x7x7x7x5 = true := by decide +kernel

def plan9x7x7x7x4 : Plan :=
  .route 2

theorem pass9x7x7x7x4 : verify book 62 [9,7,7,7,4] 4 14 plan9x7x7x7x4 = true := by decide +kernel

def plan9x7x7x7x3 : Plan :=
  .route 2

theorem pass9x7x7x7x3 : verify book 62 [9,7,7,7,3] 3 15 plan9x7x7x7x3 = true := by decide +kernel

def plan9x7x7x7x2 : Plan :=
  .route 2

theorem pass9x7x7x7x2 : verify book 62 [9,7,7,7,2] 2 16 plan9x7x7x7x2 = true := by decide +kernel

def plan9x7x7x7x1 : Plan :=
  .route 2

theorem pass9x7x7x7x1 : verify book 62 [9,7,7,7,1] 1 17 plan9x7x7x7x1 = true := by decide +kernel

def plan9x7x7x7 : Plan :=
  .fork [plan9x7x7x7x7,plan9x7x7x7x6,plan9x7x7x7x5,plan9x7x7x7x4,plan9x7x7x7x3,plan9x7x7x7x2,plan9x7x7x7x1]

theorem pass9x7x7x7 : verify book 63 [9,7,7,7] 7 18 plan9x7x7x7 = true := by
  refine verify_fork (by decide) ?_
  refine branches_step ?_ ?_
  · exact pass9x7x7x7x7
  refine branches_step ?_ ?_
  · exact pass9x7x7x7x6
  refine branches_step ?_ ?_
  · exact pass9x7x7x7x5
  refine branches_step ?_ ?_
  · exact pass9x7x7x7x4
  refine branches_step ?_ ?_
  · exact pass9x7x7x7x3
  refine branches_step ?_ ?_
  · exact pass9x7x7x7x2
  refine branches_step ?_ ?_
  · exact pass9x7x7x7x1
  exact branches_done

def plan9x7x7x6 : Plan :=
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 9 (.link 5 (.leaf 173) (.leaf 178)) (.link 4 (.leaf 16) (.leaf 32))) (.leaf 1)) (.leaf 0)) (.leaf 0))],
  .fork [.route 44,.route 44],.fork [.route 44,.route 44,.route 44],.fork [.fork [.route 12],.route 44,
  .route 44],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 310) (.leaf 318)) (.link 5 (.leaf 59) (.leaf 92))) (.leaf 1)) (.leaf 0)) (.leaf 0))],
  .route 12],.route 44],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 343) (.link 4 (.leaf 1) (.leaf 361))) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 9)) (.leaf 0)) (.leaf 0))]]]]]]],
  .fork [.fork [.route 14,.fork [.route 48],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 9 (.link 5 (.leaf 311) (.leaf 176)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 1)) (.leaf 0)) (.leaf 0))]]],
  .fork [.route 12,.route 44,.route 44,.route 44],.fork [.fork [.route 12,.route 12],.route 44,.route 44],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 268) (.leaf 145)) (.link 5 (.leaf 109) (.leaf 92))) (.leaf 1)) (.leaf 0)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 9 (.link 5 (.leaf 289) (.leaf 59)) (.link 4 (.leaf 318) (.leaf 276))) (.leaf 1)) (.leaf 0)) (.leaf 0))]],
  .route 12],.route 44],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 6 (.leaf 343) (.leaf 381)) (.link 3 (.leaf 6) (.link 0 (.leaf 9) (.leaf 9)))) (.leaf 1)) (.leaf 0)) (.leaf 0))]]]]]]]],
  .fork [.fork [.fork [.route 14],.fork [.route 48,.route 14],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 9 (.link 5 (.leaf 311) (.leaf 177)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 1)) (.leaf 0)) (.leaf 0))],
  .route 48],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 305) (.leaf 6)) (.link 5 (.leaf 382) (.leaf 330))) (.leaf 1)) (.leaf 0)) (.leaf 0))]]]]],
  .fork [.fork [.route 106,.route 12,.route 12],.route 44,.route 44],.rank,.rank],
  .fork [.fork [.fork [.fork [.route 180],.route 48,.route 14],.rank,.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.route 14,.fork [.route 14],
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 9 (.leaf 269) (.link 5 (.leaf 382) (.leaf 415))) (.leaf 1)) (.leaf 0)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 9 (.link 6 (.link 5 (.leaf 298) (.leaf 178)) (.leaf 92)) (.leaf 27)) (.leaf 1)) (.leaf 0)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 9 (.leaf 382) (.link 5 (.leaf 276) (.link 5 (.leaf 4) (.leaf 178)))) (.leaf 1)) (.leaf 0)) (.leaf 0))]]]],
  .fork [.fork [.route 12],.route 44,.route 44,.route 44],.fork [.fork [.route 183,.route 12,.route 12],
  .route 44,.route 44],.rank,.rank],.fork [.fork [.fork [.route 11,.route 11],.route 42,.route 42,.route 42],
  .route 6,.route 6,.route 6],.route 29,.route 29,.route 29],.route 2,.route 2,.route 2,
  .route 2]

theorem pass9x7x7x6 : verify book 63 [9,7,7,6] 6 19 plan9x7x7x6 = true := by decide +kernel

def plan9x7x7x5 : Plan :=
  .fork [.fork [.fork [.fork [.route 14,.fork [.route 14],
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 9 (.leaf 270) (.link 5 (.leaf 382) (.leaf 415))) (.leaf 1)) (.leaf 0)) (.leaf 0)),
  .route 14],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 9 (.link 5 (.leaf 312) (.leaf 176)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 1)) (.leaf 0)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 9 (.link 6 (.link 5 (.leaf 103) (.leaf 178)) (.leaf 276)) (.leaf 27)) (.leaf 1)) (.leaf 0)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 253) (.leaf 16)) (.link 5 (.leaf 382) (.leaf 330))) (.leaf 1)) (.leaf 0)) (.leaf 0))]]]]],
  .fork [.fork [.route 12,.route 12],.route 44,.route 44,.route 44],.route 7,.route 7,.route 7],
  .fork [.fork [.fork [.route 48,.route 14,.route 14],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 9 (.leaf 331) (.link 5 (.leaf 364) (.leaf 415))) (.leaf 1)) (.leaf 0)) (.leaf 0))],
  .route 48,.route 14],.rank,.rank],.route 34,.route 7,.route 7],.route 64,.route 64,.route 64],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 9 (.leaf 315) (.link 5 (.leaf 327) (.leaf 415))) (.leaf 4)) (.leaf 0)) (.leaf 0)),
  .route 82,.route 14,.route 14],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 9 (.link 5 (.leaf 315) (.leaf 383)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 1)) (.leaf 0)) (.leaf 0)),
  .rank],.route 82,.route 14],.rank,.rank],.route 67,.route 7,.route 7],.rank,.route 29,.route 29],.route 2,
  .route 2,
  .route 2]

theorem pass9x7x7x5 : verify book 63 [9,7,7,5] 5 20 plan9x7x7x5 = true := by decide +kernel

def plan9x7x7x4 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 9 (.leaf 315) (.link 5 (.leaf 360) (.leaf 415))) (.leaf 1)) (.leaf 0)) (.leaf 0))],
  .route 46,.route 14,.route 14],.route 74,.route 74,.route 74],.rank,.route 7,.route 7],.rank,.route 64,
  .route 64],.route 20,.route 2,
  .route 2]

theorem pass9x7x7x4 : verify book 63 [9,7,7,4] 4 21 plan9x7x7x4 = true := by decide +kernel

def plan9x7x7x3 : Plan :=
  .route 56

theorem pass9x7x7x3 : verify book 63 [9,7,7,3] 3 22 plan9x7x7x3 = true := by decide +kernel

def plan9x7x7x2 : Plan :=
  .route 21

theorem pass9x7x7x2 : verify book 63 [9,7,7,2] 2 23 plan9x7x7x2 = true := by decide +kernel

def plan9x7x7x1 : Plan :=
  .route 21

theorem pass9x7x7x1 : verify book 63 [9,7,7,1] 1 24 plan9x7x7x1 = true := by decide +kernel

def plan9x7x7 : Plan :=
  .fork [plan9x7x7x7,plan9x7x7x6,plan9x7x7x5,plan9x7x7x4,plan9x7x7x3,plan9x7x7x2,plan9x7x7x1]

theorem pass9x7x7 : verify book 64 [9,7,7] 7 25 plan9x7x7 = true := by
  refine verify_fork (by decide) ?_
  refine branches_step ?_ ?_
  · exact pass9x7x7x7
  refine branches_step ?_ ?_
  · exact pass9x7x7x6
  refine branches_step ?_ ?_
  · exact pass9x7x7x5
  refine branches_step ?_ ?_
  · exact pass9x7x7x4
  refine branches_step ?_ ?_
  · exact pass9x7x7x3
  refine branches_step ?_ ?_
  · exact pass9x7x7x2
  refine branches_step ?_ ?_
  · exact pass9x7x7x1
  exact branches_done

def plan9x7x6 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.route 45,.route 45],.fork [.route 45,.route 45,.route 45],.fork [.route 14,
  .fork [.route 13],.route 45,.route 45],.fork [.fork [.route 49,.route 14],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 138) (.leaf 337)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 9)) (.leaf 0)) (.leaf 0))],
  .route 13],.route 45],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 321) (.leaf 9)) (.link 5 (.leaf 109) (.leaf 337))) (.leaf 9)) (.leaf 0)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 5 (.leaf 151) (.leaf 59)) (.link 4 (.link 0 (.leaf 30) (.leaf 276)) (.leaf 9))) (.leaf 0)) (.leaf 0))]],
  .route 49],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 62) (.leaf 151)) (.link 4 (.leaf 9) (.leaf 361))) (.leaf 9)) (.leaf 0)) (.leaf 0))]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 6 (.leaf 343) (.leaf 224)) (.link 5 (.leaf 333) (.leaf 381))) (.leaf 0)) (.leaf 0))]]]]]]]],
  .fork [.fork [.route 13,.route 45,.route 45,.route 45],.fork [.fork [.route 14],.fork [.route 13,.route 13],
  .route 45,.route 45],.fork [.fork [.route 184,.route 49,.route 14],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 333) (.leaf 153)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 6)) (.leaf 0)) (.leaf 0)),
  .rank],.route 13],.route 45],.rank,.rank],.fork [.fork [.fork [.route 14,.route 14],
  .fork [.unit (.link 0 (.link 0 (.link 9 (.leaf 274) (.link 7 (.leaf 128) (.link 6 (.leaf 16) (.link 3 (.leaf 47) (.leaf 47))))) (.leaf 0)) (.leaf 0)),
  .route 13,.route 13],.route 45,.route 45],.fork [.fork [.fork [.route 184],.route 49,.route 14],.rank,
  .route 45],.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 328) (.leaf 92)) (.link 5 (.leaf 59) (.leaf 118))) (.leaf 6)) (.leaf 0)) (.leaf 0)),
  .rank],.rank,.route 14],.rank,.route 45],.rank,.rank],.rank,.rank],.fork [.fork [.fork [.route 14,
  .fork [.route 13],.route 45,.route 45,.route 45],.fork [.fork [.route 14,.route 14],
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 7 (.link 8 (.link 3 (.leaf 45) (.leaf 47)) (.leaf 419)) (.leaf 9)) (.leaf 4)) (.leaf 0)) (.leaf 0)),
  .route 13,.route 13],.route 45,.route 45],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 7 (.leaf 138) (.link 7 (.leaf 47) (.link 4 (.leaf 92) (.leaf 147)))) (.leaf 4)) (.leaf 0)) (.leaf 0))],
  .route 49,.route 14],.rank,.route 45],.rank,.rank],.fork [.fork [.fork [.route 11,.route 11,.route 11],
  .route 8,.route 8,.route 8],.route 35,.route 35,.route 35],.route 65,.route 65,.route 65],.route 2,.route 2,
  .route 2,.route 2],.fork [.fork [.fork [.fork [.fork [.route 14],.fork [.route 13,.route 13],.route 45,
  .route 45,.route 45],.fork [.fork [.route 12,.route 12,.route 12],.route 9,.route 9,.route 9],.route 36,
  .route 36,.route 36],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 177) (.leaf 47)) (.leaf 419)) (.leaf 202)) (.leaf 0)) (.leaf 0)),
  .route 48,.route 14,.route 14],.route 41,.route 41,.route 41],.route 69,.route 36,.route 36],.rank,.rank,
  .rank],.route 1,.route 1,.route 1,.route 1],.route 16,.route 16,.route 16,
  .route 16]

theorem pass9x7x6 : verify book 64 [9,7,6] 6 26 plan9x7x6 = true := by decide +kernel

def plan9x7x5 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.route 14,.route 14],.fork [.route 13,.route 13,.route 13],.route 10,
  .route 10,.route 10],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.leaf 137) (.link 6 (.leaf 34) (.link 0 (.leaf 47) (.link 3 (.leaf 47) (.leaf 47))))) (.leaf 0)) (.leaf 0)),
  .route 49,.route 14,.route 14],.route 43,.route 10,.route 10],.route 71,.route 71,.route 71],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 138) (.leaf 335)) (.leaf 419)) (.leaf 6)) (.leaf 0)) (.leaf 0))],
  .route 47,.route 14,.route 14],.route 76,.route 10,.route 10],.rank,.route 71,.route 71],.rank,.rank,.rank],
  .route 17,.route 2,.route 2,.route 2],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 144) (.leaf 321)) (.link 5 (.leaf 59) (.leaf 92))) (.leaf 1)) (.leaf 0)) (.leaf 0)),
  .rank,.rank],.rank,.route 14,.route 14],.rank,.route 10,.route 10],.rank,.route 36,.route 36],.rank,.route 63,
  .route 63],.route 1,.route 1,.route 1],.route 0,.route 0,
  .route 0]

theorem pass9x7x5 : verify book 64 [9,7,5] 5 27 plan9x7x5 = true := by decide +kernel

def plan9x7x4 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 143) (.leaf 92)) (.link 5 (.leaf 109) (.leaf 92))) (.leaf 5)) (.leaf 0)) (.leaf 0)),
  .rank,.rank,.rank],.rank,.route 14,.route 14],.rank,.route 10,.route 10],.rank,.route 71,.route 71],.rank,
  .route 113,.route 113],.route 17,.route 2,.route 2],.route 15,.route 0,
  .route 0]

theorem pass9x7x4 : verify book 64 [9,7,4] 4 28 plan9x7x4 = true := by decide +kernel

def plan9x7x3 : Plan :=
  .route 52

theorem pass9x7x3 : verify book 64 [9,7,3] 3 29 plan9x7x3 = true := by decide +kernel

def plan9x7x2 : Plan :=
  .route 52

theorem pass9x7x2 : verify book 64 [9,7,2] 2 30 plan9x7x2 = true := by decide +kernel

def plan9x7x1 : Plan :=
  .route 52

theorem pass9x7x1 : verify book 64 [9,7,1] 1 31 plan9x7x1 = true := by decide +kernel

def plan9x7 : Plan :=
  .fork [plan9x7x7,plan9x7x6,plan9x7x5,plan9x7x4,plan9x7x3,plan9x7x2,plan9x7x1]

theorem pass9x7 : start book 9 7 plan9x7 = true := by
  refine verify_fork (by decide) ?_
  refine branches_step ?_ ?_
  · exact pass9x7x7
  refine branches_step ?_ ?_
  · exact pass9x7x6
  refine branches_step ?_ ?_
  · exact pass9x7x5
  refine branches_step ?_ ?_
  · exact pass9x7x4
  refine branches_step ?_ ?_
  · exact pass9x7x3
  refine branches_step ?_ ?_
  · exact pass9x7x2
  refine branches_step ?_ ?_
  · exact pass9x7x1
  exact branches_done

#print axioms pass9x7
end
end KiwiLean.S0047.FiniteCore.Prefix.FortyEight
