import KiwiLean.S0047.FinitePrefixBranches
import KiwiLean.S0047.FinitePrefix48Book

namespace KiwiLean.S0047.FiniteCore.Prefix.FortyEight
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan9x8x8x8 : Plan :=
  .fork [.fork [.short,
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 0 (.link 4 (.leaf 318) (.leaf 358)) (.leaf 301)) (.leaf 9)) (.leaf 6)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 0 (.link 4 (.leaf 358) (.leaf 358)) (.leaf 118)) (.leaf 9)) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 0 (.link 4 (.leaf 318) (.leaf 359)) (.leaf 301)) (.leaf 9)) (.leaf 6)) (.leaf 0))]],
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.link 5 (.leaf 331) (.leaf 178)) (.leaf 128)) (.leaf 9)) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 0 (.link 4 (.leaf 358) (.leaf 359)) (.leaf 118)) (.leaf 9)) (.leaf 6)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.link 5 (.leaf 177) (.leaf 337)) (.leaf 128)) (.leaf 9)) (.leaf 6)) (.leaf 0))]]],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.link 5 (.leaf 385) (.leaf 122)) (.leaf 128)) (.leaf 27)) (.leaf 6)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 0 (.link 4 (.leaf 359) (.leaf 359)) (.leaf 118)) (.leaf 9)) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.link 5 (.leaf 338) (.leaf 177)) (.leaf 128)) (.leaf 9)) (.leaf 6)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 0 (.link 4 (.leaf 271) (.leaf 92)) (.link 3 (.leaf 6) (.leaf 67))) (.leaf 9)) (.leaf 6)) (.leaf 0))]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.leaf 395) (.link 4 (.leaf 98) (.leaf 94))) (.leaf 27)) (.leaf 6)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 0 (.link 5 (.link 0 (.leaf 338) (.leaf 92)) (.leaf 118)) (.leaf 118)) (.leaf 6)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 0 (.link 4 (.leaf 88) (.leaf 276)) (.link 3 (.leaf 6) (.leaf 67))) (.leaf 9)) (.leaf 6)) (.leaf 0))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.link 4 (.leaf 88) (.leaf 101)) (.leaf 322)) (.leaf 94)) (.leaf 6)) (.leaf 0))]]]]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.leaf 333) (.link 4 (.leaf 358) (.leaf 324))) (.leaf 9)) (.leaf 4)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.leaf 333) (.link 4 (.leaf 358) (.leaf 358))) (.leaf 6)) (.leaf 4)) (.leaf 0)),
  .fork [.route 11]],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 358) (.leaf 382)) (.leaf 293)) (.leaf 6)) (.leaf 4)) (.leaf 0)),
  .fork [.route 11],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 268) (.leaf 400)) (.leaf 345)) (.leaf 6)) (.leaf 4)) (.leaf 0))]]],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 382) (.leaf 80)) (.leaf 185)) (.leaf 6)) (.leaf 4)) (.leaf 0)),
  .fork [.route 11],.fork [.route 11,
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 358) (.leaf 400)) (.leaf 94)) (.leaf 6)) (.leaf 4)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.leaf 401) (.link 4 (.leaf 268) (.leaf 318))) (.leaf 6)) (.leaf 4)) (.leaf 0))]]]],
  .fork [.fork [.route 11,
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 176) (.leaf 47)) (.link 3 (.leaf 6) (.leaf 67))) (.leaf 6)) (.leaf 4)) (.leaf 0))]],
  .fork [.fork [.route 11],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 367) (.leaf 92)) (.link 3 (.leaf 6) (.leaf 67))) (.leaf 6)) (.leaf 4)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 151) (.leaf 276)) (.link 3 (.leaf 6) (.leaf 67))) (.leaf 6)) (.leaf 4)) (.leaf 0))]]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 415) (.leaf 94)) (.leaf 118)) (.leaf 6)) (.leaf 4)) (.leaf 0)),
  .route 11],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 319) (.leaf 6)) (.link 4 (.leaf 80) (.leaf 276))) (.leaf 6)) (.leaf 4)) (.leaf 0))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 279) (.leaf 6)) (.link 4 (.leaf 73) (.leaf 322))) (.leaf 6)) (.leaf 4)) (.leaf 0))]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 113) (.leaf 361)) (.link 3 (.leaf 6) (.leaf 67))) (.leaf 6)) (.leaf 4)) (.leaf 0))]]]]]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 371) (.leaf 378)) (.leaf 123)) (.leaf 9)) (.leaf 4)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 333) (.leaf 318)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 4)) (.leaf 4)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 400) (.leaf 324)) (.leaf 95)) (.leaf 9)) (.leaf 4)) (.leaf 0))]]],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 358) (.leaf 382)) (.leaf 294)) (.leaf 6)) (.leaf 4)) (.leaf 0)),
  .fork [.route 11],.fork [.route 11,
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 6 (.leaf 367) (.link 4 (.leaf 47) (.leaf 147))) (.leaf 6)) (.leaf 4)) (.leaf 4)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 333) (.leaf 318)) (.link 4 (.leaf 6) (.leaf 92))) (.leaf 4)) (.leaf 4)) (.leaf 0))]]]],
  .route 5,.route 5,.route 5,.route 5],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 382) (.leaf 16)) (.leaf 185)) (.leaf 25)) (.leaf 4)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 378) (.leaf 102)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 4)) (.leaf 4)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 367) (.leaf 81)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 4)) (.leaf 4)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 9 (.link 5 (.leaf 298) (.leaf 16)) (.link 3 (.leaf 9) (.link 0 (.leaf 9) (.leaf 47)))) (.leaf 4)) (.leaf 4)) (.leaf 0))]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 86) (.leaf 9)) (.link 5 (.leaf 400) (.leaf 27))) (.leaf 4)) (.leaf 4)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 367) (.leaf 81)) (.link 4 (.leaf 9) (.leaf 92))) (.leaf 4)) (.leaf 4)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 114) (.leaf 9)) (.link 4 (.leaf 318) (.leaf 276))) (.leaf 4)) (.leaf 4)) (.leaf 0))]]]]],
  .route 27,.route 5,.route 5,.route 5],.fork [.fork [.fork [.route 150,.fork [.route 95],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 382) (.leaf 92)) (.link 4 (.leaf 16) (.leaf 25))) (.leaf 4)) (.leaf 4)) (.leaf 0))]]],
  .fork [.fork [.route 150],.fork [.route 105,
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 371) (.leaf 416)) (.leaf 23)) (.leaf 4)) (.leaf 4)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 6 (.leaf 393) (.leaf 276)) (.link 3 (.leaf 9) (.leaf 23))) (.leaf 4)) (.leaf 4)) (.leaf 0))]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 191) (.leaf 37)) (.link 4 (.leaf 9) (.leaf 92))) (.leaf 4)) (.leaf 4)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 6 (.leaf 394) (.leaf 276)) (.link 3 (.leaf 9) (.leaf 23))) (.leaf 4)) (.leaf 4)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 9 (.link 5 (.leaf 358) (.leaf 330)) (.link 3 (.leaf 9) (.leaf 23))) (.leaf 4)) (.leaf 4)) (.leaf 0))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 6 (.leaf 343) (.leaf 361)) (.link 3 (.leaf 9) (.leaf 23))) (.leaf 4)) (.leaf 4)) (.leaf 0))]]]]]]],
  .route 27,.route 5,.route 5],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 415) (.link 3 (.leaf 4) (.leaf 47))) (.leaf 23)) (.leaf 4)) (.leaf 4)) (.leaf 0)),
  .fork [.route 95],.route 150],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 9 (.link 4 (.leaf 172) (.leaf 4)) (.link 4 (.leaf 263) (.leaf 92))) (.leaf 4)) (.leaf 4)) (.leaf 0)),
  .route 167],reserve1],reserve1],reserve1,reserve1],.route 27,.route 5],reserve1,
  reserve1]

theorem pass9x8x8x8 : verify book 63 [9,8,8,8] 8 15 plan9x8x8x8 = true := by decide +kernel

def plan9x8x8x7 : Plan :=
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 333) (.leaf 382)) (.leaf 337)) (.leaf 9)) (.leaf 1)) (.leaf 0)),
  .fork [.route 12]],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 358) (.leaf 176)) (.leaf 345)) (.leaf 6)) (.leaf 1)) (.leaf 0)),
  .fork [.route 12],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 333) (.leaf 400)) (.leaf 293)) (.leaf 9)) (.leaf 1)) (.leaf 0))]]],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 382) (.leaf 382)) (.leaf 293)) (.leaf 6)) (.leaf 1)) (.leaf 0)),
  .fork [.route 12],.fork [.route 12,
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 331) (.leaf 400)) (.leaf 345)) (.leaf 6)) (.leaf 1)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 4 (.leaf 145) (.leaf 6)) (.link 4 (.leaf 92) (.leaf 324))) (.leaf 6)) (.leaf 1)) (.leaf 0))]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 331) (.leaf 382)) (.leaf 372)) (.leaf 6)) (.leaf 1)) (.leaf 0))],
  .fork [.route 12,
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 382) (.leaf 400)) (.leaf 94)) (.leaf 6)) (.leaf 1)) (.leaf 0))]],
  .fork [.fork [.route 12],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 371) (.leaf 109)) (.link 3 (.leaf 9) (.leaf 66))) (.leaf 6)) (.leaf 1)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 145) (.leaf 6)) (.link 4 (.leaf 268) (.leaf 276))) (.leaf 6)) (.leaf 1)) (.leaf 0))]]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 88) (.leaf 359)) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 6)) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 338) (.leaf 409)) (.leaf 118)) (.leaf 6)) (.leaf 1)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 176) (.leaf 92)) (.link 3 (.leaf 6) (.leaf 66))) (.leaf 6)) (.leaf 1)) (.leaf 0))]]],
  .fork [.fork [.route 106,.route 12],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 88) (.leaf 16)) (.link 4 (.leaf 268) (.leaf 276))) (.leaf 6)) (.leaf 1)) (.leaf 0))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 4 (.leaf 268) (.leaf 322)) (.link 4 (.leaf 9) (.leaf 101))) (.leaf 6)) (.leaf 1)) (.leaf 0))]]]]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 177) (.leaf 92)) (.link 3 (.leaf 6) (.leaf 66))) (.leaf 6)) (.leaf 1)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 88) (.leaf 32)) (.link 4 (.leaf 80) (.leaf 276))) (.leaf 6)) (.leaf 1)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 338) (.leaf 330)) (.link 3 (.leaf 6) (.leaf 67))) (.leaf 6)) (.leaf 1)) (.leaf 0))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 297) (.leaf 363)) (.link 3 (.leaf 6) (.leaf 67))) (.leaf 6)) (.leaf 1)) (.leaf 0))]]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 6 (.leaf 113) (.leaf 124)) (.link 5 (.leaf 94) (.leaf 381))) (.leaf 1)) (.leaf 0))]]]]]]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.leaf 119) (.link 5 (.leaf 378) (.leaf 178))) (.leaf 9)) (.leaf 1)) (.leaf 0)),
  .fork [.route 12],.fork [.route 12,
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 9 (.link 4 (.leaf 145) (.leaf 16)) (.link 4 (.leaf 318) (.leaf 47))) (.leaf 4)) (.leaf 1)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 318) (.leaf 70)) (.link 4 (.leaf 9) (.leaf 92))) (.leaf 9)) (.leaf 1)) (.leaf 0))]]]],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 382) (.leaf 382)) (.leaf 294)) (.leaf 6)) (.leaf 1)) (.leaf 0)),
  .route 6,.route 6,.route 6,.route 6],.route 29,.route 29,.route 29,.route 29],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 269) (.leaf 382)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 4)) (.leaf 1)) (.leaf 0))],
  .route 32,.route 32,.route 32,.route 32],.fork [.fork [.route 11,.fork [.route 11],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 269) (.leaf 382)) (.link 4 (.leaf 6) (.leaf 92))) (.leaf 4)) (.leaf 1)) (.leaf 0))]]],
  .route 6,.route 6,.route 6],.route 5,.route 5,.route 5],.route 4,.route 4,.route 4,
  .route 4]

theorem pass9x8x8x7 : verify book 63 [9,8,8,7] 7 16 plan9x8x8x7 = true := by decide +kernel

def plan9x8x8x6 : Plan :=
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 382) (.leaf 176)) (.link 4 (.leaf 9) (.leaf 16))) (.leaf 1)) (.leaf 1)) (.leaf 0)),
  .route 7,.route 7,.route 7,.route 7],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 382) (.leaf 176)) (.link 4 (.leaf 6) (.leaf 32))) (.leaf 1)) (.leaf 1)) (.leaf 0))],
  .route 34,.route 7,.route 7,.route 7],.fork [.fork [.route 155,.fork [.route 97],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 331) (.leaf 382)) (.link 4 (.leaf 6) (.leaf 92))) (.leaf 1)) (.leaf 1)) (.leaf 0))]]],
  .route 34,.route 7,.route 7],.fork [.fork [.fork [.route 97,.route 155],.fork [.fork [.route 169],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 365) (.leaf 6)) (.link 4 (.leaf 319) (.leaf 276))) (.leaf 1)) (.leaf 1)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 385) (.leaf 322)) (.link 4 (.leaf 6) (.leaf 84))) (.leaf 1)) (.leaf 1)) (.leaf 0))]]]]],
  .route 34,.route 7],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 29) (.leaf 92)) (.link 4 (.leaf 80) (.leaf 276))) (.leaf 6)) (.leaf 1)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 9 (.link 5 (.leaf 177) (.leaf 330)) (.link 3 (.leaf 6) (.leaf 66))) (.leaf 1)) (.leaf 1)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 88) (.leaf 32)) (.link 5 (.leaf 110) (.leaf 361))) (.leaf 1)) (.leaf 1)) (.leaf 0))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 338) (.leaf 381)) (.link 4 (.leaf 6) (.leaf 84))) (.leaf 1)) (.leaf 1)) (.leaf 0))]]]]]]],
  .route 34],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.leaf 403) (.link 5 (.leaf 118) (.leaf 407))) (.leaf 1)) (.leaf 1)) (.leaf 0))]]]]]]]]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 269) (.leaf 176)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 1)) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 0 (.leaf 120) (.link 5 (.link 0 (.leaf 296) (.leaf 176)) (.leaf 47))) (.leaf 1)) (.leaf 0))]],
  .fork [.route 12,.fork [.route 12],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 269) (.leaf 176)) (.link 4 (.leaf 9) (.leaf 92))) (.leaf 1)) (.leaf 1)) (.leaf 0))]]],
  .route 7,.route 7,.route 7],.fork [.fork [.route 11,.fork [.route 11],.fork [.route 102,.route 11],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 9 (.leaf 338) (.link 5 (.leaf 276) (.link 5 (.leaf 4) (.leaf 178)))) (.leaf 1)) (.leaf 1)) (.leaf 0))]]]],
  .route 6,.route 6,.route 6],.route 29,.route 29,.route 29],.route 3,.route 3,.route 3,
  .route 3]

theorem pass9x8x8x6 : verify book 63 [9,8,8,6] 6 17 plan9x8x8x6 = true := by decide +kernel

def plan9x8x8x5 : Plan :=
  .fork [.fork [.fork [.fork [.route 46,.fork [.route 46],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 103) (.leaf 378)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 1)) (.leaf 1)) (.leaf 0))]]],
  .fork [.route 12,.fork [.route 12],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 9 (.link 5 (.leaf 382) (.leaf 415)) (.leaf 432)) (.leaf 1)) (.leaf 1)) (.leaf 0)),
  .route 12],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 255) (.leaf 9)) (.link 5 (.leaf 176) (.leaf 276))) (.leaf 1)) (.leaf 1)) (.leaf 0))]]]],
  .route 7,.route 7,.route 7],.fork [.fork [.fork [.route 46],.fork [.route 46,.route 46],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 315) (.leaf 176)) (.link 4 (.leaf 6) (.leaf 92))) (.leaf 1)) (.leaf 1)) (.leaf 0))],
  .route 46],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 255) (.leaf 6)) (.link 5 (.leaf 385) (.leaf 322))) (.leaf 1)) (.leaf 1)) (.leaf 0))]]]]],
  .route 34,.route 7,.route 7],.fork [.fork [.fork [.fork [.route 177],.route 46,.route 46],.rank,.rank],
  .route 34,.route 7],.rank,.rank],.route 20,.route 3,.route 3,
  .route 3]

theorem pass9x8x8x5 : verify book 63 [9,8,8,5] 5 18 plan9x8x8x5 = true := by decide +kernel

def plan9x8x8x4 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.route 46,.route 46,.route 46],.fork [.fork [.route 137],.route 46,
  .route 46],.rank,.rank],.route 30,.route 7,.route 7],.route 59,.route 59,.route 59],.route 20,.route 3,
  .route 3]

theorem pass9x8x8x4 : verify book 63 [9,8,8,4] 4 19 plan9x8x8x4 = true := by decide +kernel

def plan9x8x8x3 : Plan :=
  .route 21

theorem pass9x8x8x3 : verify book 63 [9,8,8,3] 3 20 plan9x8x8x3 = true := by decide +kernel

def plan9x8x8x2 : Plan :=
  .route 21

theorem pass9x8x8x2 : verify book 63 [9,8,8,2] 2 21 plan9x8x8x2 = true := by decide +kernel

def plan9x8x8x1 : Plan :=
  .route 21

theorem pass9x8x8x1 : verify book 63 [9,8,8,1] 1 22 plan9x8x8x1 = true := by decide +kernel

def plan9x8x8 : Plan :=
  .fork [plan9x8x8x8,plan9x8x8x7,plan9x8x8x6,plan9x8x8x5,plan9x8x8x4,plan9x8x8x3,plan9x8x8x2,plan9x8x8x1]

theorem pass9x8x8 : verify book 64 [9,8,8] 8 23 plan9x8x8 = true := by
  refine verify_fork (by decide) ?_
  refine branches_step ?_ ?_
  · exact pass9x8x8x8
  refine branches_step ?_ ?_
  · exact pass9x8x8x7
  refine branches_step ?_ ?_
  · exact pass9x8x8x6
  refine branches_step ?_ ?_
  · exact pass9x8x8x5
  refine branches_step ?_ ?_
  · exact pass9x8x8x4
  refine branches_step ?_ ?_
  · exact pass9x8x8x3
  refine branches_step ?_ ?_
  · exact pass9x8x8x2
  refine branches_step ?_ ?_
  · exact pass9x8x8x1
  exact branches_done

def plan9x8x7x7 : Plan :=
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 36) (.link 5 (.leaf 358) (.leaf 178))) (.leaf 9)) (.leaf 9)) (.leaf 0)),
  .fork [.route 13],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 36) (.link 5 (.leaf 400) (.leaf 337))) (.leaf 9)) (.leaf 9)) (.leaf 0))]]],
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.leaf 34) (.link 5 (.leaf 382) (.leaf 178))) (.leaf 9)) (.leaf 6)) (.leaf 0)),
  .fork [.route 13],
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.link 3 (.leaf 24) (.leaf 9)) (.link 5 (.leaf 387) (.leaf 27))) (.leaf 9)) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.leaf 34) (.link 5 (.leaf 371) (.leaf 400))) (.leaf 9)) (.leaf 6)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.link 5 (.leaf 150) (.leaf 337)) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 9)) (.leaf 6)) (.leaf 0))]]]],
  .fork [.unit (.link 0 (.link 10 (.link 8 (.leaf 56) (.link 7 (.link 5 (.leaf 385) (.leaf 6)) (.leaf 185))) (.leaf 6)) (.leaf 0)),
  .fork [.route 13],.fork [.route 13,
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.leaf 56) (.link 5 (.leaf 338) (.leaf 400))) (.leaf 9)) (.leaf 6)) (.leaf 0))]],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.leaf 134) (.link 4 (.leaf 359) (.leaf 147))) (.leaf 9)) (.leaf 6)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 0 (.link 4 (.leaf 321) (.leaf 358)) (.leaf 301)) (.leaf 9)) (.leaf 6)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 0 (.link 3 (.leaf 262) (.leaf 9)) (.link 4 (.leaf 30) (.leaf 276))) (.leaf 9)) (.leaf 6)) (.leaf 0))]]]]],
  .fork [.fork [.route 13,
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.leaf 338) (.link 5 (.leaf 385) (.leaf 47))) (.leaf 13)) (.leaf 6)) (.leaf 0))]],
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 0 (.link 4 (.leaf 91) (.leaf 32)) (.link 3 (.leaf 27) (.leaf 67))) (.leaf 9)) (.leaf 6)) (.leaf 0)),
  .fork [.route 13],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.link 5 (.leaf 150) (.leaf 178)) (.leaf 128)) (.leaf 9)) (.leaf 6)) (.leaf 0))]]],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.link 3 (.leaf 26) (.leaf 6)) (.link 5 (.leaf 177) (.leaf 47))) (.leaf 9)) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 0 (.link 4 (.leaf 321) (.leaf 359)) (.leaf 301)) (.leaf 9)) (.leaf 6)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.link 4 (.leaf 34) (.leaf 16)) (.link 4 (.leaf 101) (.leaf 276))) (.leaf 9)) (.leaf 6)) (.leaf 0))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 0 (.link 4 (.leaf 314) (.leaf 322)) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 9)) (.leaf 6)) (.leaf 0))]]]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.link 5 (.leaf 177) (.leaf 6)) (.link 3 (.leaf 27) (.leaf 27))) (.leaf 13)) (.leaf 6)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.leaf 338) (.link 5 (.leaf 177) (.leaf 47))) (.leaf 14)) (.leaf 6)) (.leaf 0)),
  .route 13],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.leaf 393) (.link 4 (.leaf 101) (.leaf 276))) (.leaf 13)) (.leaf 6)) (.leaf 0))]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.leaf 395) (.link 4 (.leaf 321) (.leaf 94))) (.leaf 9)) (.leaf 6)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 0 (.link 4 (.leaf 91) (.leaf 276)) (.link 3 (.leaf 6) (.leaf 67))) (.leaf 9)) (.leaf 6)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 0 (.link 4 (.leaf 53) (.leaf 322)) (.link 3 (.leaf 6) (.leaf 66))) (.leaf 9)) (.leaf 6)) (.leaf 0))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 0 (.leaf 297) (.link 4 (.leaf 314) (.leaf 361))) (.leaf 9)) (.leaf 6)) (.leaf 0))]]]]]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.leaf 150) (.link 4 (.leaf 92) (.leaf 101))) (.leaf 118)) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.leaf 395) (.link 4 (.leaf 101) (.leaf 276))) (.leaf 13)) (.leaf 6)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 0 (.link 4 (.leaf 359) (.leaf 322)) (.leaf 128)) (.leaf 14)) (.leaf 6)) (.leaf 0))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 0 (.link 4 (.leaf 319) (.leaf 361)) (.leaf 128)) (.leaf 14)) (.leaf 6)) (.leaf 0))]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 5 (.leaf 366) (.leaf 110)) (.link 5 (.leaf 6) (.leaf 381))) (.leaf 6)) (.leaf 0))]]]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.leaf 18) (.link 0 (.leaf 118) (.link 4 (.leaf 69) (.leaf 399)))) (.leaf 6)) (.leaf 0))]]]]]]]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 51) (.leaf 382)) (.leaf 185)) (.leaf 9)) (.leaf 4)) (.leaf 0)),
  .fork [.route 13],.fork [.route 13,
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.leaf 36) (.link 5 (.leaf 385) (.leaf 400))) (.leaf 9)) (.leaf 4)) (.leaf 0))]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.leaf 36) (.link 5 (.leaf 387) (.leaf 400))) (.leaf 9)) (.leaf 4)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.leaf 335) (.link 4 (.leaf 358) (.leaf 324))) (.leaf 9)) (.leaf 4)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 30) (.leaf 9)) (.link 4 (.leaf 318) (.leaf 276))) (.leaf 9)) (.leaf 4)) (.leaf 0))]]]]],
  .fork [.fork [.route 8],.route 35,.route 35,.route 35,.route 35],.fork [.fork [.route 8,.route 8,.route 8],
  .route 35,.route 35,.route 35],.fork [.fork [.fork [.route 11,.route 11],.route 8,.route 8],.route 35,
  .route 35],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 153) (.leaf 276)) (.link 3 (.leaf 6) (.leaf 67))) (.leaf 6)) (.leaf 4)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 135) (.leaf 6)) (.link 4 (.leaf 73) (.leaf 322))) (.leaf 6)) (.leaf 4)) (.leaf 0))]]],
  .route 11],.route 8],.route 35],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.leaf 347) (.link 5 (.leaf 118) (.leaf 407))) (.leaf 6)) (.leaf 4)) (.leaf 0))]]]]]]]]]]],
  .fork [.fork [.fork [.route 39,.route 39],.fork [.route 39,.route 39,.route 39],.fork [.fork [.route 158],
  .route 39,.route 39],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 22) (.leaf 400)) (.link 4 (.leaf 9) (.leaf 92))) (.leaf 4)) (.leaf 4)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 3 (.leaf 24) (.leaf 9)) (.link 6 (.leaf 394) (.leaf 276))) (.leaf 4)) (.leaf 4)) (.leaf 0))]]],
  .route 39],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 3 (.leaf 24) (.leaf 9)) (.link 6 (.leaf 343) (.leaf 361))) (.leaf 4)) (.leaf 4)) (.leaf 0))]]]]]]],
  .fork [.fork [.route 11,.route 8,.route 8,.route 8],.route 35,.route 35,.route 35],.route 5,.route 5,.route 5],
  .route 24,.route 24,.route 24,
  .route 24]

theorem pass9x8x7x7 : verify book 63 [9,8,7,7] 7 17 plan9x8x7x7 = true := by decide +kernel

def plan9x8x7x6 : Plan :=
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 56) (.link 8 (.link 5 (.leaf 385) (.leaf 16)) (.leaf 185))) (.leaf 1)) (.leaf 0)),
  .fork [.route 9],.route 36,.route 36,.route 36,.route 36],.fork [.fork [.route 41,.route 41],.fork [.route 9,
  .route 9,.route 9],.route 36,.route 36,.route 36],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 91) (.leaf 359)) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 6)) (.leaf 1)) (.leaf 0)),
  .route 41,.route 41,.route 41],.fork [.fork [.route 12,.route 12],.route 9,.route 9],.route 36,.route 36],
  .fork [.fork [.fork [.route 104,.fork [.route 175],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 91) (.leaf 32)) (.link 4 (.leaf 80) (.leaf 276))) (.leaf 6)) (.leaf 1)) (.leaf 0))]]],
  .route 41,.route 41],reserve1,.route 36],reserve1,reserve1],.route 1,.route 1,.route 1,.route 1,
  .route 1]

theorem pass9x8x7x6 : verify book 63 [9,8,7,6] 6 18 plan9x8x7x6 = true := by decide +kernel

def plan9x8x7x5 : Plan :=
  .fork [.fork [.fork [.fork [.route 13,.fork [.route 13],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 9 (.leaf 56) (.link 5 (.leaf 382) (.leaf 415))) (.leaf 1)) (.leaf 1)) (.leaf 0)),
  .route 13],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 45) (.leaf 16)) (.link 5 (.leaf 176) (.leaf 276))) (.leaf 1)) (.leaf 1)) (.leaf 0))]]]],
  .fork [.fork [.route 12],.route 9,.route 9,.route 9],.route 7,.route 7,.route 7],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 6 (.leaf 409) (.link 3 (.leaf 27) (.leaf 47))) (.leaf 14)) (.leaf 1)) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 9 (.link 5 (.leaf 359) (.leaf 416)) (.leaf 96)) (.leaf 1)) (.leaf 1)) (.leaf 0))]],
  .route 41,.route 41,.route 41],.route 34,.route 7,.route 7],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 143) (.leaf 6)) (.link 5 (.leaf 177) (.leaf 92))) (.leaf 1)) (.leaf 1)) (.leaf 0)),
  .route 104],.rank,.route 155],.route 41,.route 41],.route 34,.route 7],.rank,.rank],.route 1,.route 1,.route 1,
  .route 1]

theorem pass9x8x7x5 : verify book 63 [9,8,7,5] 5 19 plan9x8x7x5 = true := by decide +kernel

def plan9x8x7x4 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 138) (.leaf 315)) (.leaf 419)) (.leaf 1)) (.leaf 1)) (.leaf 0)),
  .route 46,.route 46,.route 46],.route 37,.route 37,.route 37],.route 66,.route 7,.route 7],.rank,.rank,.rank],
  .route 1,.route 1,
  .route 1]

theorem pass9x8x7x4 : verify book 63 [9,8,7,4] 4 20 plan9x8x7x4 = true := by decide +kernel

def plan9x8x7x3 : Plan :=
  .route 19

theorem pass9x8x7x3 : verify book 63 [9,8,7,3] 3 21 plan9x8x7x3 = true := by decide +kernel

def plan9x8x7x2 : Plan :=
  .route 19

theorem pass9x8x7x2 : verify book 63 [9,8,7,2] 2 22 plan9x8x7x2 = true := by decide +kernel

def plan9x8x7x1 : Plan :=
  .route 19

theorem pass9x8x7x1 : verify book 63 [9,8,7,1] 1 23 plan9x8x7x1 = true := by decide +kernel

def plan9x8x7 : Plan :=
  .fork [plan9x8x7x7,plan9x8x7x6,plan9x8x7x5,plan9x8x7x4,plan9x8x7x3,plan9x8x7x2,plan9x8x7x1]

theorem pass9x8x7 : verify book 64 [9,8,7] 7 24 plan9x8x7 = true := by
  refine verify_fork (by decide) ?_
  refine branches_step ?_ ?_
  · exact pass9x8x7x7
  refine branches_step ?_ ?_
  · exact pass9x8x7x6
  refine branches_step ?_ ?_
  · exact pass9x8x7x5
  refine branches_step ?_ ?_
  · exact pass9x8x7x4
  refine branches_step ?_ ?_
  · exact pass9x8x7x3
  refine branches_step ?_ ?_
  · exact pass9x8x7x2
  refine branches_step ?_ ?_
  · exact pass9x8x7x1
  exact branches_done

def plan9x8x6 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.route 10],.fork [.route 10,.route 10],.fork [.route 43,.route 10,
  .route 10],.fork [.fork [.route 160],.route 43,.route 10],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 400) (.link 4 (.leaf 318) (.leaf 9))) (.leaf 92)) (.leaf 5)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.leaf 394) (.link 4 (.leaf 318) (.leaf 276))) (.leaf 9)) (.leaf 5)) (.leaf 0))]]],
  .route 43],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.leaf 343) (.link 4 (.leaf 318) (.leaf 361))) (.leaf 9)) (.leaf 5)) (.leaf 0))]]]]]]],
  .fork [.fork [.route 10,.route 10,.route 10],.fork [.route 47,.route 43,.route 10,.route 10],
  .fork [.fork [.route 47,.route 47],.route 43,.route 10],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 145) (.leaf 9)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 6)) (.leaf 5)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 177) (.leaf 276)) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 9)) (.leaf 5)) (.leaf 0))]],
  .route 47],.route 43],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 6 (.leaf 151) (.leaf 343)) (.link 5 (.leaf 6) (.leaf 381))) (.leaf 5)) (.leaf 0))]]]]]]]],
  .fork [.fork [.fork [.route 47],.fork [.route 13,.route 13],.route 10,.route 10],.fork [.fork [.route 179,
  .route 47,.route 47],.route 43,.route 10],.rank,.rank],.fork [.fork [.fork [.fork [.route 179],.route 47,
  .route 47],.rank,.route 10],.rank,.rank],.rank,.rank],.fork [.fork [.fork [.route 13,.route 10,.route 10,
  .route 10],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 182) (.link 3 (.leaf 27) (.leaf 47))) (.leaf 27)) (.leaf 4)) (.leaf 5)) (.leaf 0))],
  .route 43,.route 10,.route 10],.fork [.fork [.route 182,
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 343) (.link 3 (.leaf 27) (.leaf 47))) (.leaf 92)) (.leaf 4)) (.leaf 5)) (.leaf 0))],
  .route 160],.route 43,.route 10],.rank,.rank],.fork [.fork [.fork [.route 11,.route 11],.route 8,.route 8,
  .route 8],.route 35,.route 35,.route 35],.route 28,.route 28,.route 28],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 199) (.link 5 (.leaf 409) (.leaf 40))) (.leaf 3)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 159) (.link 3 (.leaf 27) (.leaf 47))) (.leaf 92)) (.leaf 4)) (.leaf 5)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 4 (.leaf 326) (.leaf 4)) (.link 4 (.leaf 32) (.leaf 276))) (.leaf 27)) (.leaf 5)) (.leaf 0))]]],
  .route 39,.route 10,.route 10],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.leaf 425) (.link 3 (.leaf 20) (.leaf 47))) (.leaf 9)) (.leaf 5)) (.leaf 0)),
  .route 105],.rank,.route 158],.route 39,.route 10],.rank,.rank],.route 61,.route 5,.route 5],.route 24,
  .route 24,.route 24],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 116) (.leaf 96)) (.leaf 27)) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 1)) (.leaf 0)),
  .fork [.route 13],.route 10,.route 10,.route 10],.fork [.fork [.route 12,.route 12],.route 9,.route 9,
  .route 9],.route 36,.route 36,.route 36],.fork [.fork [.fork [.route 47,.route 47,.route 47],.route 41,
  .route 10,.route 10],.route 33,.route 33,.route 33],.route 63,.route 63,.route 63],.route 1,.route 1,.route 1,
  .route 1],.route 0,.route 0,.route 0,
  .route 0]

theorem pass9x8x6 : verify book 64 [9,8,6] 6 25 plan9x8x6 = true := by decide +kernel

def plan9x8x5 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 116) (.leaf 47)) (.leaf 27)) (.link 4 (.leaf 32) (.leaf 32))) (.leaf 5)) (.leaf 0))],
  .fork [.route 13,.route 13],.route 10,.route 10,.route 10],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 6 (.leaf 133) (.link 3 (.leaf 27) (.leaf 47))) (.link 5 (.leaf 9) (.leaf 59))) (.leaf 5)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 133) (.leaf 27)) (.link 4 (.leaf 32) (.leaf 92))) (.leaf 9)) (.leaf 5)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 79) (.leaf 27)) (.link 4 (.leaf 32) (.leaf 276))) (.leaf 9)) (.leaf 5)) (.leaf 0))]]],
  .route 43,.route 10,.route 10],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 133) (.leaf 9)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 9)) (.leaf 5)) (.leaf 0)),
  .rank],.rank,.route 160],.route 43,.route 10],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 6 (.leaf 133) (.link 3 (.leaf 47) (.leaf 47))) (.link 5 (.leaf 6) (.leaf 59))) (.leaf 5)) (.leaf 0)),
  .route 47,.route 47,.route 47],.route 40,.route 10,.route 10],.route 68,.route 68,.route 68],.rank,.rank,
  .rank],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 138) (.link 3 (.leaf 47) (.leaf 47))) (.leaf 92)) (.leaf 4)) (.leaf 5)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 328) (.leaf 92)) (.link 5 (.leaf 27) (.leaf 59))) (.leaf 4)) (.leaf 5)) (.leaf 0)),
  .rank],.rank,.rank],.route 75,.route 10,.route 10],.rank,.rank,.rank],.rank,.route 28,.route 28],.route 58,
  .route 24,.route 24],.route 15,.route 0,.route 0,
  .route 0]

theorem pass9x8x5 : verify book 64 [9,8,5] 5 26 plan9x8x5 = true := by decide +kernel

def plan9x8x4 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 425) (.link 6 (.leaf 109) (.link 3 (.leaf 2) (.leaf 47)))) (.leaf 5)) (.leaf 0)),
  .rank,.rank],.rank,.rank,.rank],.rank,.route 10,.route 10],.rank,.rank,.rank],.rank,.route 62,.route 62],.rank,
  .route 58,.route 24],.route 15,.route 0,
  .route 0]

theorem pass9x8x4 : verify book 64 [9,8,4] 4 27 plan9x8x4 = true := by decide +kernel

def plan9x8x3 : Plan :=
  reserve0

theorem pass9x8x3 : verify book 64 [9,8,3] 3 28 plan9x8x3 = true := by decide +kernel

def plan9x8x2 : Plan :=
  reserve0

theorem pass9x8x2 : verify book 64 [9,8,2] 2 29 plan9x8x2 = true := by decide +kernel

def plan9x8x1 : Plan :=
  reserve0

theorem pass9x8x1 : verify book 64 [9,8,1] 1 30 plan9x8x1 = true := by decide +kernel

def plan9x8 : Plan :=
  .fork [plan9x8x8,plan9x8x7,plan9x8x6,plan9x8x5,plan9x8x4,plan9x8x3,plan9x8x2,plan9x8x1]

theorem pass9x8 : start book 9 8 plan9x8 = true := by
  refine verify_fork (by decide) ?_
  refine branches_step ?_ ?_
  · exact pass9x8x8
  refine branches_step ?_ ?_
  · exact pass9x8x7
  refine branches_step ?_ ?_
  · exact pass9x8x6
  refine branches_step ?_ ?_
  · exact pass9x8x5
  refine branches_step ?_ ?_
  · exact pass9x8x4
  refine branches_step ?_ ?_
  · exact pass9x8x3
  refine branches_step ?_ ?_
  · exact pass9x8x2
  refine branches_step ?_ ?_
  · exact pass9x8x1
  exact branches_done

#print axioms pass9x8
end
end KiwiLean.S0047.FiniteCore.Prefix.FortyEight
