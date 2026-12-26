import KiwiLean.S0047.FinitePrefix48Book

namespace KiwiLean.S0047.FiniteCore.Prefix.FortyEight
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan8x3 : Plan :=
  .fork [reserve2,.fork [reserve3,.fork [.rank]],
  .fork [.fork [.rank]]]

theorem pass8x3 : start book 8 3 plan8x3 = true := by decide +kernel

def plan8x4 : Plan :=
  .fork [reserve2,reserve2,.fork [reserve3,.route 53],
  .fork [.fork [.rank]]]

theorem pass8x4 : start book 8 4 plan8x4 = true := by decide +kernel

def plan8x5 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 199) (.link 5 (.leaf 415) (.leaf 0))) (.leaf 258)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 0 (.leaf 409) (.link 4 (.link 0 (.leaf 256) (.leaf 92)) (.leaf 47))) (.leaf 0)) (.leaf 0))],
  .route 14,.route 14,.route 14],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 6 (.leaf 198) (.link 4 (.leaf 0) (.leaf 92))) (.link 5 (.leaf 16) (.leaf 109))) (.leaf 0)) (.leaf 0)),
  .rank],.route 50,.route 14,.route 14],.rank,.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 6 (.leaf 422) (.leaf 215)) (.link 5 (.leaf 59) (.leaf 92))) (.leaf 0)) (.leaf 0)),
  .rank,.rank],.rank,.route 14,.route 14],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 7 (.leaf 424) (.leaf 92)) (.link 4 (.leaf 0) (.link 0 (.leaf 0) (.link 0 (.leaf 6) (.leaf 92))))) (.leaf 0)),
  .rank,.rank,.rank],.rank,.route 14,.route 14],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,
  .route 2,.route 2,.route 2],reserve1,reserve1,reserve1,.route 56],reserve2,reserve2,.fork [reserve3,.route 15],
  .route 52]

theorem pass8x5 : start book 8 5 plan8x5 = true := by decide +kernel

def plan8x6 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.route 14,.fork [.route 14],
  .fork [.unit (.link 0 (.link 10 (.link 8 (.leaf 198) (.link 5 (.leaf 176) (.leaf 16))) (.leaf 223)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.leaf 382) (.link 5 (.leaf 385) (.leaf 92))) (.leaf 27)) (.leaf 0)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 181) (.leaf 184)) (.leaf 276)) (.leaf 223)) (.leaf 0))]]]],
  .fork [.route 14,.fork [.route 14],
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 198) (.leaf 185)) (.leaf 27)) (.leaf 9)) (.leaf 0)) (.leaf 0)),
  .route 14],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 6 (.leaf 173) (.link 3 (.leaf 9) (.leaf 47))) (.link 5 (.leaf 16) (.leaf 109))) (.leaf 0)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 31) (.leaf 276)) (.leaf 185)) (.leaf 27)) (.leaf 9)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 6 (.leaf 367) (.leaf 179)) (.link 5 (.leaf 16) (.leaf 330))) (.leaf 0)) (.leaf 0))]]]]],
  .fork [.fork [.route 14,.route 14],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 199) (.link 5 (.leaf 256) (.leaf 371))) (.leaf 9)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 7 (.leaf 409) (.link 4 (.leaf 358) (.leaf 9))) (.leaf 92)) (.leaf 0)) (.leaf 0))],
  .route 14],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 371) (.leaf 92)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 9)) (.leaf 0)) (.leaf 0)),
  .rank],.rank],.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 6 (.leaf 194) (.leaf 337)) (.link 5 (.leaf 59) (.leaf 92))) (.leaf 0)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 4 (.leaf 310) (.leaf 32)) (.link 5 (.leaf 406) (.leaf 109))) (.leaf 0)) (.leaf 0)),
  .rank],.route 14],.rank,.rank],.rank,.rank],.fork [.fork [.fork [.route 14],.fork [.route 14,.route 14],
  .fork [.unit (.link 0 (.link 10 (.leaf 210) (.link 8 (.leaf 382) (.link 6 (.leaf 198) (.leaf 47)))) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 6 (.leaf 175) (.leaf 402)) (.link 5 (.leaf 16) (.leaf 109))) (.leaf 0)) (.leaf 0))],
  .route 14],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 385) (.leaf 92)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 6)) (.leaf 0)) (.leaf 0)),
  .rank],.rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 6 (.leaf 289) (.leaf 198)) (.link 5 (.leaf 32) (.leaf 59))) (.leaf 0)) (.leaf 0)),
  .route 14,.route 14],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 415) (.leaf 9)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 6)) (.leaf 0)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 416) (.leaf 9)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 6)) (.leaf 0)) (.leaf 0)),
  .rank],.route 14],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 6 (.link 5 (.leaf 297) (.leaf 9)) (.leaf 92)) (.link 5 (.leaf 59) (.leaf 92))) (.leaf 0)) (.leaf 0)),
  .rank],.rank,.route 14],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 199) (.link 5 (.leaf 415) (.leaf 0))) (.leaf 94)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 0 (.leaf 409) (.link 4 (.link 0 (.leaf 88) (.leaf 92)) (.leaf 47))) (.leaf 0)) (.leaf 0))],
  .route 14,.route 14],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 177) (.leaf 16)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 6)) (.leaf 0)) (.leaf 0)),
  .rank],.rank,.route 14],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 297) (.leaf 109)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 6)) (.leaf 0)) (.leaf 0)),
  .rank,.rank],.rank,.route 14],.rank,.rank],.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.route 14,.route 14],
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 6 (.leaf 290) (.leaf 198)) (.link 5 (.leaf 32) (.leaf 59))) (.leaf 0)) (.leaf 0)),
  .route 14,.route 14],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 7 (.leaf 382) (.link 5 (.leaf 415) (.leaf 4))) (.leaf 92)) (.leaf 0)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 9 (.link 6 (.leaf 422) (.leaf 185)) (.leaf 27)) (.leaf 4)) (.leaf 0)) (.leaf 0)),
  .rank],.route 14],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 4 (.leaf 256) (.leaf 47)) (.leaf 419)) (.leaf 9)) (.leaf 4)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 415) (.leaf 4)) (.link 4 (.leaf 32) (.leaf 92))) (.leaf 9)) (.leaf 0)) (.leaf 0))],
  .route 14,.route 14],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 7 (.leaf 358) (.link 5 (.leaf 92) (.link 3 (.leaf 4) (.leaf 47)))) (.leaf 92)) (.leaf 0)) (.leaf 0)),
  .rank],.rank,.route 14],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 4 (.leaf 377) (.leaf 9)) (.link 5 (.leaf 406) (.leaf 109))) (.leaf 0)) (.leaf 0)),
  .rank,.rank],.rank,.route 14],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 383) (.leaf 47)) (.leaf 419)) (.leaf 6)) (.leaf 0)) (.leaf 0))],
  .route 11,.route 11,.route 11],.route 42,.route 42,.route 42],.rank,.rank,.rank],.rank,.rank,.rank],.route 2,
  .route 2,.route 2,.route 2],.fork [.fork [.fork [.fork [.fork [.route 14,.route 14,.route 14],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 198) (.link 6 (.leaf 198) (.leaf 1))) (.leaf 223)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 0 (.leaf 409) (.link 4 (.link 0 (.leaf 90) (.leaf 92)) (.leaf 47))) (.leaf 0)) (.leaf 0))],
  .route 14,.route 14],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 7 (.leaf 315) (.link 5 (.leaf 92) (.leaf 178))) (.leaf 92)) (.leaf 0)) (.leaf 0)),
  .rank],.rank,.route 14],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 5 (.leaf 241) (.leaf 59)) (.link 6 (.leaf 198) (.leaf 92))) (.leaf 0)) (.leaf 0))],
  .route 12,.route 12,.route 12],.route 44,.route 44,.route 44],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 6 (.leaf 307) (.leaf 401)) (.link 5 (.leaf 59) (.leaf 92))) (.leaf 0)) (.leaf 0)),
  .rank],.route 48,.route 14,.route 14],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 7 (.leaf 360) (.link 5 (.leaf 92) (.link 3 (.leaf 4) (.leaf 47)))) (.leaf 92)) (.leaf 0)) (.leaf 0)),
  .rank,.rank],.rank,.route 14,.route 14],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.route 29,.route 29],
  .route 2,.route 2,.route 2],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 6 (.leaf 422) (.leaf 207)) (.link 5 (.leaf 109) (.leaf 92))) (.leaf 0)) (.leaf 0)),
  .rank,.rank,.rank],.rank,.route 14,.route 14],.rank,.rank,.rank],.rank,.route 7,.route 7],.rank,.route 64,
  .route 64],.rank,.route 2,.route 2],reserve0,.route 56,.route 21],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 6 (.leaf 138) (.leaf 198)) (.link 5 (.leaf 32) (.leaf 59))) (.leaf 0)) (.leaf 0)),
  .route 14,.route 14,.route 14],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 6 (.leaf 138) (.leaf 198)) (.link 5 (.leaf 16) (.leaf 109))) (.leaf 0)) (.leaf 0))],
  .route 13,.route 13,.route 13],.route 45,.route 45,.route 45],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.leaf 34) (.link 6 (.leaf 92) (.link 0 (.leaf 92) (.link 3 (.leaf 47) (.leaf 47))))) (.leaf 0)) (.leaf 0)),
  .rank],.route 49,.route 14,.route 14],.rank,.route 45,.route 45],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 6 (.leaf 422) (.leaf 13)) (.link 5 (.leaf 59) (.leaf 92))) (.leaf 0)) (.leaf 0)),
  .rank,.rank],.rank,.route 14,.route 14],.rank,.route 45,.route 45],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 6 (.link 5 (.leaf 153) (.leaf 4)) (.leaf 92)) (.link 5 (.leaf 109) (.leaf 92))) (.leaf 0)) (.leaf 0)),
  .rank,.rank,.rank],.rank,.route 14,.route 14],.rank,.route 45,.route 45],.rank,.rank,.rank],.rank,.route 65,
  .route 65],.route 2,.route 2,.route 2],reserve1,.route 16,.route 16,.route 16],reserve2,reserve0,.route 52,
  .route 52]

theorem pass8x6 : start book 8 6 plan8x6 = true := by decide +kernel

#print axioms pass8x6
end
end KiwiLean.S0047.FiniteCore.Prefix.FortyEight
