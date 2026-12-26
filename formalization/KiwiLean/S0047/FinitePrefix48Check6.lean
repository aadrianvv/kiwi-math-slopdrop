import KiwiLean.S0047.FinitePrefix48Book

namespace KiwiLean.S0047.FiniteCore.Prefix.FortyEight
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan9x4 : Plan :=
  .fork [reserve2,reserve2,.fork [reserve3,.route 53],
  .route 107]

theorem pass9x4 : start book 9 4 plan9x4 = true := by decide +kernel

def plan9x5 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 6 (.leaf 198) (.link 6 (.leaf 198) (.leaf 200))) (.leaf 27)) (.leaf 0)) (.leaf 0)),
  .route 14,.route 14,.route 14],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 415) (.leaf 0)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 258)) (.leaf 0)) (.leaf 0))],
  .route 50,.route 14,.route 14],.route 79,.route 79,.route 79],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 10 (.link 4 (.leaf 398) (.leaf 92)) (.link 5 (.leaf 59) (.link 4 (.leaf 0) (.leaf 92)))) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .rank],.route 81,.route 14,.route 14],.rank,.route 79,.route 79],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.link 0 (.leaf 177) (.leaf 92)) (.leaf 0)) (.link 5 (.leaf 109) (.leaf 92))) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .rank,.rank],.rank,.route 14,.route 14],.rank,.route 79,.route 79],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 6 (.link 0 (.leaf 396) (.link 4 (.leaf 0) (.leaf 92))) (.leaf 0)) (.link 5 (.leaf 109) (.leaf 92))) (.leaf 0)) (.leaf 0)),
  .rank,.rank,.rank],.rank,.route 14,.route 14],.rank,.route 79,.route 79],.rank,.rank,.rank],.rank,.route 115,
  .route 115],.route 2,.route 2,.route 2],reserve1,.route 54,.route 54,.route 54],reserve2,reserve2,.route 107,
  .route 52]

theorem pass9x5 : start book 9 5 plan9x5 = true := by decide +kernel

def plan9x6 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.route 14,.fork [.route 50],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 173) (.leaf 178)) (.link 5 (.leaf 16) (.leaf 109))) (.leaf 0)) (.leaf 0)) (.leaf 0))]]],
  .fork [.route 14,.fork [.route 14],
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 198) (.leaf 185)) (.leaf 223)) (.leaf 9)) (.leaf 0)) (.leaf 0)),
  .route 50],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.leaf 393) (.link 5 (.leaf 176) (.link 4 (.leaf 0) (.leaf 276)))) (.leaf 9)) (.leaf 0)) (.leaf 0))]]]],
  .fork [.fork [.route 14],.fork [.route 50,.route 14],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 310) (.leaf 176)) (.link 5 (.leaf 59) (.leaf 92))) (.leaf 0)) (.leaf 0)) (.leaf 0))],
  .route 50],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 310) (.leaf 176)) (.link 5 (.leaf 16) (.leaf 330))) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]],
  .fork [.fork [.route 185,
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 174) (.leaf 337)) (.link 5 (.leaf 59) (.leaf 92))) (.leaf 0)) (.leaf 0)) (.leaf 0))],
  .route 14],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 406) (.leaf 9)) (.link 5 (.leaf 367) (.leaf 109))) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .rank],.route 50],.rank],.rank,.rank],.fork [.fork [.route 14,.fork [.route 14],.fork [.route 50,.route 14],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 175) (.leaf 178)) (.link 5 (.leaf 16) (.leaf 109))) (.leaf 0)) (.leaf 0)) (.leaf 0))],
  .route 50],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 382) (.leaf 330)) (.link 5 (.leaf 6) (.leaf 379))) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]],
  .fork [.fork [.route 14,.route 14],
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 256) (.leaf 16)) (.link 5 (.leaf 415) (.leaf 9))) (.leaf 6)) (.leaf 0)) (.leaf 0)),
  .route 50,.route 14],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 297) (.leaf 173)) (.link 5 (.leaf 109) (.leaf 92))) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .rank],.route 50],.rank],.fork [.fork [.fork [.route 185],
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 297) (.leaf 174)) (.link 5 (.leaf 109) (.leaf 92))) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .rank],.route 14],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 415) (.leaf 110)) (.link 5 (.leaf 32) (.leaf 59))) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .route 14,.route 14],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 415) (.leaf 110)) (.link 5 (.leaf 16) (.leaf 109))) (.leaf 0)) (.leaf 0)) (.leaf 0))],
  .route 50,.route 14],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 191) (.leaf 122)) (.link 5 (.leaf 109) (.leaf 92))) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .rank],.rank,.route 14],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 275) (.leaf 92)) (.link 5 (.leaf 122) (.leaf 109))) (.leaf 6)) (.leaf 0)) (.leaf 0)),
  .rank,.rank],.rank,.route 14],.rank,.rank],.rank,.rank],.rank,.rank],.fork [.fork [.fork [.fork [.route 14],
  .fork [.route 14,.route 14],
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 8 (.leaf 382) (.link 5 (.leaf 415) (.leaf 47))) (.leaf 4)) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .route 50,.route 14],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 383) (.leaf 382)) (.link 5 (.leaf 16) (.leaf 109))) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .rank],.route 50],.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 111) (.leaf 415)) (.link 5 (.leaf 32) (.leaf 59))) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .route 14,.route 14],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 111) (.leaf 415)) (.link 5 (.leaf 16) (.leaf 109))) (.leaf 0)) (.leaf 0)) (.leaf 0))],
  .route 50,.route 14],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 191) (.leaf 123)) (.link 5 (.leaf 109) (.leaf 92))) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .route 185],.rank,.route 14],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 8 (.link 5 (.leaf 177) (.leaf 47)) (.leaf 419)) (.leaf 4)) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .route 11,.route 11,.route 11],.route 42,.route 42,.route 42],.route 70,.route 70,.route 70],.rank,.rank,
  .rank],.route 2,.route 2,.route 2,.route 2],.fork [.fork [.fork [.fork [.fork [.route 14,.route 14],
  .fork [.route 50,.route 14,.route 14],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 260) (.leaf 415)) (.link 5 (.leaf 16) (.leaf 109))) (.leaf 0)) (.leaf 0)) (.leaf 0))],
  .route 50,.route 14],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 6 (.leaf 198) (.link 6 (.leaf 198) (.leaf 0))) (.leaf 432)) (.leaf 0)) (.leaf 0)),
  .route 12,.route 12,.route 12],.route 44,.route 44,.route 44],.route 72,.route 72,.route 72],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 221) (.leaf 415)) (.link 5 (.leaf 59) (.leaf 92))) (.leaf 0)) (.leaf 0)) (.leaf 0))],
  .route 48,.route 14,.route 14],.route 77,.route 77,.route 77],.rank,.route 72,.route 72],.rank,.rank,.rank],
  .route 18,.route 2,.route 2,.route 2],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 307) (.leaf 92)) (.link 6 (.leaf 109) (.link 4 (.leaf 1) (.leaf 92)))) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .rank,.rank],.rank,.route 14,.route 14],.rank,.rank,.rank],.rank,.route 7,.route 7],.rank,.route 64,.route 64],
  .route 18,.route 2,.route 2],reserve0,.route 56,.route 21],.fork [.fork [.fork [.fork [.fork [.fork [.route 14,
  .route 14,.route 14],
  .fork [.unit (.link 0 (.link 0 (.link 0 (.leaf 56) (.link 6 (.leaf 198) (.link 6 (.leaf 198) (.leaf 0)))) (.leaf 0)) (.leaf 0)),
  .route 13,.route 13,.route 13],.route 45,.route 45,.route 45],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 22) (.leaf 415)) (.link 5 (.leaf 59) (.leaf 92))) (.leaf 0)) (.leaf 0)) (.leaf 0))],
  .route 49,.route 14,.route 14],.route 78,.route 45,.route 45],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 144) (.leaf 177)) (.link 5 (.leaf 59) (.leaf 92))) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .rank],.route 80,.route 14,.route 14],.rank,.route 45,.route 45],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 134) (.leaf 383)) (.link 5 (.leaf 109) (.leaf 92))) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .rank,.rank],.rank,.route 14,.route 14],.rank,.route 45,.route 45],.rank,.rank,.rank],.rank,.route 65,
  .route 65],.route 2,.route 2,.route 2],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 143) (.leaf 92)) (.link 6 (.leaf 109) (.link 4 (.leaf 1) (.leaf 92)))) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .rank,.rank,.rank],.rank,.route 14,.route 14],.rank,.route 45,.route 45],.rank,.route 36,.route 36],.rank,
  .route 114,.route 114],.route 1,.route 1,.route 1],.route 16,.route 16,.route 16],reserve2,reserve0,.route 52,
  .route 52]

theorem pass9x6 : start book 9 6 plan9x6 = true := by decide +kernel

#print axioms pass9x6
end
end KiwiLean.S0047.FiniteCore.Prefix.FortyEight
