import KiwiLean.S0047.FinitePrefix48Book

namespace KiwiLean.S0047.FiniteCore.Prefix.FortyEight
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan10x5 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.route 14,.route 14,.route 14],
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 6 (.leaf 198) (.link 6 (.leaf 198) (.leaf 200))) (.leaf 223)) (.leaf 0)) (.leaf 0)),
  .route 50,.route 14,.route 14],.route 79,.route 79,.route 79],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.link 0 (.leaf 415) (.leaf 215)) (.leaf 0)) (.link 5 (.leaf 59) (.leaf 92))) (.leaf 0)) (.leaf 0)) (.leaf 0))],
  .route 81,.route 14,.route 14],.route 122,.route 79,.route 79],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.link 0 (.leaf 275) (.leaf 177)) (.leaf 0)) (.link 5 (.leaf 59) (.leaf 92))) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .rank],.route 123,.route 14,.route 14],.rank,.route 79,.route 79],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 6 (.leaf 396) (.leaf 59)) (.link 4 (.leaf 200) (.link 0 (.leaf 92) (.leaf 92)))) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .rank,.rank],.rank,.route 14,.route 14],.rank,.route 79,.route 79],.rank,.rank,.rank],.rank,.route 115,
  .route 115],.route 2,.route 2,.route 2],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 10 (.link 4 (.link 0 (.leaf 360) (.leaf 92)) (.leaf 0)) (.link 5 (.leaf 109) (.leaf 288))) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .rank,.rank,.rank],.rank,.route 14,.route 14],.rank,.route 79,.route 79],.rank,.route 72,.route 72],.rank,
  .route 189,.route 189],.route 18,.route 2,.route 2],.route 54,.route 54,.route 54],reserve2,reserve2,
  .route 107,
  .route 52]

theorem pass10x5 : start book 10 5 plan10x5 = true := by decide +kernel

def plan10x6 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.route 79,.route 79],.fork [.route 79,.route 79,.route 79],
  .fork [.route 14,.fork [.route 14],.route 79,.route 79],.fork [.fork [.route 81,.route 14],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 7 (.link 4 (.leaf 398) (.leaf 0)) (.link 5 (.leaf 371) (.leaf 92))) (.leaf 9)) (.leaf 0)) (.leaf 0)) (.leaf 0))],
  .route 50],.route 79],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 151) (.link 5 (.leaf 151) (.leaf 0))) (.link 5 (.leaf 109) (.leaf 92))) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 151) (.leaf 59)) (.link 5 (.link 5 (.leaf 151) (.leaf 0)) (.leaf 276))) (.leaf 0)) (.leaf 0)) (.leaf 0))]],
  .route 81],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 7 (.link 5 (.leaf 371) (.leaf 361)) (.link 4 (.leaf 0) (.leaf 324))) (.leaf 9)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 4 (.link 0 (.leaf 145) (.leaf 9)) (.leaf 0)) (.link 6 (.leaf 343) (.leaf 381))) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]]]]],
  .fork [.fork [.route 14,.route 79,.route 79,.route 79],.fork [.fork [.route 14],.fork [.route 50,.route 14],
  .route 79,.route 79],.fork [.fork [.route 185,.route 81,.route 14],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 0 (.link 4 (.leaf 264) (.leaf 92)) (.link 5 (.leaf 367) (.leaf 109))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .rank],.route 50],.route 79],.rank,.rank],.fork [.fork [.fork [.route 14,.route 14],
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 108) (.leaf 16)) (.link 5 (.leaf 415) (.leaf 110))) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .route 50,.route 14],.route 79,.route 79],.fork [.fork [.fork [.route 241],.route 81,.route 14],.rank,
  .route 79],.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.link 6 (.leaf 401) (.leaf 0)) (.leaf 122)) (.link 5 (.leaf 59) (.leaf 92))) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .rank],.rank,.route 14],.rank,.route 79],.rank,.rank],.rank,.rank],.fork [.fork [.fork [.route 14,
  .fork [.route 14],.route 79,.route 79,.route 79],.fork [.fork [.route 14,.route 14],
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 8 (.link 4 (.leaf 358) (.leaf 0)) (.link 5 (.leaf 415) (.leaf 47))) (.leaf 4)) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .route 50,.route 14],.route 79,.route 79],.fork [.fork [.fork [.route 185],.route 81,.route 14],.rank,
  .route 79],.rank,.rank],.fork [.fork [.fork [.route 11,.route 11,.route 11],.route 42,.route 42,.route 42],
  .route 70,.route 70,.route 70],.route 115,.route 115,.route 115],.route 2,.route 2,.route 2,.route 2],
  .fork [.fork [.fork [.fork [.fork [.route 14],.fork [.route 14,.route 14],.route 79,.route 79,.route 79],
  .fork [.fork [.route 12,.route 12,.route 12],.route 44,.route 44,.route 44],.route 72,.route 72,.route 72],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 8 (.link 5 (.link 0 (.leaf 177) (.leaf 47)) (.leaf 0)) (.leaf 419)) (.leaf 1)) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .route 48,.route 14,.route 14],.route 77,.route 77,.route 77],.route 118,.route 72,.route 72],.rank,.rank,
  .rank],.route 18,.route 2,.route 2,.route 2],.route 54,.route 54,.route 54,.route 21],
  .fork [.fork [.fork [.fork [.fork [.fork [.route 14,.route 14],.fork [.route 13,.route 13,.route 13],.route 45,
  .route 45,.route 45],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 256) (.leaf 59)) (.link 5 (.leaf 22) (.leaf 415))) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .route 49,.route 14,.route 14],.route 78,.route 45,.route 45],.route 119,.route 119,.route 119],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.link 0 (.leaf 415) (.leaf 13)) (.leaf 0)) (.link 5 (.leaf 59) (.leaf 92))) (.leaf 0)) (.leaf 0)) (.leaf 0))],
  .route 80,.route 14,.route 14],.route 121,.route 45,.route 45],.rank,.route 119,.route 119],.rank,.rank,.rank],
  .route 55,.route 2,.route 2,.route 2],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 0 (.link 5 (.leaf 153) (.leaf 59)) (.link 4 (.leaf 354) (.leaf 92))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .rank,.rank],.rank,.route 14,.route 14],.rank,.route 45,.route 45],.rank,.route 36,.route 36],.rank,.route 114,
  .route 114],.route 1,.route 1,.route 1],.route 16,.route 16,.route 16],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 0 (.link 5 (.leaf 153) (.leaf 109)) (.link 4 (.leaf 143) (.leaf 92))) (.leaf 0)) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .rank,.rank,.rank],.rank,.route 14,.route 14],.rank,.route 10,.route 10],.rank,.route 71,.route 71],.rank,
  .route 188,.route 188],.route 17,.route 2,.route 2],.route 53,.route 0,.route 0],.route 107,.route 52,
  .route 52]

theorem pass10x6 : start book 10 6 plan10x6 = true := by decide +kernel

#print axioms pass10x6
end
end KiwiLean.S0047.FiniteCore.Prefix.FortyEight
