import KiwiLean.S0047.FinitePrefixBranches
import KiwiLean.S0047.FinitePrefix48Book

namespace KiwiLean.S0047.FiniteCore.Prefix.FortyEight
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan10x7x7 : Plan :=
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 145) (.leaf 16)) (.link 6 (.leaf 333) (.leaf 179))) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .fork [.route 50],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.leaf 151) (.link 6 (.leaf 47) (.link 6 (.link 3 (.leaf 9) (.leaf 9)) (.leaf 345)))) (.leaf 0)) (.leaf 0)) (.leaf 0))]]],
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 7 (.leaf 268) (.link 5 (.leaf 382) (.leaf 178))) (.leaf 9)) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .fork [.route 50],.fork [.route 14,
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 7 (.leaf 268) (.link 5 (.leaf 371) (.leaf 400))) (.leaf 9)) (.leaf 0)) (.leaf 0)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 6 (.leaf 297) (.link 0 (.link 3 (.leaf 9) (.leaf 9)) (.leaf 345))) (.leaf 92)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]],
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 104) (.leaf 16)) (.link 5 (.leaf 173) (.leaf 178))) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .fork [.route 50],.fork [.route 14,
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 7 (.link 6 (.leaf 395) (.leaf 185)) (.leaf 301)) (.leaf 9)) (.leaf 0)) (.leaf 0)) (.leaf 0))]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 7 (.leaf 297) (.link 6 (.leaf 47) (.link 4 (.leaf 27) (.leaf 281)))) (.leaf 9)) (.leaf 0)) (.leaf 0)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 7 (.link 4 (.leaf 279) (.leaf 6)) (.link 5 (.leaf 371) (.leaf 92))) (.leaf 9)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 0 (.link 4 (.leaf 264) (.leaf 276)) (.link 3 (.leaf 6) (.link 0 (.leaf 9) (.leaf 9)))) (.leaf 9)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]],
  .fork [.fork [.route 14,
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 7 (.link 6 (.leaf 158) (.leaf 184)) (.leaf 47)) (.leaf 118)) (.leaf 0)) (.leaf 0)) (.leaf 0))]],
  .fork [.route 14,.fork [.route 50],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 7 (.link 5 (.leaf 176) (.leaf 6)) (.link 4 (.leaf 92) (.leaf 101))) (.leaf 9)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]],
  .fork [.fork [.route 185,
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 0 (.link 4 (.leaf 264) (.leaf 92)) (.link 3 (.leaf 6) (.link 0 (.leaf 6) (.leaf 27)))) (.leaf 9)) (.leaf 0)) (.leaf 0)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 6 (.leaf 358) (.link 5 (.leaf 297) (.leaf 118))) (.leaf 276)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 7 (.link 5 (.leaf 151) (.leaf 118)) (.link 4 (.leaf 6) (.leaf 322))) (.leaf 9)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]]],
  .fork [.fork [.fork [.route 14],
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 7 (.link 6 (.leaf 158) (.link 3 (.leaf 6) (.leaf 47))) (.leaf 47)) (.leaf 118)) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .route 50],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 10 (.leaf 382) (.link 5 (.leaf 118) (.link 0 (.leaf 118) (.leaf 276)))) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 7 (.link 5 (.leaf 177) (.leaf 6)) (.link 4 (.leaf 92) (.leaf 101))) (.leaf 9)) (.leaf 0)) (.leaf 0)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 6 (.leaf 359) (.link 5 (.leaf 297) (.leaf 118))) (.leaf 276)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 7 (.link 5 (.leaf 331) (.leaf 122)) (.link 4 (.leaf 6) (.leaf 322))) (.leaf 9)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 7 (.link 5 (.leaf 297) (.leaf 110)) (.link 4 (.leaf 6) (.leaf 361))) (.leaf 9)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 7 (.leaf 424) (.leaf 101)) (.link 3 (.leaf 6) (.leaf 433))) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 7 (.leaf 180) (.link 4 (.leaf 6) (.leaf 276))) (.link 3 (.leaf 6) (.leaf 433))) (.leaf 0)) (.leaf 0)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 104) (.leaf 113)) (.link 5 (.leaf 359) (.leaf 330))) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 7 (.link 5 (.leaf 331) (.leaf 122)) (.leaf 361)) (.leaf 94)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 104) (.leaf 88)) (.link 5 (.leaf 289) (.leaf 381))) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 6 (.leaf 113) (.leaf 437)) (.link 4 (.leaf 76) (.leaf 399))) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]]]]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 10 (.link 7 (.link 6 (.leaf 393) (.leaf 185)) (.link 4 (.leaf 9) (.leaf 16))) (.leaf 4)) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .fork [.route 50],.fork [.route 14,
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 10 (.link 7 (.leaf 382) (.link 6 (.leaf 47) (.link 4 (.leaf 9) (.leaf 147)))) (.leaf 4)) (.leaf 0)) (.leaf 0)) (.leaf 0))]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 0 (.link 5 (.leaf 318) (.leaf 59)) (.link 3 (.leaf 9) (.link 0 (.leaf 9) (.leaf 27)))) (.leaf 4)) (.leaf 0)) (.leaf 0)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 7 (.link 5 (.leaf 371) (.leaf 92)) (.link 4 (.leaf 9) (.leaf 99))) (.leaf 9)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 10 (.leaf 119) (.link 6 (.leaf 276) (.link 6 (.link 3 (.leaf 9) (.leaf 9)) (.leaf 345)))) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]],
  .fork [.fork [.route 42],.route 70,.route 70,.route 70,.route 70],.fork [.fork [.route 42,.route 42,.route 42],
  .route 70,.route 70,.route 70],.fork [.fork [.fork [.route 11,.route 11],.route 42,.route 42],.route 70,
  .route 70],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 76) (.leaf 80)) (.link 6 (.leaf 109) (.link 4 (.leaf 4) (.leaf 276)))) (.leaf 0)) (.leaf 0)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 8 (.link 5 (.leaf 88) (.leaf 177)) (.link 4 (.leaf 6) (.leaf 322))) (.leaf 4)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]],
  .route 11],.route 42],.route 70],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 48) (.leaf 110)) (.link 5 (.leaf 113) (.leaf 407))) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]]]]]]]],
  .route 2,.route 2,.route 2,.route 2,.route 2],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.leaf 378) (.link 5 (.leaf 382) (.link 5 (.leaf 1) (.leaf 178)))) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .fork [.route 44],.route 72,.route 72,.route 72,.route 72],.fork [.fork [.route 77,.route 77],.fork [.route 44,
  .route 44,.route 44],.route 72,.route 72,.route 72],.fork [.fork [.route 14,.route 77,.route 77,.route 77],
  .fork [.fork [.route 12,.route 12],.route 44,.route 44],.route 72,.route 72],.fork [.fork [.fork [.route 180,
  .route 48,.route 14],.route 77,.route 77],reserve1,.route 72],reserve1,reserve1],.route 18,.route 2,.route 2,
  .route 2,.route 2],.fork [.fork [.fork [.fork [.route 14,.fork [.route 14],
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 8 (.link 5 (.leaf 120) (.leaf 378)) (.leaf 419)) (.leaf 1)) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .route 50],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 8 (.link 4 (.leaf 171) (.leaf 1)) (.link 5 (.leaf 176) (.leaf 276))) (.leaf 1)) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]],
  .fork [.fork [.route 12],.route 44,.route 44,.route 44],.route 7,.route 7,.route 7],
  .fork [.fork [.fork [.route 14,.route 14],.route 77,.route 77,.route 77],.route 34,.route 7,.route 7],
  .route 64,.route 64,.route 64],.route 18,.route 2,.route 2,.route 2],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 152) (.leaf 59)) (.link 5 (.link 0 (.leaf 152) (.leaf 47)) (.leaf 1))) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .route 46,.route 14,.route 14],.route 74,.route 74,.route 74],.route 116,.route 7,.route 7],.rank,.route 64,
  .route 64],.route 18,.route 2,.route 2],.route 56,.route 21,
  .route 21]

theorem pass10x7x7 : verify book 64 [10,7,7] 7 24 plan10x7x7 = true := by decide +kernel

def plan10x7x6 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.route 45],.fork [.route 45,.route 45],.fork [.route 78,.route 45,
  .route 45],.fork [.fork [.route 14],.route 78,.route 45],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 10 (.leaf 26) (.link 6 (.leaf 92) (.link 6 (.link 3 (.leaf 9) (.leaf 9)) (.link 3 (.leaf 9) (.leaf 47))))) (.leaf 0)) (.leaf 0)) (.leaf 0))],
  .route 49],.route 78],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.leaf 34) (.link 7 (.link 5 (.leaf 333) (.leaf 337)) (.leaf 361))) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]]]],
  .fork [.fork [.route 45,.route 45,.route 45],.fork [.route 14,.route 78,.route 45,.route 45],
  .fork [.fork [.route 49,.route 14],.route 78,.route 45],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 0 (.link 4 (.leaf 143) (.leaf 92)) (.link 3 (.leaf 6) (.link 0 (.leaf 9) (.leaf 9)))) (.leaf 9)) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 10 (.leaf 26) (.link 6 (.leaf 276) (.link 6 (.link 3 (.leaf 9) (.leaf 9)) (.link 3 (.leaf 6) (.leaf 47))))) (.leaf 0)) (.leaf 0)) (.leaf 0))]],
  .route 49],.route 78],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 265) (.leaf 39)) (.link 5 (.leaf 333) (.leaf 381))) (.leaf 0)) (.leaf 0)) (.leaf 0))]]]]]]]],
  .fork [.fork [.fork [.route 14],.fork [.route 13,.route 13],.route 45,.route 45],.fork [.fork [.route 184,
  .route 49,.route 14],.route 78,.route 45],.rank,.rank],.fork [.fork [.fork [.fork [.route 236],.route 80,
  .route 14],.rank,.route 45],.rank,.rank],.rank,.rank],.fork [.fork [.fork [.route 13,.route 45,.route 45,
  .route 45],.fork [.fork [.route 14],.route 78,.route 45,.route 45],.fork [.fork [.route 185,.route 49,
  .route 14],.route 78,.route 45],.rank,.rank],.fork [.fork [.fork [.route 11,.route 11],.route 8,.route 8,
  .route 8],.route 35,.route 35,.route 35],.route 65,.route 65,.route 65],.route 2,.route 2,.route 2,.route 2],
  .fork [.fork [.fork [.fork [.route 14,.fork [.route 13],.route 45,.route 45,.route 45],.fork [.fork [.route 12,
  .route 12],.route 9,.route 9,.route 9],.route 36,.route 36,.route 36],.fork [.fork [.fork [.route 48,.route 14,
  .route 14],.route 41,.route 41,.route 41],.route 69,.route 36,.route 36],.route 114,.route 114,.route 114],
  .route 1,.route 1,.route 1,.route 1],.route 16,.route 16,.route 16,
  .route 16]

theorem pass10x7x6 : verify book 64 [10,7,6] 6 25 plan10x7x6 = true := by decide +kernel

def plan10x7x5 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.route 14],.fork [.route 13,.route 13],.route 10,.route 10,
  .route 10],.fork [.fork [.route 49,.route 14,.route 14],.route 43,.route 10,.route 10],.route 71,.route 71,
  .route 71],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 8 (.link 5 (.leaf 177) (.leaf 47)) (.leaf 419)) (.leaf 3)) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .route 47,.route 14,.route 14],.route 76,.route 10,.route 10],.route 117,.route 71,.route 71],.rank,.rank,
  .rank],.route 17,.route 2,.route 2,.route 2],.route 53,.route 0,.route 0,
  .route 0]

theorem pass10x7x5 : verify book 64 [10,7,5] 5 26 plan10x7x5 = true := by decide +kernel

def plan10x7x4 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 153) (.leaf 59)) (.link 5 (.leaf 335) (.leaf 143))) (.leaf 0)) (.leaf 0)) (.leaf 0)),
  .rank,.rank],.rank,.route 14,.route 14],.rank,.route 10,.route 10],.rank,.route 71,.route 71],.rank,.route 113,
  .route 113],.route 17,.route 2,.route 2],.route 15,.route 0,
  .route 0]

theorem pass10x7x4 : verify book 64 [10,7,4] 4 27 plan10x7x4 = true := by decide +kernel

def plan10x7x3 : Plan :=
  .route 52

theorem pass10x7x3 : verify book 64 [10,7,3] 3 28 plan10x7x3 = true := by decide +kernel

def plan10x7x2 : Plan :=
  .route 52

theorem pass10x7x2 : verify book 64 [10,7,2] 2 29 plan10x7x2 = true := by decide +kernel

def plan10x7x1 : Plan :=
  .route 52

theorem pass10x7x1 : verify book 64 [10,7,1] 1 30 plan10x7x1 = true := by decide +kernel

def plan10x7 : Plan :=
  .fork [plan10x7x7,plan10x7x6,plan10x7x5,plan10x7x4,plan10x7x3,plan10x7x2,plan10x7x1]

theorem pass10x7 : start book 10 7 plan10x7 = true := by
  refine verify_fork (by decide) ?_
  refine branches_step ?_ ?_
  · exact pass10x7x7
  refine branches_step ?_ ?_
  · exact pass10x7x6
  refine branches_step ?_ ?_
  · exact pass10x7x5
  refine branches_step ?_ ?_
  · exact pass10x7x4
  refine branches_step ?_ ?_
  · exact pass10x7x3
  refine branches_step ?_ ?_
  · exact pass10x7x2
  refine branches_step ?_ ?_
  · exact pass10x7x1
  exact branches_done

#print axioms pass10x7
end
end KiwiLean.S0047.FiniteCore.Prefix.FortyEight
