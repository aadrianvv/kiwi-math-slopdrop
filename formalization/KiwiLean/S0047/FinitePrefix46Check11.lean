import KiwiLean.S0047.FinitePrefixBranches
import KiwiLean.S0047.FinitePrefix46Book

namespace KiwiLean.S0047.FiniteCore.Prefix.FortySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan9x7x7 : Plan :=
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 4 (.leaf 145) (.leaf 9)) (.link 5 (.leaf 145) (.leaf 173))) (.leaf 0)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 4 (.leaf 145) (.leaf 9)) (.link 5 (.link 0 (.leaf 151) (.leaf 32)) (.leaf 9))) (.leaf 0)) (.leaf 0))]],
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 6 (.leaf 156) (.link 0 (.link 3 (.leaf 9) (.leaf 9)) (.leaf 185))) (.leaf 9)) (.leaf 0)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 6 (.leaf 156) (.link 0 (.link 3 (.leaf 9) (.leaf 9)) (.link 3 (.leaf 9) (.leaf 27)))) (.leaf 9)) (.leaf 0)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 151) (.link 4 (.leaf 47) (.leaf 147))) (.leaf 9)) (.leaf 6)) (.leaf 0)) (.leaf 0))]]],
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 179) (.leaf 178)) (.link 3 (.leaf 6) (.leaf 9))) (.leaf 6)) (.leaf 0)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 6 (.leaf 182) (.link 6 (.leaf 118) (.leaf 185))) (.leaf 9)) (.leaf 0)) (.leaf 0))],
  .fork [.route 23,
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 156) (.link 3 (.leaf 9) (.leaf 47))) (.link 3 (.leaf 6) (.leaf 9))) (.leaf 9)) (.leaf 0)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 151) (.leaf 92)) (.link 4 (.leaf 9) (.leaf 101))) (.leaf 9)) (.leaf 0)) (.leaf 0))]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 88) (.leaf 27)) (.link 5 (.leaf 176) (.leaf 16))) (.leaf 6)) (.leaf 0)) (.leaf 0))],
  .fork [.route 23,
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 180) (.leaf 178)) (.link 3 (.leaf 6) (.leaf 9))) (.leaf 6)) (.leaf 0)) (.leaf 0))]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 151) (.leaf 110)) (.link 4 (.leaf 32) (.leaf 47))) (.leaf 6)) (.leaf 0)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 113) (.leaf 16)) (.link 4 (.leaf 92) (.leaf 147))) (.leaf 6)) (.leaf 0)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 262) (.leaf 276)) (.link 4 (.leaf 9) (.leaf 277))) (.leaf 6)) (.leaf 0)) (.leaf 0))]]]]],
  .fork [.fork [.route 23,
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 88) (.leaf 27)) (.link 5 (.leaf 177) (.leaf 16))) (.leaf 6)) (.leaf 0)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 6 (.leaf 113) (.link 0 (.leaf 92) (.leaf 185))) (.leaf 118)) (.leaf 0)) (.leaf 0))]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 198) (.leaf 118)) (.link 3 (.leaf 6) (.leaf 9))) (.leaf 6)) (.leaf 0)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 6 (.leaf 113) (.link 0 (.leaf 92) (.link 3 (.leaf 9) (.leaf 27)))) (.leaf 118)) (.leaf 0)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 88) (.leaf 16)) (.link 4 (.leaf 262) (.leaf 276))) (.leaf 6)) (.leaf 0)) (.leaf 0))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 76) (.leaf 6)) (.link 4 (.leaf 310) (.leaf 322))) (.leaf 6)) (.leaf 0)) (.leaf 0))]]]]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 104) (.leaf 92)) (.link 3 (.leaf 47) (.leaf 66))) (.leaf 6)) (.leaf 0)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 104) (.leaf 276)) (.link 3 (.leaf 27) (.leaf 66))) (.leaf 6)) (.leaf 0)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 76) (.leaf 6)) (.link 4 (.leaf 311) (.leaf 322))) (.leaf 6)) (.leaf 0)) (.leaf 0))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 76) (.leaf 6)) (.link 4 (.leaf 265) (.leaf 361))) (.leaf 6)) (.leaf 0)) (.leaf 0))]]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 88) (.leaf 381)) (.link 3 (.leaf 6) (.leaf 66))) (.leaf 6)) (.leaf 0)) (.leaf 0))]]]]]]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 6 (.leaf 86) (.link 6 (.leaf 185) (.leaf 184))) (.leaf 9)) (.leaf 0)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 6 (.link 0 (.link 5 (.leaf 119) (.leaf 27)) (.leaf 185)) (.leaf 9)) (.leaf 9)) (.leaf 0)) (.leaf 0))],
  .fork [.route 23,
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 119) (.link 4 (.leaf 47) (.leaf 147))) (.leaf 16)) (.leaf 9)) (.leaf 0)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 151) (.leaf 92)) (.link 4 (.leaf 9) (.leaf 102))) (.leaf 9)) (.leaf 0)) (.leaf 0))]]]],
  .fork [.route 54,.route 11,.route 11,.route 11,.route 11],.route 38,.route 38,.route 38,.route 38],
  .fork [.fork [.fork [.route 60],.route 43,.route 43,.route 43,.route 43],.fork [.fork [.route 54,.route 54,
  .route 54],.route 11,.route 11,.route 11],.route 14,.route 14,.route 14],.fork [.fork [.fork [.route 23,
  .fork [.route 23],
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 6 (.leaf 198) (.link 6 (.leaf 4) (.leaf 184))) (.leaf 25)) (.leaf 0)) (.leaf 0)),
  .route 60],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 7 (.link 5 (.leaf 298) (.leaf 16)) (.link 4 (.leaf 33) (.leaf 276))) (.leaf 16)) (.leaf 0)) (.leaf 0))]]]],
  .route 43,.route 43,.route 43],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 198) (.link 3 (.leaf 4) (.leaf 47))) (.leaf 25)) (.leaf 6)) (.leaf 0)) (.leaf 0)),
  .route 20,.route 20],.route 54,.route 54],.route 11,.route 11],.route 14,.route 14],.route 4,.route 4,
  .route 4],.fork [.fork [.fork [.route 56,.route 13,.route 13,.route 13,.route 13],.fork [.fork [.route 62],
  .route 45,.route 13,.route 13,.route 13],.fork [.fork [.route 23,.fork [.route 62],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 3 (.leaf 253) (.leaf 6)) (.link 6 (.leaf 92) (.leaf 185))) (.leaf 6)) (.leaf 0)) (.leaf 0))]]],
  .route 45,.route 13,.route 13],.fork [.fork [.fork [.route 62,.route 23],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 88) (.leaf 16)) (.link 4 (.leaf 1) (.link 0 (.leaf 47) (.leaf 92)))) (.leaf 6)) (.leaf 0)) (.leaf 0))],
  .route 62],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 7 (.link 8 (.leaf 338) (.link 4 (.leaf 16) (.leaf 322))) (.leaf 118)) (.leaf 1)) (.leaf 0)) (.leaf 0))]]]]],
  .route 45,.route 13],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 3 (.leaf 221) (.leaf 69)) (.link 5 (.leaf 109) (.leaf 276))) (.leaf 6)) (.leaf 0)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 88) (.leaf 6)) (.link 4 (.leaf 47) (.leaf 322))) (.leaf 6)) (.leaf 1)) (.leaf 0)) (.leaf 0))]]],
  .route 62],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 325) (.leaf 381)) (.link 4 (.leaf 6) (.leaf 84))) (.leaf 1)) (.leaf 0)) (.leaf 0))]]]]]]],
  .route 45],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 88) (.link 4 (.leaf 94) (.leaf 404))) (.leaf 6)) (.leaf 1)) (.leaf 0)) (.leaf 0))]]]]]]]]]]],
  .fork [.fork [.fork [.route 23,
  .fork [.unit (.link 0 (.link 0 (.link 0 (.leaf 17) (.link 6 (.leaf 171) (.link 5 (.leaf 47) (.leaf 178)))) (.leaf 0)) (.leaf 0))]],
  .fork [.route 56,.route 56,.route 56],.route 13,.route 13,.route 13],.fork [.fork [.route 20,.route 54,
  .route 54,.route 54],.route 11,.route 11,.route 11],.route 38,.route 38,.route 38],
  .fork [.fork [.fork [.fork [.route 23],.fork [.route 60,.route 23],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 7 (.leaf 171) (.link 5 (.leaf 92) (.link 3 (.leaf 4) (.leaf 47)))) (.leaf 220)) (.leaf 0)) (.leaf 0))],
  .route 60],.rank],.route 43,.route 13,.route 13],.route 5,.route 5,.route 5],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 4 (.link 0 (.leaf 172) (.leaf 4)) (.leaf 4)) (.link 5 (.leaf 47) (.leaf 109))) (.leaf 1)) (.leaf 0)) (.leaf 0)),
  .rank],.route 60,.route 23],.rank,.rank],.route 43,.route 13],.route 5,.route 5],.route 4,.route 4],.route 2,
  .route 2,.route 2,.route 2,
  .route 2]

theorem pass9x7x7 : verify book 64 [9,7,7] 7 23 plan9x7x7 = true := by decide +kernel

def plan9x7x6 : Plan :=
  .fork [.fork [.fork [.fork [.route 57,.fork [.route 57],.route 46,.route 46,.route 46,.route 46],
  .fork [.fork [.route 57,.route 57],.fork [.route 22,.route 57,.route 57],.route 46,.route 46,.route 46],
  .fork [.fork [.route 23,.fork [.route 22],.route 57,.route 57],.fork [.fork [.route 63,.route 23],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 56) (.leaf 9)) (.link 5 (.leaf 177) (.leaf 92))) (.leaf 6)) (.leaf 0)) (.leaf 0))],
  .route 22],.route 57],.route 46,.route 46],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.leaf 198) (.link 4 (.leaf 135) (.leaf 80))) (.leaf 6)) (.leaf 0)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 18) (.leaf 27)) (.link 5 (.leaf 177) (.leaf 92))) (.leaf 6)) (.leaf 0)) (.leaf 0))],
  .route 23],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 144) (.leaf 69)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 6)) (.leaf 0)) (.leaf 0)),
  .rank],.route 22],.route 57],.rank,.route 46],.rank,.rank],.fork [.fork [.fork [.route 57,.route 57,.route 57],
  .fork [.route 23,.fork [.route 22],.route 57,.route 57],.route 46,.route 46,.route 46],
  .fork [.fork [.fork [.route 20],.route 17,.route 17,.route 17],.route 11,.route 11,.route 11],.route 7,
  .route 7,.route 7],.fork [.fork [.fork [.fork [.route 23,.route 23],.route 51,.route 51,.route 51],.route 9,
  .route 9,.route 9],.route 35,.route 7,.route 7],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 4 (.leaf 172) (.leaf 4)) (.link 5 (.link 0 (.leaf 149) (.leaf 92)) (.leaf 4))) (.leaf 0)) (.leaf 0)),
  .rank,.rank],.route 60,.route 23],.route 51,.route 51],.route 9,.route 9],.route 35,.route 7],.route 4,
  .route 4],.fork [.fork [.fork [.fork [.route 22,.route 57,.route 57,.route 57],.fork [.fork [.route 21],
  .route 18,.route 18,.route 18],.route 13,.route 13,.route 13],.fork [.fork [.fork [.route 23,.route 23],
  .route 53,.route 53,.route 53],.route 10,.route 10,.route 10],.route 37,.route 37,.route 37],
  .fork [.fork [.fork [.fork [.route 59,.route 23,.route 23],.route 80,.route 57,.route 57],.route 42,.route 13,
  .route 13],.route 71,.route 7,.route 7],.route 29,.route 29,.route 4],.route 2,.route 2,.route 2,
  .route 2]

theorem pass9x7x6 : verify book 64 [9,7,6] 6 24 plan9x7x6 = true := by decide +kernel

def plan9x7x5 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.route 23,.fork [.route 22],.route 19,.route 19,.route 19],
  .fork [.fork [.route 23,.route 23],.route 55,.route 19,.route 19],.route 12,.route 12,.route 12],
  .fork [.fork [.fork [.route 61,.route 23,.route 23],.route 82,.route 19,.route 19],.route 44,.route 12,
  .route 12],.route 73,.route 73,.route 73],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.link 5 (.leaf 8) (.leaf 59)) (.link 6 (.leaf 138) (.leaf 198))) (.leaf 0)) (.leaf 0)),
  .route 86,.route 23,.route 23],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 9 (.leaf 53) (.link 7 (.link 5 (.leaf 153) (.link 3 (.leaf 4) (.leaf 47))) (.leaf 92))) (.leaf 0)) (.leaf 0)),
  .rank],.route 22,.route 22],.route 19,.route 19],.route 75,.route 12,.route 12],.rank,.route 7,.route 7],
  .route 68,.route 31,.route 4],.route 1,.route 1,.route 1,
  .route 1]

theorem pass9x7x5 : verify book 64 [9,7,5] 5 25 plan9x7x5 = true := by decide +kernel

def plan9x7x4 : Plan :=
  .route 24

theorem pass9x7x4 : verify book 64 [9,7,4] 4 26 plan9x7x4 = true := by decide +kernel

def plan9x7x3 : Plan :=
  .route 0

theorem pass9x7x3 : verify book 64 [9,7,3] 3 27 plan9x7x3 = true := by decide +kernel

def plan9x7x2 : Plan :=
  .route 0

theorem pass9x7x2 : verify book 64 [9,7,2] 2 28 plan9x7x2 = true := by decide +kernel

def plan9x7x1 : Plan :=
  .route 0

theorem pass9x7x1 : verify book 64 [9,7,1] 1 29 plan9x7x1 = true := by decide +kernel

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
end KiwiLean.S0047.FiniteCore.Prefix.FortySix
