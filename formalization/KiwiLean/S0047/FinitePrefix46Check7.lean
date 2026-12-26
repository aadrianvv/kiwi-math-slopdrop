import KiwiLean.S0047.FinitePrefixBranches
import KiwiLean.S0047.FinitePrefix46Book

namespace KiwiLean.S0047.FiniteCore.Prefix.FortySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan8x7x7x7x7 : Plan :=
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.leaf 151) (.link 4 (.leaf 9) (.leaf 16))) (.leaf 185)) (.leaf 9)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.leaf 151) (.link 4 (.leaf 9) (.leaf 16))) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 9)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 6 (.leaf 151) (.link 6 (.leaf 9) (.link 3 (.leaf 9) (.leaf 9)))) (.link 5 (.leaf 9) (.leaf 59))) (.leaf 0))]]],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 158) (.link 7 (.link 4 (.leaf 9) (.leaf 16)) (.leaf 178))) (.leaf 9)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 145) (.leaf 27)) (.leaf 185)) (.leaf 9)) (.leaf 6)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 145) (.leaf 27)) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 9)) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 5 (.leaf 151) (.leaf 47)) (.link 6 (.leaf 16) (.link 3 (.leaf 9) (.leaf 9)))) (.leaf 6)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 5 (.leaf 151) (.leaf 9)) (.link 6 (.leaf 92) (.link 3 (.leaf 9) (.leaf 9)))) (.leaf 6)) (.leaf 0))]]]],
  .fork [.unit (.link 0 (.link 10 (.link 8 (.leaf 158) (.link 6 (.leaf 179) (.leaf 178))) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.leaf 176) (.link 4 (.leaf 16) (.leaf 27))) (.link 3 (.leaf 6) (.leaf 9))) (.leaf 6)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 151) (.leaf 158)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 76) (.leaf 47)) (.leaf 185)) (.leaf 9)) (.leaf 9)) (.leaf 0))]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 145) (.leaf 47)) (.link 3 (.leaf 6) (.leaf 27))) (.leaf 9)) (.leaf 6)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.leaf 158) (.link 4 (.leaf 92) (.leaf 147))) (.leaf 9)) (.leaf 6)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 279) (.leaf 276)) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 9)) (.leaf 6)) (.leaf 0))]]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 88) (.leaf 32)) (.leaf 178)) (.leaf 27)) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 8 (.leaf 158) (.link 6 (.leaf 180) (.leaf 178))) (.leaf 6)) (.leaf 0))]],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 88) (.leaf 27)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 9)) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 88) (.leaf 47)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 9)) (.leaf 6)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 88) (.leaf 92)) (.leaf 185)) (.leaf 9)) (.leaf 6)) (.leaf 0))]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 145) (.leaf 47)) (.leaf 47)) (.leaf 122)) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 88) (.leaf 92)) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 9)) (.leaf 6)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 7 (.leaf 297) (.link 4 (.leaf 16) (.leaf 281))) (.leaf 276)) (.leaf 6)) (.leaf 0))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 343) (.link 4 (.leaf 281) (.leaf 322))) (.leaf 6)) (.leaf 6)) (.leaf 0))]]]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 170) (.link 7 (.leaf 27) (.link 4 (.leaf 47) (.leaf 98)))) (.leaf 6)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 10 (.link 8 (.leaf 158) (.link 6 (.leaf 198) (.leaf 118))) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 0 (.link 5 (.leaf 190) (.leaf 92)) (.link 3 (.leaf 6) (.leaf 69))) (.leaf 6)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 4 (.leaf 88) (.leaf 16)) (.link 6 (.leaf 16) (.link 0 (.leaf 128) (.leaf 276)))) (.leaf 0))]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 88) (.leaf 47)) (.link 4 (.leaf 6) (.leaf 92))) (.leaf 9)) (.leaf 6)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 268) (.leaf 276)) (.link 3 (.leaf 6) (.leaf 27))) (.leaf 6)) (.leaf 6)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 338) (.leaf 322)) (.leaf 301)) (.leaf 6)) (.leaf 6)) (.leaf 0))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 88) (.link 4 (.leaf 147) (.leaf 361))) (.leaf 6)) (.leaf 6)) (.leaf 0))]]]]]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 113) (.link 0 (.leaf 92) (.leaf 128))) (.link 4 (.leaf 6) (.leaf 92))) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 88) (.leaf 276)) (.leaf 47)) (.leaf 122)) (.leaf 6)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 88) (.leaf 27)) (.link 4 (.leaf 6) (.leaf 322))) (.leaf 6)) (.leaf 6)) (.leaf 0))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 338) (.leaf 361)) (.leaf 118)) (.leaf 6)) (.leaf 6)) (.leaf 0))]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 0 (.link 5 (.leaf 265) (.leaf 381)) (.link 3 (.leaf 6) (.leaf 66))) (.leaf 6)) (.leaf 0))]]]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 88) (.link 4 (.leaf 101) (.leaf 399))) (.leaf 6)) (.leaf 6)) (.leaf 0))]]]]]]]]]]

theorem pass8x7x7x7x7 : verify book 62 [8,7,7,7,7] 7 10 plan8x7x7x7x7 = true := by decide +kernel

def plan8x7x7x7x6 : Plan :=
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.leaf 142) (.link 6 (.leaf 181) (.leaf 185))) (.leaf 9)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 114) (.link 7 (.leaf 185) (.link 4 (.leaf 16) (.leaf 27)))) (.leaf 9)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 114) (.link 0 (.link 4 (.leaf 9) (.leaf 16)) (.link 3 (.leaf 27) (.leaf 27)))) (.leaf 9)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 111) (.leaf 47)) (.leaf 185)) (.leaf 9)) (.leaf 9)) (.leaf 0))]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 111) (.leaf 47)) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 9)) (.leaf 9)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 142) (.link 4 (.leaf 92) (.leaf 147))) (.leaf 9)) (.leaf 9)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 0 (.link 4 (.leaf 86) (.leaf 9)) (.link 4 (.leaf 9) (.link 0 (.leaf 9) (.leaf 276)))) (.leaf 9)) (.leaf 0))]]]]],
  .fork [.fork [.route 20],.route 11,.route 11,.route 11,.route 11],.fork [.fork [.route 20,.fork [.route 20],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 55) (.link 8 (.leaf 178) (.link 4 (.leaf 16) (.leaf 92)))) (.leaf 6)) (.leaf 0))]]],
  .route 11,.route 11,.route 11],.fork [.fork [.fork [.route 20,.route 20],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 55) (.leaf 16)) (.link 4 (.leaf 47) (.leaf 92))) (.leaf 6)) (.leaf 6)) (.leaf 0))],
  .route 20],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 158) (.link 4 (.leaf 282) (.leaf 322))) (.leaf 6)) (.leaf 6)) (.leaf 0))]]]]],
  .route 11,.route 11],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 3 (.leaf 44) (.leaf 6)) (.link 4 (.leaf 92) (.leaf 276))) (.leaf 6)) (.leaf 6)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 55) (.leaf 6)) (.link 4 (.leaf 47) (.leaf 322))) (.leaf 6)) (.leaf 6)) (.leaf 0))]]],
  .route 20],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 5 (.leaf 331) (.leaf 390)) (.leaf 392)) (.leaf 6)) (.leaf 0))]]]]]]],
  .route 11],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 55) (.link 5 (.leaf 118) (.leaf 404))) (.leaf 6)) (.leaf 6)) (.leaf 0))]]]]]]]]]]]

theorem pass8x7x7x7x6 : verify book 62 [8,7,7,7,6] 6 11 plan8x7x7x7x6 = true := by decide +kernel

def plan8x7x7x7x5 : Plan :=
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 142) (.link 0 (.leaf 159) (.leaf 184))) (.leaf 32)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.leaf 28) (.link 6 (.leaf 171) (.link 5 (.leaf 47) (.leaf 178)))) (.leaf 0))]],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 28) (.link 7 (.link 4 (.leaf 16) (.leaf 27)) (.link 3 (.leaf 27) (.leaf 27)))) (.leaf 9)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 169) (.link 6 (.leaf 159) (.leaf 178))) (.leaf 9)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 142) (.leaf 176)) (.link 4 (.leaf 4) (.leaf 92))) (.leaf 9)) (.leaf 0))]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 89) (.leaf 47)) (.link 4 (.leaf 4) (.leaf 32))) (.leaf 27)) (.leaf 9)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 89) (.link 7 (.link 3 (.leaf 4) (.leaf 47)) (.link 4 (.leaf 16) (.leaf 47)))) (.leaf 9)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 119) (.link 0 (.leaf 142) (.link 4 (.leaf 27) (.leaf 92)))) (.leaf 9)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 296) (.link 4 (.leaf 282) (.leaf 276))) (.leaf 9)) (.leaf 9)) (.leaf 0))]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 172) (.leaf 47)) (.leaf 123)) (.leaf 9)) (.leaf 9)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 89) (.leaf 27)) (.link 4 (.leaf 4) (.leaf 276))) (.leaf 9)) (.leaf 9)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 142) (.link 4 (.leaf 9) (.leaf 322))) (.leaf 123)) (.leaf 9)) (.leaf 0))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 340) (.link 6 (.leaf 9) (.link 4 (.leaf 37) (.leaf 361)))) (.leaf 9)) (.leaf 0))]]]]]]],
  .fork [.fork [.route 20,.fork [.route 20],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 198) (.link 6 (.leaf 4) (.link 0 (.leaf 4) (.leaf 184)))) (.leaf 6)) (.leaf 0)),
  .route 20],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 7 (.leaf 298) (.link 4 (.leaf 16) (.leaf 282))) (.leaf 276)) (.leaf 6)) (.leaf 0))]]]],
  .route 11,.route 11,.route 11],.route 14,.route 14,
  .route 14]

theorem pass8x7x7x7x5 : verify book 62 [8,7,7,7,5] 5 12 plan8x7x7x7x5 = true := by decide +kernel

def plan8x7x7x7x4 : Plan :=
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 169) (.link 3 (.leaf 27) (.leaf 27))) (.leaf 35)) (.leaf 32)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 139) (.link 6 (.leaf 33) (.link 3 (.leaf 47) (.leaf 47)))) (.leaf 32)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 0 (.link 4 (.link 0 (.leaf 172) (.leaf 37)) (.leaf 27)) (.leaf 27)) (.leaf 16)) (.leaf 0))]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 171) (.link 5 (.leaf 92) (.link 3 (.leaf 4) (.leaf 47)))) (.leaf 35)) (.leaf 0))],
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 6 (.leaf 198) (.leaf 4)) (.link 5 (.leaf 40) (.leaf 47))) (.leaf 9)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 28) (.leaf 4)) (.link 4 (.leaf 47) (.leaf 92))) (.leaf 27)) (.leaf 9)) (.leaf 0))],
  .rank],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 7 (.link 6 (.leaf 119) (.link 4 (.leaf 37) (.leaf 92))) (.leaf 92)) (.leaf 16)) (.leaf 0)),
  .rank],.rank],.rank],.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.leaf 169) (.link 5 (.leaf 92) (.link 4 (.leaf 37) (.leaf 47)))) (.leaf 6)) (.leaf 0))],
  .route 20,.route 20],.rank,.rank],.route 11,.route 11],.route 14,
  .route 14]

theorem pass8x7x7x7x4 : verify book 62 [8,7,7,7,4] 4 13 plan8x7x7x7x4 = true := by decide +kernel

def plan8x7x7x7x3 : Plan :=
  .route 4

theorem pass8x7x7x7x3 : verify book 62 [8,7,7,7,3] 3 14 plan8x7x7x7x3 = true := by decide +kernel

def plan8x7x7x7x2 : Plan :=
  .route 4

theorem pass8x7x7x7x2 : verify book 62 [8,7,7,7,2] 2 15 plan8x7x7x7x2 = true := by decide +kernel

def plan8x7x7x7x1 : Plan :=
  .route 4

theorem pass8x7x7x7x1 : verify book 62 [8,7,7,7,1] 1 16 plan8x7x7x7x1 = true := by decide +kernel

def plan8x7x7x7 : Plan :=
  .fork [plan8x7x7x7x7,plan8x7x7x7x6,plan8x7x7x7x5,plan8x7x7x7x4,plan8x7x7x7x3,plan8x7x7x7x2,plan8x7x7x7x1]

theorem pass8x7x7x7 : verify book 63 [8,7,7,7] 7 17 plan8x7x7x7 = true := by
  refine verify_fork (by decide) ?_
  refine branches_step ?_ ?_
  · exact pass8x7x7x7x7
  refine branches_step ?_ ?_
  · exact pass8x7x7x7x6
  refine branches_step ?_ ?_
  · exact pass8x7x7x7x5
  refine branches_step ?_ ?_
  · exact pass8x7x7x7x4
  refine branches_step ?_ ?_
  · exact pass8x7x7x7x3
  refine branches_step ?_ ?_
  · exact pass8x7x7x7x2
  refine branches_step ?_ ?_
  · exact pass8x7x7x7x1
  exact branches_done

def plan8x7x7x6 : Plan :=
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 7 (.leaf 181) (.link 5 (.leaf 120) (.leaf 176))) (.leaf 16)) (.leaf 0)),
  .fork [.route 21],.route 13,.route 13,.route 13,.route 13],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 176) (.link 4 (.leaf 16) (.leaf 27))) (.link 4 (.leaf 6) (.leaf 32))) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 4 (.leaf 103) (.leaf 16)) (.link 6 (.leaf 181) (.leaf 47))) (.leaf 6)) (.leaf 0))]],
  .fork [.route 21,.fork [.route 21],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 176) (.link 4 (.leaf 6) (.leaf 92))) (.link 4 (.leaf 9) (.leaf 16))) (.leaf 1)) (.leaf 0))]]],
  .route 13,.route 13,.route 13],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 9 (.link 6 (.leaf 195) (.leaf 122)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 177) (.link 4 (.leaf 16) (.leaf 27))) (.link 4 (.leaf 6) (.leaf 32))) (.leaf 1)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 198) (.leaf 185)) (.leaf 222)) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 176) (.link 4 (.leaf 6) (.leaf 92))) (.link 4 (.leaf 6) (.leaf 32))) (.leaf 1)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 7 (.link 4 (.leaf 103) (.leaf 16)) (.link 6 (.leaf 128) (.leaf 276))) (.leaf 16)) (.leaf 0))]]]],
  .fork [.fork [.route 21,.route 21],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 177) (.link 4 (.leaf 6) (.leaf 92))) (.link 4 (.leaf 9) (.leaf 16))) (.leaf 1)) (.leaf 0))],
  .route 21],.rank],.route 13,.route 13],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 152) (.link 7 (.leaf 47) (.link 4 (.leaf 47) (.leaf 98)))) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 177) (.link 4 (.leaf 6) (.leaf 92))) (.link 4 (.leaf 6) (.leaf 32))) (.leaf 1)) (.leaf 0))],
  .rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 257) (.leaf 92)) (.link 4 (.leaf 6) (.leaf 92))) (.leaf 6)) (.leaf 6)) (.leaf 0)),
  .rank],.rank],.rank],.rank,.route 13],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 6 (.leaf 179) (.leaf 27)) (.link 5 (.leaf 32) (.link 3 (.leaf 4) (.leaf 27)))) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 6 (.leaf 179) (.leaf 47)) (.link 5 (.leaf 16) (.link 3 (.leaf 4) (.leaf 27)))) (.leaf 1)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 6 (.leaf 179) (.leaf 185)) (.link 5 (.leaf 4) (.leaf 109))) (.leaf 1)) (.leaf 0))]]],
  .fork [.route 21,.fork [.route 21],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 6 (.leaf 179) (.link 3 (.leaf 9) (.leaf 47))) (.link 5 (.leaf 4) (.leaf 59))) (.leaf 1)) (.leaf 0)),
  .route 21],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 120) (.link 4 (.leaf 282) (.leaf 276))) (.leaf 16)) (.leaf 9)) (.leaf 0))]]]],
  .route 13,.route 13,.route 13],.fork [.fork [.fork [.route 20],.fork [.route 20,.route 20],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.leaf 64) (.link 5 (.leaf 47) (.link 0 (.leaf 109) (.leaf 178)))) (.leaf 1)) (.leaf 0))],
  .route 20],.rank],.route 11,.route 11,.route 11],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 0 (.link 6 (.leaf 64) (.link 0 (.leaf 92) (.link 3 (.leaf 47) (.leaf 47)))) (.leaf 6)) (.leaf 1)) (.leaf 0))],
  .route 20,.route 20],.rank,.rank],.route 11,.route 11],.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 6 (.leaf 198) (.leaf 27)) (.link 5 (.leaf 27) (.leaf 38))) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 154) (.link 5 (.leaf 154) (.leaf 32))) (.leaf 92)) (.leaf 1)) (.leaf 0))]],
  .fork [.unit (.link 0 (.link 10 (.leaf 217) (.link 7 (.link 6 (.leaf 198) (.leaf 4)) (.link 4 (.leaf 16) (.leaf 47)))) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 154) (.leaf 16)) (.link 3 (.leaf 4) (.leaf 47))) (.leaf 92)) (.leaf 1)) (.leaf 0))],
  .rank],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 9 (.link 4 (.leaf 172) (.leaf 4)) (.link 6 (.leaf 179) (.leaf 92))) (.leaf 1)) (.leaf 0)),
  .rank],.rank],.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 199) (.link 5 (.leaf 92) (.link 4 (.leaf 9) (.leaf 37)))) (.leaf 1)) (.leaf 0))],
  .route 21,.route 21],.rank,.rank],.route 13,.route 13],.route 5,.route 5,.route 5],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 5 (.leaf 164) (.leaf 37)) (.link 5 (.leaf 4) (.link 0 (.leaf 109) (.leaf 92)))) (.leaf 0)),
  .rank,.rank],.rank,.rank],.rank,.rank],.rank,.route 13],.route 5,.route 5],.route 4,
  .route 4]

theorem pass8x7x7x6 : verify book 63 [8,7,7,6] 6 18 plan8x7x7x6 = true := by decide +kernel

def plan8x7x7x5 : Plan :=
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 82) (.link 4 (.leaf 27) (.leaf 32))) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 152) (.leaf 32)) (.leaf 178)) (.leaf 27)) (.leaf 1)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 10 (.link 7 (.leaf 103) (.link 7 (.link 4 (.leaf 259) (.leaf 47)) (.leaf 47))) (.leaf 16)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 4 (.leaf 103) (.leaf 92)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 16)) (.leaf 1)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 4 (.leaf 259) (.link 0 (.leaf 103) (.leaf 276))) (.leaf 223)) (.leaf 16))]]]],
  .fork [.fork [.route 21],.fork [.route 21,.route 21],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 152) (.leaf 92)) (.leaf 185)) (.leaf 9)) (.leaf 1)) (.leaf 0))],
  .route 21],.rank],.route 13,.route 13,.route 13],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 6 (.leaf 180) (.link 3 (.leaf 27) (.leaf 27))) (.link 5 (.leaf 1) (.leaf 59))) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 140) (.link 3 (.leaf 1) (.leaf 27))) (.link 4 (.leaf 27) (.leaf 92))) (.leaf 6)) (.leaf 0))]],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 152) (.link 7 (.link 4 (.leaf 259) (.leaf 47)) (.leaf 47))) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 82) (.leaf 92)) (.link 4 (.leaf 32) (.leaf 47))) (.leaf 6)) (.leaf 1)) (.leaf 0))],
  .rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 4 (.leaf 103) (.leaf 92)) (.link 4 (.leaf 6) (.leaf 92))) (.leaf 16)) (.leaf 1)) (.leaf 0)),
  .rank],.rank],.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 6 (.leaf 198) (.link 3 (.leaf 6) (.leaf 9))) (.link 5 (.leaf 1) (.leaf 109))) (.leaf 1)) (.leaf 0))],
  .route 21,.route 21],.rank,.rank],.route 13,.route 13],.route 6,.route 6,.route 6],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 9 (.link 6 (.link 0 (.leaf 198) (.leaf 4)) (.leaf 1)) (.link 4 (.leaf 32) (.leaf 47))) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 154) (.link 5 (.leaf 32) (.link 3 (.leaf 1) (.leaf 47)))) (.leaf 92)) (.leaf 1)) (.leaf 0))],
  .rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 6 (.link 4 (.leaf 103) (.leaf 47)) (.leaf 92)) (.link 5 (.leaf 4) (.leaf 59))) (.leaf 1)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 4 (.leaf 172) (.leaf 1)) (.link 4 (.leaf 27) (.leaf 92))) (.leaf 16)) (.leaf 1)) (.leaf 0)),
  .rank],.rank],.rank,.rank],.route 8,.route 8,.route 8],.route 34,.route 6,.route 6],.route 3,.route 3,
  .route 3]

theorem pass8x7x7x5 : verify book 63 [8,7,7,5] 5 19 plan8x7x7x5 = true := by decide +kernel

def plan8x7x7x4 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 199) (.leaf 59)) (.link 3 (.leaf 1) (.link 0 (.leaf 207) (.leaf 47)))) (.leaf 0)),
  .route 58,.route 58,.route 58],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 6 (.link 4 (.leaf 103) (.leaf 47)) (.leaf 92)) (.link 5 (.leaf 1) (.leaf 109))) (.leaf 1)) (.leaf 0)),
  .rank],.route 58,.route 58],.rank,.rank],.route 40,.route 13,.route 13],.rank,.route 6,.route 6],.route 28,
  .route 3,
  .route 3]

theorem pass8x7x7x4 : verify book 63 [8,7,7,4] 4 20 plan8x7x7x4 = true := by decide +kernel

def plan8x7x7x3 : Plan :=
  .rank

theorem pass8x7x7x3 : verify book 63 [8,7,7,3] 3 21 plan8x7x7x3 = true := by decide +kernel

def plan8x7x7x2 : Plan :=
  .rank

theorem pass8x7x7x2 : verify book 63 [8,7,7,2] 2 22 plan8x7x7x2 = true := by decide +kernel

def plan8x7x7x1 : Plan :=
  .rank

theorem pass8x7x7x1 : verify book 63 [8,7,7,1] 1 23 plan8x7x7x1 = true := by decide +kernel

def plan8x7x7 : Plan :=
  .fork [plan8x7x7x7,plan8x7x7x6,plan8x7x7x5,plan8x7x7x4,plan8x7x7x3,plan8x7x7x2,plan8x7x7x1]

theorem pass8x7x7 : verify book 64 [8,7,7] 7 24 plan8x7x7 = true := by
  refine verify_fork (by decide) ?_
  refine branches_step ?_ ?_
  · exact pass8x7x7x7
  refine branches_step ?_ ?_
  · exact pass8x7x7x6
  refine branches_step ?_ ?_
  · exact pass8x7x7x5
  refine branches_step ?_ ?_
  · exact pass8x7x7x4
  refine branches_step ?_ ?_
  · exact pass8x7x7x3
  refine branches_step ?_ ?_
  · exact pass8x7x7x2
  refine branches_step ?_ ?_
  · exact pass8x7x7x1
  exact branches_done

def plan8x7x6 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.route 22],.fork [.route 22,
  .fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 53) (.link 7 (.leaf 185) (.link 4 (.leaf 16) (.leaf 47)))) (.leaf 9)) (.leaf 0))]],
  .fork [.route 22,.fork [.route 22],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 45) (.leaf 92)) (.leaf 185)) (.leaf 9)) (.leaf 9)) (.leaf 0))]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 138) (.leaf 27)) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 9)) (.leaf 9)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 151) (.link 7 (.link 4 (.leaf 53) (.leaf 47)) (.leaf 47))) (.leaf 9)) (.leaf 0)),
  .route 22],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 0 (.link 4 (.leaf 45) (.leaf 16)) (.link 4 (.leaf 9) (.link 0 (.leaf 9) (.leaf 276)))) (.leaf 9)) (.leaf 0))]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 36) (.leaf 9)) (.link 4 (.leaf 47) (.leaf 92))) (.leaf 9)) (.leaf 9)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 36) (.leaf 9)) (.link 4 (.leaf 27) (.leaf 276))) (.leaf 9)) (.leaf 9)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 3 (.leaf 26) (.leaf 9)) (.link 4 (.leaf 9) (.leaf 322))) (.leaf 16)) (.leaf 9)) (.leaf 0))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 36) (.leaf 361)) (.leaf 346)) (.leaf 9)) (.leaf 9)) (.leaf 0))]]]]]]],
  .fork [.fork [.route 22,.fork [.route 22],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 56) (.link 8 (.leaf 178) (.link 4 (.leaf 16) (.leaf 92)))) (.leaf 6)) (.leaf 0))]]],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 91) (.leaf 27)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 9)) (.leaf 6)) (.leaf 0)),
  .fork [.route 22],
  .fork [.unit (.link 0 (.link 10 (.link 8 (.leaf 24) (.link 6 (.leaf 198) (.leaf 185))) (.leaf 6)) (.leaf 0)),
  .route 22],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 45) (.leaf 276)) (.link 4 (.leaf 16) (.leaf 223))) (.leaf 9)) (.leaf 6))]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 134) (.leaf 32)) (.link 3 (.leaf 9) (.leaf 47))) (.leaf 9)) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 150) (.leaf 27)) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 9)) (.leaf 6)) (.leaf 0))]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 53) (.leaf 9)) (.link 4 (.leaf 47) (.leaf 92))) (.leaf 9)) (.leaf 6)) (.leaf 0))],
  .route 22],.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 3 (.leaf 26) (.leaf 9)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 9)) (.leaf 6)) (.leaf 0)),
  .rank],.rank],.rank],.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 135) (.leaf 27)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 6)) (.leaf 6)) (.leaf 0))],
  .fork [.route 22,.route 22],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 134) (.leaf 92)) (.leaf 185)) (.leaf 6)) (.leaf 6)) (.leaf 0))],
  .route 22],.rank],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 4 (.leaf 134) (.leaf 6)) (.link 6 (.leaf 198) (.leaf 9))) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 134) (.leaf 92)) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 6)) (.leaf 6)) (.leaf 0))],
  .rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 3 (.leaf 45) (.leaf 9)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 6)) (.leaf 6)) (.leaf 0)),
  .rank],.route 22],.rank],.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 135) (.leaf 47)) (.link 4 (.leaf 6) (.leaf 92))) (.leaf 6)) (.leaf 6)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 3 (.leaf 12) (.leaf 27)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 6)) (.leaf 6)) (.leaf 0)),
  .rank],.rank],.rank,.rank],.rank,.rank],.rank,.rank],.fork [.fork [.fork [.route 22,.fork [.route 22],
  .fork [.unit (.link 0 (.link 10 (.link 7 (.link 6 (.leaf 198) (.leaf 4)) (.link 4 (.leaf 16) (.leaf 46))) (.leaf 16)) (.leaf 0)),
  .route 22],
  .fork [.fork [.fork [.unit (.link 0 (.link 7 (.leaf 31) (.link 7 (.leaf 56) (.link 4 (.leaf 282) (.leaf 276)))) (.leaf 16))]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 91) (.leaf 47)) (.link 4 (.leaf 4) (.leaf 32))) (.leaf 27)) (.leaf 9)) (.leaf 0))],
  .fork [.route 22,.route 22],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 56) (.link 0 (.leaf 142) (.link 4 (.leaf 47) (.leaf 92)))) (.leaf 9)) (.leaf 0))],
  .route 22],.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 133) (.leaf 47)) (.leaf 47)) (.leaf 123)) (.leaf 9)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.leaf 154) (.link 4 (.leaf 144) (.leaf 47))) (.leaf 9)) (.leaf 9)) (.leaf 0))],
  .rank],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 4 (.leaf 56) (.leaf 9)) (.link 6 (.leaf 92) (.link 4 (.leaf 4) (.leaf 92)))) (.leaf 9)) (.leaf 0)),
  .rank],.route 22],.rank],.rank,.rank],.fork [.fork [.fork [.route 20,.route 20],.route 17,.route 17,.route 17],
  .route 11,.route 11,.route 11],.route 7,.route 7,.route 7],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 7 (.link 6 (.leaf 198) (.leaf 4)) (.link 4 (.leaf 32) (.leaf 47))) (.leaf 7)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.leaf 8) (.link 7 (.link 7 (.leaf 154) (.link 4 (.leaf 32) (.leaf 47))) (.leaf 92))) (.leaf 0))],
  .rank],.route 51,.route 51,.route 51],.route 9,.route 9,.route 9],.route 35,.route 7,.route 7],.rank,.route 4,
  .route 4],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.link 5 (.leaf 112) (.leaf 1)) (.link 3 (.leaf 27) (.leaf 27))) (.leaf 27)) (.leaf 32)) (.leaf 0)),
  .fork [.route 22],.fork [.route 22,.route 22],
  .fork [.fork [.unit (.link 0 (.link 0 (.leaf 45) (.link 6 (.leaf 109) (.link 0 (.link 3 (.leaf 1) (.leaf 47)) (.leaf 185)))) (.leaf 0))],
  .route 22],.rank],.fork [.fork [.route 21,.route 21],.route 18,.route 18,.route 18],.route 13,.route 13,
  .route 13],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 5 (.leaf 138) (.leaf 6)) (.link 6 (.leaf 198) (.leaf 27))) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 134) (.leaf 92)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 6)) (.leaf 1)) (.leaf 0))],
  .rank],.route 53,.route 53,.route 53],.route 10,.route 10,.route 10],.route 37,.route 37,.route 37],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 9 (.leaf 198) (.link 5 (.leaf 135) (.leaf 59))) (.leaf 220)) (.leaf 0)),
  .route 59,.route 59,.route 59],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 5 (.leaf 150) (.leaf 47)) (.link 6 (.leaf 16) (.link 4 (.leaf 4) (.leaf 92)))) (.leaf 1)) (.leaf 0)),
  .rank],.route 22,.route 22],.rank,.rank],.route 42,.route 13,.route 13],.rank,.route 7,.route 7],.route 29,
  .route 29,.route 4],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 6 (.leaf 143) (.link 3 (.leaf 47) (.leaf 47))) (.link 5 (.leaf 1) (.leaf 59))) (.leaf 1)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 6 (.leaf 143) (.link 3 (.leaf 27) (.leaf 47))) (.link 5 (.leaf 1) (.leaf 109))) (.leaf 1)) (.leaf 0)),
  .rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 0 (.link 4 (.leaf 71) (.leaf 92)) (.link 5 (.leaf 146) (.leaf 109))) (.leaf 1)) (.leaf 0)),
  .rank,.rank],.route 22,.route 22],.rank,.rank],.rank,.route 13,.route 13],.rank,.route 6,.route 6],.rank,
  .route 3,.route 3],.rank,.route 26,
  .route 26]

theorem pass8x7x6 : verify book 64 [8,7,6] 6 25 plan8x7x6 = true := by decide +kernel

def plan8x7x5 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 87) (.link 6 (.leaf 96) (.link 3 (.leaf 27) (.leaf 47)))) (.leaf 32)) (.leaf 0))],
  .fork [.route 22,.route 22],.route 19,.route 19,.route 19],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 9 (.link 7 (.leaf 199) (.link 3 (.leaf 27) (.leaf 47))) (.leaf 9)) (.leaf 5)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 0 (.link 5 (.leaf 191) (.leaf 92)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 5)) (.leaf 0))],
  .rank],.route 55,.route 19,.route 19],.route 12,.route 12,.route 12],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 141) (.link 6 (.leaf 134) (.link 3 (.leaf 47) (.leaf 47)))) (.leaf 6)) (.leaf 0)),
  .route 61,.route 61,.route 61],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 5 (.leaf 153) (.leaf 16)) (.link 5 (.leaf 153) (.leaf 47))) (.leaf 6)) (.leaf 0)),
  .rank],.route 22,.route 22],.route 19,.route 19],.route 44,.route 12,.route 12],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 6 (.leaf 198) (.leaf 4)) (.link 5 (.leaf 47) (.leaf 109))) (.leaf 5)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 10 (.link 9 (.link 5 (.leaf 154) (.leaf 92)) (.link 5 (.leaf 59) (.leaf 92))) (.leaf 5)) (.leaf 0)),
  .rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 5 (.link 0 (.leaf 153) (.leaf 109)) (.leaf 4)) (.link 5 (.leaf 46) (.leaf 109))) (.leaf 0)),
  .rank,.rank],.route 22,.route 22],.route 19,.route 19],.rank,.route 12,.route 12],.rank,.route 7,.route 7],
  .rank,.route 31,.route 4],.route 1,.route 1,.route 1,
  .route 1]

theorem pass8x7x5 : verify book 64 [8,7,5] 5 26 plan8x7x5 = true := by decide +kernel

def plan8x7x4 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 5 (.link 0 (.leaf 153) (.leaf 109)) (.leaf 3)) (.link 5 (.leaf 47) (.leaf 109))) (.leaf 0)),
  .rank,.rank],.rank,.rank,.rank],.rank,.route 19,.route 19],.rank,.route 12,.route 12],.rank,.route 36,
  .route 36],.rank,.rank,.route 31],.route 1,.route 1,
  .route 1]

theorem pass8x7x4 : verify book 64 [8,7,4] 4 27 plan8x7x4 = true := by decide +kernel

def plan8x7x3 : Plan :=
  .route 0

theorem pass8x7x3 : verify book 64 [8,7,3] 3 28 plan8x7x3 = true := by decide +kernel

def plan8x7x2 : Plan :=
  .route 0

theorem pass8x7x2 : verify book 64 [8,7,2] 2 29 plan8x7x2 = true := by decide +kernel

def plan8x7x1 : Plan :=
  .route 0

theorem pass8x7x1 : verify book 64 [8,7,1] 1 30 plan8x7x1 = true := by decide +kernel

def plan8x7 : Plan :=
  .fork [plan8x7x7,plan8x7x6,plan8x7x5,plan8x7x4,plan8x7x3,plan8x7x2,plan8x7x1]

theorem pass8x7 : start book 8 7 plan8x7 = true := by
  refine verify_fork (by decide) ?_
  refine branches_step ?_ ?_
  · exact pass8x7x7
  refine branches_step ?_ ?_
  · exact pass8x7x6
  refine branches_step ?_ ?_
  · exact pass8x7x5
  refine branches_step ?_ ?_
  · exact pass8x7x4
  refine branches_step ?_ ?_
  · exact pass8x7x3
  refine branches_step ?_ ?_
  · exact pass8x7x2
  refine branches_step ?_ ?_
  · exact pass8x7x1
  exact branches_done

#print axioms pass8x7
end
end KiwiLean.S0047.FiniteCore.Prefix.FortySix
