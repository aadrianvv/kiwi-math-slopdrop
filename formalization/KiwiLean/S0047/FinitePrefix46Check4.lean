import KiwiLean.S0047.FinitePrefixBranches
import KiwiLean.S0047.FinitePrefix46Book

namespace KiwiLean.S0047.FiniteCore.Prefix.FortySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan7x7x7x7x7 : Plan :=
  .fork [.fork [.unit (.link 0 (.link 8 (.link 6 (.leaf 179) (.leaf 9)) (.link 5 (.leaf 9) (.leaf 178))) (.leaf 9)),
  .fork [.unit (.link 0 (.link 8 (.link 8 (.link 4 (.leaf 145) (.leaf 9)) (.leaf 32)) (.leaf 185)) (.leaf 9))],
  .fork [.unit (.link 0 (.link 8 (.link 8 (.link 4 (.leaf 145) (.leaf 9)) (.leaf 32)) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 9)),
  .fork [.unit (.link 0 (.link 8 (.link 5 (.leaf 151) (.leaf 16)) (.link 6 (.leaf 47) (.link 3 (.leaf 9) (.leaf 9)))) (.leaf 9))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 5 (.leaf 151) (.leaf 92)) (.link 6 (.leaf 9) (.link 3 (.leaf 9) (.leaf 9)))) (.leaf 9))]]]],
  .fork [.unit (.link 0 (.link 8 (.leaf 156) (.link 6 (.leaf 181) (.leaf 185))) (.leaf 9)),
  .fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 151) (.link 4 (.leaf 16) (.leaf 32))) (.leaf 185)) (.leaf 6))],
  .fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 151) (.link 4 (.leaf 27) (.leaf 32))) (.link 4 (.leaf 9) (.leaf 16))) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 6 (.leaf 151) (.leaf 185)) (.link 5 (.leaf 9) (.leaf 59))) (.leaf 6))]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 6 (.leaf 151) (.link 3 (.leaf 9) (.leaf 27))) (.link 5 (.leaf 9) (.leaf 59))) (.leaf 6))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 151) (.link 4 (.leaf 9) (.leaf 92))) (.link 4 (.leaf 9) (.leaf 16))) (.leaf 6))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 295) (.leaf 276)) (.leaf 9)) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 9))]]]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.leaf 158) (.link 7 (.leaf 176) (.link 4 (.leaf 16) (.leaf 27)))) (.leaf 6))],
  .fork [.unit (.link 0 (.link 8 (.link 7 (.link 4 (.leaf 88) (.leaf 27)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 16)) (.leaf 9)),
  .fork [.unit (.link 0 (.link 8 (.leaf 156) (.link 6 (.leaf 179) (.link 3 (.leaf 9) (.leaf 47)))) (.leaf 6))]],
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 145) (.leaf 27)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 6)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 145) (.leaf 47)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 6)) (.leaf 6))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 151) (.leaf 6)) (.leaf 178)) (.leaf 92)) (.leaf 6))]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.leaf 151) (.link 7 (.link 5 (.leaf 113) (.leaf 47)) (.leaf 47))) (.leaf 9)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 145) (.leaf 27)) (.link 4 (.leaf 9) (.leaf 92))) (.leaf 6)) (.leaf 6))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 289) (.link 4 (.leaf 9) (.leaf 276))) (.link 4 (.leaf 9) (.leaf 16))) (.leaf 6))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 343) (.link 4 (.leaf 324) (.leaf 322))) (.leaf 6)) (.leaf 6))]]]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 4 (.link 0 (.leaf 88) (.leaf 32)) (.leaf 27)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.leaf 158) (.link 7 (.leaf 177) (.link 4 (.leaf 16) (.leaf 27)))) (.leaf 6))],
  .fork [.fork [.unit (.link 0 (.link 8 (.leaf 158) (.link 7 (.leaf 176) (.link 4 (.leaf 6) (.leaf 92)))) (.leaf 6))]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 76) (.leaf 47)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 9)) (.leaf 6))],
  .fork [.unit (.link 0 (.link 8 (.leaf 156) (.link 6 (.leaf 198) (.link 3 (.leaf 6) (.leaf 9)))) (.leaf 6)),
  .fork [.unit (.link 0 (.link 0 (.link 4 (.link 0 (.leaf 88) (.leaf 92)) (.leaf 9)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 6))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 7 (.link 7 (.leaf 297) (.link 4 (.leaf 16) (.leaf 101))) (.leaf 276)) (.leaf 16))]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 145) (.leaf 47)) (.link 4 (.leaf 6) (.leaf 92))) (.leaf 6)) (.leaf 6))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 279) (.leaf 276)) (.link 4 (.leaf 9) (.leaf 32))) (.leaf 6)) (.leaf 6))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 343) (.link 4 (.leaf 325) (.leaf 322))) (.leaf 6)) (.leaf 6))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 297) (.link 5 (.leaf 333) (.leaf 361))) (.leaf 6)) (.leaf 6))]]]]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 198) (.link 3 (.leaf 27) (.leaf 66))) (.leaf 6)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 88) (.leaf 92)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 6)) (.leaf 6))]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 88) (.leaf 16)) (.link 4 (.leaf 47) (.leaf 92))) (.leaf 6)) (.leaf 6))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 88) (.leaf 276)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 6)) (.leaf 6))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 158) (.link 4 (.leaf 325) (.leaf 322))) (.leaf 6)) (.leaf 6))]]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 88) (.leaf 92)) (.link 4 (.leaf 9) (.leaf 92))) (.leaf 6)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 289) (.leaf 276)) (.leaf 47)) (.leaf 122)) (.leaf 6))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 265) (.leaf 27)) (.link 4 (.leaf 6) (.leaf 322))) (.leaf 6)) (.leaf 6))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 367) (.leaf 361)) (.leaf 118)) (.leaf 6)) (.leaf 6))]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.leaf 297) (.link 8 (.leaf 293) (.link 5 (.leaf 6) (.leaf 381)))) (.leaf 6))]]]]]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 88) (.leaf 276)) (.link 4 (.leaf 6) (.leaf 92))) (.leaf 6)) (.leaf 6))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 76) (.leaf 47)) (.link 4 (.leaf 6) (.leaf 322))) (.leaf 6)) (.leaf 6))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 368) (.leaf 361)) (.leaf 118)) (.leaf 6)) (.leaf 6))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 338) (.link 5 (.leaf 6) (.leaf 381))) (.leaf 118)) (.leaf 6))]]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 289) (.leaf 399)) (.leaf 118)) (.leaf 6)) (.leaf 6))]]]]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 88) (.link 4 (.leaf 88) (.leaf 404))) (.leaf 6)) (.leaf 6))]]]]]]]]]]]

theorem pass7x7x7x7x7 : verify book 62 [7,7,7,7,7] 7 11 plan7x7x7x7x7 = true := by decide +kernel

def plan7x7x7x7x6 : Plan :=
  .fork [.fork [.unit (.link 0 (.link 7 (.link 8 (.leaf 298) (.link 4 (.leaf 16) (.leaf 16))) (.leaf 184)) (.leaf 16)),
  .fork [.unit (.link 0 (.link 8 (.leaf 157) (.link 6 (.leaf 181) (.leaf 185))) (.leaf 9))],
  .fork [.unit (.link 0 (.link 8 (.link 7 (.link 4 (.leaf 89) (.leaf 27)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 16)) (.leaf 9)),
  .fork [.unit (.link 0 (.link 7 (.leaf 169) (.link 6 (.leaf 176) (.link 3 (.leaf 9) (.leaf 9)))) (.leaf 16))]],
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 105) (.leaf 27)) (.link 3 (.leaf 27) (.leaf 27))) (.leaf 9)) (.leaf 9)),
  .fork [.unit (.link 0 (.link 8 (.leaf 139) (.link 6 (.leaf 32) (.link 4 (.leaf 47) (.leaf 147)))) (.leaf 9))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 114) (.leaf 9)) (.leaf 178)) (.leaf 92)) (.leaf 9))]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.leaf 151) (.link 7 (.link 5 (.leaf 114) (.leaf 47)) (.leaf 47))) (.leaf 9)),
  .fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 114) (.link 4 (.leaf 32) (.leaf 147))) (.leaf 92)) (.leaf 9))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 296) (.leaf 276)) (.leaf 9)) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 9))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.leaf 119) (.link 8 (.leaf 337) (.link 5 (.leaf 9) (.leaf 330)))) (.leaf 9))]]]]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.leaf 139) (.link 6 (.leaf 179) (.link 3 (.leaf 27) (.leaf 27)))) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.leaf 169) (.link 6 (.leaf 179) (.leaf 178))) (.leaf 6))]],
  .fork [.unit (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 119) (.leaf 16)) (.link 3 (.leaf 27) (.leaf 27))) (.leaf 32)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.leaf 157) (.link 6 (.leaf 179) (.link 3 (.leaf 9) (.leaf 47)))) (.leaf 6))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 119) (.leaf 16)) (.leaf 178)) (.leaf 92)) (.leaf 6))]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 77) (.leaf 47)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 9)) (.leaf 6))],
  .fork [.unit (.link 0 (.link 8 (.leaf 156) (.link 6 (.leaf 169) (.link 3 (.leaf 9) (.leaf 47)))) (.leaf 9)),
  .fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 111) (.link 4 (.leaf 16) (.leaf 92))) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 6))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 290) (.link 4 (.leaf 9) (.leaf 276))) (.link 4 (.leaf 9) (.leaf 16))) (.leaf 6))]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 151) (.link 4 (.leaf 172) (.leaf 47))) (.leaf 9)) (.leaf 6))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 111) (.leaf 276)) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 9)) (.leaf 6))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 142) (.link 4 (.leaf 324) (.leaf 322))) (.leaf 9)) (.leaf 6))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 333) (.leaf 361)) (.leaf 123)) (.leaf 9)) (.leaf 6))]]]]]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 3 (.leaf 41) (.leaf 27)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 32)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.leaf 139) (.link 6 (.leaf 180) (.link 3 (.leaf 27) (.leaf 27)))) (.leaf 6))],
  .fork [.unit (.link 0 (.link 8 (.link 6 (.leaf 198) (.leaf 185)) (.leaf 43)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 171) (.leaf 4)) (.link 4 (.leaf 27) (.leaf 92))) (.leaf 6)) (.leaf 6))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 7 (.link 7 (.leaf 298) (.link 4 (.leaf 16) (.leaf 101))) (.leaf 276)) (.leaf 16))]]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 198) (.link 3 (.leaf 4) (.link 0 (.leaf 9) (.leaf 27)))) (.leaf 6)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 172) (.leaf 27)) (.link 4 (.leaf 9) (.leaf 32))) (.leaf 6)) (.leaf 6))]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 89) (.leaf 16)) (.link 4 (.leaf 47) (.leaf 92))) (.leaf 6)) (.leaf 6))],
  .rank],.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 89) (.leaf 9)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 6)) (.leaf 6)),
  .rank],.rank],.rank],.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 6 (.leaf 198) (.link 3 (.leaf 4) (.leaf 47))) (.leaf 67)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 52) (.leaf 32)) (.link 4 (.leaf 47) (.leaf 92))) (.leaf 6)) (.leaf 6))],
  .rank],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.link 4 (.leaf 55) (.leaf 92)) (.link 4 (.leaf 6) (.leaf 92))) (.leaf 16)) (.leaf 6)),
  .rank],.rank],.rank],.rank,.rank],.rank,
  .rank]

theorem pass7x7x7x7x6 : verify book 62 [7,7,7,7,6] 6 12 plan7x7x7x7x6 = true := by decide +kernel

def plan7x7x7x7x5 : Plan :=
  .fork [.fork [.fork [.unit (.link 0 (.link 7 (.link 7 (.link 5 (.leaf 154) (.leaf 32)) (.leaf 4)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 16)),
  .fork [.unit (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 171) (.leaf 4)) (.link 3 (.leaf 4) (.leaf 47))) (.leaf 27)) (.leaf 16))],
  .fork [.fork [.unit (.link 0 (.link 7 (.leaf 142) (.link 7 (.leaf 4) (.link 5 (.leaf 92) (.leaf 178)))) (.leaf 16))]]],
  .fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 159) (.link 4 (.leaf 27) (.leaf 32))) (.link 4 (.leaf 4) (.leaf 32))) (.leaf 9)),
  .fork [.unit (.link 0 (.link 8 (.leaf 142) (.link 7 (.leaf 159) (.link 4 (.leaf 32) (.leaf 47)))) (.leaf 9))],
  .fork [.unit (.link 0 (.link 8 (.leaf 169) (.link 6 (.leaf 181) (.link 3 (.leaf 4) (.leaf 47)))) (.leaf 9)),
  .fork [.unit (.link 0 (.link 8 (.leaf 142) (.link 7 (.link 4 (.leaf 4) (.leaf 92)) (.link 4 (.leaf 16) (.leaf 27)))) (.leaf 9))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 272) (.leaf 276)) (.leaf 294)) (.leaf 16)) (.leaf 9))]]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 105) (.leaf 47)) (.link 3 (.leaf 4) (.leaf 47))) (.leaf 27)) (.leaf 9)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 172) (.leaf 27)) (.link 4 (.leaf 4) (.leaf 32))) (.leaf 9)) (.leaf 9))]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 119) (.link 4 (.leaf 172) (.leaf 47))) (.leaf 16)) (.leaf 9))],
  .rank],.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 111) (.link 4 (.leaf 9) (.leaf 92))) (.link 4 (.leaf 4) (.leaf 92))) (.leaf 9)),
  .rank],.rank],.rank],.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 6 (.leaf 154) (.leaf 159)) (.link 5 (.leaf 27) (.leaf 59))) (.leaf 6))],
  .fork [.unit (.link 0 (.link 8 (.link 6 (.leaf 169) (.leaf 47)) (.link 5 (.leaf 16) (.link 3 (.leaf 4) (.leaf 27)))) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 132) (.leaf 4)) (.link 4 (.leaf 27) (.leaf 92))) (.leaf 27)) (.leaf 6))]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 6 (.leaf 169) (.leaf 185)) (.link 5 (.leaf 4) (.leaf 109))) (.leaf 6))],
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 8 (.leaf 68) (.link 6 (.leaf 198) (.link 3 (.leaf 4) (.leaf 47)))) (.leaf 6)),
  .fork [.unit (.link 0 (.link 0 (.link 5 (.link 0 (.leaf 154) (.link 3 (.leaf 4) (.leaf 47))) (.leaf 109)) (.leaf 9)) (.leaf 6))],
  .rank],
  .fork [.fork [.unit (.link 0 (.link 8 (.leaf 142) (.link 7 (.leaf 92) (.link 4 (.leaf 92) (.leaf 95)))) (.leaf 6)),
  .rank],.rank],.rank],.rank,.rank],.route 14,.route 14,
  .route 14]

theorem pass7x7x7x7x5 : verify book 62 [7,7,7,7,5] 5 13 plan7x7x7x7x5 = true := by decide +kernel

def plan7x7x7x7x4 : Plan :=
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 154) (.link 5 (.leaf 27) (.leaf 59))) (.leaf 47)) (.leaf 40)),
  .fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 154) (.link 5 (.leaf 27) (.leaf 109))) (.leaf 27)) (.leaf 40))]],
  .fork [.unit (.link 0 (.link 7 (.link 6 (.leaf 198) (.leaf 4)) (.link 5 (.leaf 38) (.leaf 47))) (.leaf 16)),
  .fork [.unit (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 28) (.leaf 92)) (.link 3 (.leaf 4) (.leaf 47))) (.leaf 27)) (.leaf 16))],
  .rank],
  .fork [.fork [.unit (.link 0 (.link 7 (.link 6 (.leaf 181) (.link 2 (.leaf 4) (.leaf 19))) (.leaf 109)) (.leaf 92)),
  .rank],.rank],.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.leaf 169) (.link 6 (.leaf 92) (.link 4 (.leaf 35) (.leaf 47)))) (.leaf 9))],
  .fork [.unit (.link 0 (.link 7 (.link 7 (.link 4 (.leaf 172) (.leaf 4)) (.leaf 123)) (.leaf 92)) (.leaf 32)),
  .rank],.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 8 (.link 4 (.leaf 172) (.leaf 47)) (.leaf 92)) (.leaf 40)) (.leaf 6)),
  .rank],.rank,.rank],.rank,.rank],.rank,.rank],.route 14,
  .route 14]

theorem pass7x7x7x7x4 : verify book 62 [7,7,7,7,4] 4 14 plan7x7x7x7x4 = true := by decide +kernel

def plan7x7x7x7x3 : Plan :=
  .route 4

theorem pass7x7x7x7x3 : verify book 62 [7,7,7,7,3] 3 15 plan7x7x7x7x3 = true := by decide +kernel

def plan7x7x7x7x2 : Plan :=
  .route 4

theorem pass7x7x7x7x2 : verify book 62 [7,7,7,7,2] 2 16 plan7x7x7x7x2 = true := by decide +kernel

def plan7x7x7x7x1 : Plan :=
  .route 4

theorem pass7x7x7x7x1 : verify book 62 [7,7,7,7,1] 1 17 plan7x7x7x7x1 = true := by decide +kernel

def plan7x7x7x7 : Plan :=
  .fork [plan7x7x7x7x7,plan7x7x7x7x6,plan7x7x7x7x5,plan7x7x7x7x4,plan7x7x7x7x3,plan7x7x7x7x2,plan7x7x7x7x1]

theorem pass7x7x7x7 : verify book 63 [7,7,7,7] 7 18 plan7x7x7x7 = true := by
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
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 7 (.link 5 (.leaf 260) (.leaf 27)) (.link 6 (.leaf 16) (.leaf 185))) (.leaf 16))],
  .fork [.unit (.link 0 (.link 9 (.link 5 (.leaf 190) (.leaf 9)) (.link 6 (.leaf 32) (.leaf 185))) (.leaf 1)),
  .fork [.unit (.link 0 (.leaf 237) (.link 6 (.leaf 171) (.link 5 (.leaf 47) (.leaf 178))))]],
  .fork [.unit (.link 0 (.link 0 (.link 5 (.link 0 (.leaf 151) (.leaf 32)) (.leaf 27)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 5 (.leaf 191) (.leaf 9)) (.link 6 (.leaf 32) (.leaf 185))) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 239) (.leaf 92)) (.leaf 185)) (.leaf 16)) (.leaf 9))]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 5 (.leaf 145) (.leaf 191)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 1))],
  .fork [.unit (.link 0 (.link 8 (.leaf 151) (.link 7 (.link 5 (.leaf 115) (.leaf 47)) (.leaf 47))) (.leaf 9)),
  .fork [.unit (.link 0 (.link 0 (.link 5 (.link 0 (.leaf 151) (.leaf 92)) (.leaf 9)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 1))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 7 (.link 0 (.leaf 260) (.link 4 (.leaf 9) (.leaf 276))) (.leaf 9)) (.link 4 (.leaf 9) (.leaf 16)))]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 5 (.leaf 145) (.leaf 191)) (.link 4 (.leaf 9) (.leaf 92))) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 61) (.leaf 276)) (.leaf 9)) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 9))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 310) (.link 4 (.leaf 16) (.leaf 322))) (.leaf 337)) (.leaf 1))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 333) (.link 5 (.leaf 147) (.leaf 363))) (.leaf 9)) (.leaf 1))]]]]]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 170) (.leaf 32)) (.leaf 178)) (.leaf 27)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 152) (.link 4 (.leaf 16) (.leaf 32))) (.leaf 185)) (.leaf 6))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 82) (.leaf 92)) (.leaf 185)) (.leaf 16)) (.leaf 6))]]],
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 170) (.leaf 32)) (.link 3 (.leaf 27) (.leaf 27))) (.leaf 9)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 170) (.leaf 16)) (.link 3 (.leaf 27) (.leaf 47))) (.leaf 9)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 8 (.link 6 (.leaf 198) (.leaf 185)) (.leaf 232)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 170) (.leaf 92)) (.leaf 185)) (.leaf 9)) (.leaf 1))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 4 (.leaf 103) (.leaf 16)) (.link 7 (.leaf 276) (.link 4 (.leaf 9) (.leaf 16)))) (.leaf 6))]]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 3 (.leaf 233) (.leaf 47)) (.link 5 (.leaf 27) (.leaf 59))) (.leaf 9)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 151) (.leaf 92)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 6)) (.leaf 1))]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 151) (.leaf 16)) (.link 4 (.leaf 47) (.leaf 92))) (.leaf 6)) (.leaf 1))],
  .rank],.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 151) (.leaf 92)) (.link 4 (.leaf 9) (.leaf 92))) (.leaf 6)) (.leaf 1)),
  .rank],.rank],.rank],.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.link 5 (.leaf 177) (.leaf 6)) (.leaf 32)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 199) (.leaf 118)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 1)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 90) (.leaf 92)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 6)) (.leaf 6))]],
  .fork [.fork [.unit (.link 0 (.link 0 (.leaf 113) (.link 5 (.leaf 47) (.link 0 (.leaf 109) (.leaf 178)))) (.leaf 1))],
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 5 (.link 0 (.leaf 104) (.leaf 47)) (.leaf 47)) (.link 3 (.leaf 1) (.leaf 47))) (.leaf 9)),
  .fork [.unit (.link 0 (.link 9 (.link 7 (.link 5 (.leaf 177) (.leaf 6)) (.leaf 32)) (.link 4 (.leaf 9) (.leaf 92))) (.leaf 1))],
  .rank],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 90) (.leaf 92)) (.link 4 (.leaf 9) (.leaf 92))) (.leaf 6)) (.leaf 6)),
  .rank],.rank],.rank],.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 113) (.link 0 (.leaf 92) (.link 3 (.leaf 47) (.leaf 47)))) (.leaf 6)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 29) (.leaf 27)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 6)) (.leaf 6)),
  .rank],.rank],.rank,.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 6 (.leaf 193) (.leaf 27)) (.link 5 (.leaf 32) (.link 3 (.leaf 4) (.leaf 27)))) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 6 (.leaf 173) (.link 3 (.leaf 27) (.leaf 27))) (.link 5 (.leaf 4) (.leaf 59))) (.leaf 1))],
  .fork [.unit (.link 0 (.link 7 (.leaf 139) (.link 6 (.leaf 82) (.link 3 (.leaf 47) (.leaf 47)))) (.leaf 16)),
  .fork [.unit (.link 0 (.link 9 (.link 6 (.leaf 193) (.leaf 185)) (.link 5 (.leaf 4) (.leaf 109))) (.leaf 1))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 7 (.leaf 257) (.link 8 (.leaf 294) (.link 4 (.leaf 16) (.leaf 276)))) (.leaf 16))]]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 6 (.leaf 174) (.link 3 (.leaf 27) (.leaf 27))) (.link 5 (.leaf 4) (.leaf 59))) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 199) (.link 3 (.leaf 4) (.leaf 27))) (.link 4 (.leaf 9) (.leaf 16))) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 6 (.leaf 193) (.link 3 (.leaf 9) (.leaf 27))) (.link 5 (.leaf 4) (.leaf 109))) (.leaf 1))]],
  .fork [.fork [.unit (.link 0 (.link 0 (.leaf 114) (.link 5 (.leaf 47) (.link 0 (.leaf 109) (.leaf 178)))) (.leaf 1))],
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 6 (.leaf 194) (.link 3 (.leaf 9) (.leaf 47))) (.link 5 (.leaf 4) (.leaf 59))) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 6 (.leaf 194) (.link 3 (.leaf 9) (.leaf 27))) (.link 5 (.leaf 4) (.leaf 109))) (.leaf 1))],
  .rank],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 142) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 249)) (.leaf 9)),
  .rank],.rank],.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 199) (.link 3 (.leaf 4) (.leaf 27))) (.link 4 (.leaf 6) (.leaf 32))) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 154) (.link 6 (.leaf 32) (.link 3 (.leaf 6) (.leaf 27)))) (.leaf 92)) (.leaf 1))]],
  .fork [.unit (.link 0 (.link 9 (.link 6 (.leaf 158) (.leaf 198)) (.link 5 (.leaf 4) (.leaf 59))) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 142) (.link 3 (.leaf 27) (.leaf 47))) (.leaf 92)) (.leaf 6)) (.leaf 1))],
  .rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 5 (.leaf 171) (.leaf 109)) (.link 4 (.leaf 42) (.leaf 92))) (.leaf 1)),
  .rank],.rank],.rank],.route 15,.route 15,.route 15],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 217) (.leaf 92)) (.link 4 (.leaf 47) (.leaf 92))) (.leaf 6)) (.leaf 6)),
  .rank],.rank,.rank],.rank,.rank],.route 15,.route 15],.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 6 (.leaf 159) (.leaf 198)) (.link 5 (.leaf 4) (.leaf 59))) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.leaf 154) (.link 6 (.leaf 47) (.link 0 (.leaf 92) (.link 4 (.leaf 4) (.leaf 32))))) (.leaf 1))],
  .rank],
  .fork [.fork [.unit (.link 0 (.link 7 (.leaf 199) (.link 5 (.leaf 92) (.link 3 (.leaf 1) (.leaf 25)))) (.leaf 16))],
  .fork [.unit (.link 0 (.link 7 (.link 9 (.link 4 (.leaf 172) (.leaf 92)) (.leaf 27)) (.leaf 220)) (.leaf 16)),
  .rank],.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 172) (.leaf 47)) (.leaf 109)) (.leaf 220)) (.leaf 9)),
  .rank],.rank,.rank],.rank,.rank],.rank,.rank],.route 5,.route 5,.route 5],.rank,.route 4,
  .route 4]

theorem pass7x7x7x6 : verify book 63 [7,7,7,6] 6 19 plan7x7x7x6 = true := by decide +kernel

def plan7x7x7x5 : Plan :=
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 285) (.leaf 1)) (.link 3 (.leaf 27) (.leaf 27))) (.leaf 27)) (.leaf 32)),
  .fork [.unit (.link 0 (.link 9 (.link 6 (.leaf 193) (.link 3 (.leaf 27) (.leaf 27))) (.link 5 (.leaf 1) (.leaf 59))) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 120) (.leaf 199)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 6 (.leaf 173) (.link 3 (.leaf 27) (.leaf 27))) (.link 5 (.leaf 1) (.leaf 109))) (.leaf 1))]],
  .fork [.fork [.unit (.link 0 (.link 0 (.leaf 115) (.link 5 (.leaf 47) (.link 0 (.leaf 109) (.leaf 178)))) (.leaf 1))],
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 6 (.leaf 194) (.link 3 (.leaf 27) (.leaf 27))) (.link 5 (.leaf 1) (.leaf 59))) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 6 (.leaf 174) (.link 3 (.leaf 27) (.leaf 27))) (.link 5 (.leaf 1) (.leaf 109))) (.leaf 1))]],
  .fork [.unit (.link 0 (.link 8 (.leaf 257) (.link 8 (.link 3 (.leaf 1) (.leaf 47)) (.link 5 (.leaf 59) (.leaf 47)))) (.leaf 9)),
  .fork [.unit (.link 0 (.link 9 (.link 6 (.leaf 193) (.link 3 (.leaf 9) (.leaf 47))) (.link 5 (.leaf 1) (.leaf 109))) (.leaf 1))],
  .rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 5 (.leaf 171) (.leaf 109)) (.link 4 (.leaf 231) (.leaf 92))) (.leaf 1)),
  .rank],.rank],.rank],.route 16,.route 16,.route 16],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 6 (.leaf 198) (.leaf 1)) (.link 5 (.leaf 175) (.leaf 27))) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 152) (.leaf 92)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 6)) (.leaf 1))],
  .rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 115) (.link 0 (.leaf 92) (.link 3 (.leaf 47) (.leaf 47)))) (.leaf 6)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 3 (.leaf 71) (.leaf 27)) (.link 5 (.leaf 109) (.leaf 92))) (.leaf 6)) (.leaf 1)),
  .rank],.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 152) (.leaf 92)) (.link 4 (.leaf 9) (.leaf 92))) (.leaf 6)) (.leaf 1)),
  .rank],.rank,.rank],.rank,.rank],.route 16,.route 16],.route 6,.route 6,.route 6],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 6 (.leaf 198) (.leaf 4)) (.link 5 (.leaf 59) (.leaf 47))) (.leaf 212)),
  .fork [.unit (.link 0 (.link 9 (.link 6 (.link 5 (.leaf 154) (.leaf 47)) (.leaf 92)) (.link 5 (.leaf 1) (.leaf 59))) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 6 (.link 5 (.leaf 154) (.leaf 27)) (.leaf 92)) (.link 5 (.leaf 1) (.leaf 109))) (.leaf 1)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 8 (.leaf 142) (.link 7 (.leaf 92) (.link 4 (.leaf 47) (.leaf 92)))) (.leaf 209)),
  .rank],.rank,.rank],.rank,.rank],.route 8,.route 8,.route 8],.rank,.route 6,.route 6],.route 3,.route 3,
  .route 3]

theorem pass7x7x7x5 : verify book 63 [7,7,7,5] 5 20 plan7x7x7x5 = true := by decide +kernel

def plan7x7x7x4 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 6 (.leaf 198) (.leaf 92)) (.link 5 (.leaf 211) (.leaf 59))) (.leaf 1))],
  .fork [.unit (.link 0 (.link 7 (.leaf 164) (.link 5 (.leaf 32) (.link 3 (.leaf 211) (.leaf 47)))) (.leaf 92)),
  .rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 6 (.leaf 168) (.leaf 92)) (.link 5 (.link 4 (.leaf 103) (.leaf 1)) (.leaf 92))),
  .rank,.rank],.rank,.rank],.rank,.rank],.rank,.route 16,.route 16],.rank,.route 6,.route 6],.rank,.route 3,
  .route 3]

theorem pass7x7x7x4 : verify book 63 [7,7,7,4] 4 21 plan7x7x7x4 = true := by decide +kernel

def plan7x7x7x3 : Plan :=
  .rank

theorem pass7x7x7x3 : verify book 63 [7,7,7,3] 3 22 plan7x7x7x3 = true := by decide +kernel

def plan7x7x7x2 : Plan :=
  .rank

theorem pass7x7x7x2 : verify book 63 [7,7,7,2] 2 23 plan7x7x7x2 = true := by decide +kernel

def plan7x7x7x1 : Plan :=
  .rank

theorem pass7x7x7x1 : verify book 63 [7,7,7,1] 1 24 plan7x7x7x1 = true := by decide +kernel

def plan7x7x7 : Plan :=
  .fork [plan7x7x7x7,plan7x7x7x6,plan7x7x7x5,plan7x7x7x4,plan7x7x7x3,plan7x7x7x2,plan7x7x7x1]

theorem pass7x7x7 : verify book 64 [7,7,7] 7 25 plan7x7x7 = true := by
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
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 7 (.link 5 (.leaf 112) (.leaf 27)) (.link 6 (.leaf 16) (.leaf 185))) (.leaf 16)),
  .fork [.unit (.link 0 (.leaf 49) (.link 6 (.leaf 171) (.link 5 (.leaf 47) (.leaf 178))))]],
  .fork [.unit (.link 0 (.link 8 (.link 7 (.link 4 (.leaf 91) (.leaf 27)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 16)) (.leaf 9)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 134) (.leaf 32)) (.leaf 185)) (.leaf 16)) (.leaf 9))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 51) (.leaf 92)) (.leaf 185)) (.leaf 16)) (.leaf 9))]]],
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 107) (.leaf 27)) (.link 3 (.leaf 27) (.leaf 27))) (.leaf 9)) (.leaf 9)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 247) (.leaf 27)) (.link 3 (.leaf 27) (.leaf 47))) (.leaf 9)) (.leaf 9))],
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 137) (.leaf 47)) (.leaf 185)) (.leaf 9)) (.leaf 9)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 149) (.leaf 27)) (.leaf 185)) (.leaf 9)) (.leaf 9))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 7 (.link 4 (.leaf 34) (.leaf 16)) (.leaf 276)) (.link 4 (.leaf 9) (.link 0 (.leaf 16) (.leaf 16))))]]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 137) (.leaf 47)) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 9)) (.leaf 9)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 149) (.leaf 27)) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 9)) (.leaf 9))]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 6 (.leaf 53) (.link 4 (.leaf 47) (.leaf 147))) (.leaf 109)) (.leaf 9))],
  .rank],.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 4 (.leaf 36) (.leaf 9)) (.link 7 (.leaf 92) (.link 4 (.leaf 9) (.leaf 92)))) (.leaf 9)),
  .rank],.rank],.rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 4 (.link 0 (.leaf 91) (.leaf 32)) (.leaf 27)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 7 (.link 4 (.leaf 135) (.leaf 27)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 16)) (.leaf 6))],
  .fork [.unit (.link 0 (.link 5 (.leaf 62) (.leaf 6)) (.link 6 (.leaf 173) (.leaf 198))),
  .fork [.unit (.link 0 (.link 8 (.link 7 (.link 4 (.leaf 56) (.leaf 92)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 16)) (.leaf 6))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 7 (.leaf 171) (.link 5 (.leaf 12) (.leaf 178))) (.leaf 276))]]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 133) (.leaf 27)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 9)) (.leaf 6))],
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 133) (.leaf 47)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 9)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 144) (.leaf 27)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 9)) (.leaf 6))]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 138) (.leaf 92)) (.leaf 185)) (.leaf 9)) (.leaf 6))],
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 6 (.leaf 138) (.link 3 (.leaf 9) (.leaf 47))) (.link 5 (.leaf 9) (.leaf 59))) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 138) (.leaf 92)) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 9)) (.leaf 6))],
  .rank],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 8 (.link 4 (.leaf 56) (.leaf 9)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 9)) (.leaf 6)),
  .rank],.rank],.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 134) (.leaf 32)) (.link 4 (.leaf 32) (.leaf 47))) (.leaf 6)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 146) (.leaf 27)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 6)) (.leaf 6))]],
  .fork [.unit (.link 0 (.link 7 (.link 7 (.link 4 (.leaf 135) (.leaf 47)) (.leaf 47)) (.leaf 98)) (.leaf 16)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 146) (.leaf 47)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 6)) (.leaf 6))],
  .rank],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 150) (.leaf 92)) (.leaf 185)) (.leaf 6)) (.leaf 6)),
  .rank],.rank],.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 133) (.leaf 47)) (.link 4 (.leaf 6) (.leaf 92))) (.leaf 9)) (.leaf 6))],
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 150) (.leaf 92)) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 6)) (.leaf 6)),
  .rank],.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 146) (.leaf 47)) (.link 4 (.leaf 6) (.leaf 92))) (.leaf 6)) (.leaf 6)),
  .rank],.rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 91) (.leaf 27)) (.link 4 (.leaf 4) (.leaf 32))) (.leaf 27)) (.leaf 32)),
  .fork [.unit (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 134) (.leaf 27)) (.link 4 (.leaf 4) (.leaf 32))) (.leaf 27)) (.leaf 16))],
  .fork [.unit (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 134) (.leaf 16)) (.link 3 (.leaf 4) (.leaf 47))) (.leaf 27)) (.leaf 16)),
  .fork [.unit (.link 0 (.leaf 8) (.link 8 (.leaf 16) (.link 7 (.link 4 (.leaf 16) (.leaf 27)) (.link 4 (.leaf 27) (.leaf 92)))))]],
  .fork [.fork [.unit (.link 0 (.link 7 (.leaf 56) (.link 8 (.link 3 (.leaf 4) (.leaf 47)) (.link 4 (.leaf 16) (.leaf 92)))) (.leaf 16))],
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.leaf 8) (.link 8 (.leaf 9) (.link 0 (.link 3 (.leaf 27) (.leaf 47)) (.link 5 (.leaf 27) (.leaf 59))))),
  .fork [.unit (.link 0 (.leaf 8) (.link 8 (.leaf 9) (.link 0 (.link 3 (.leaf 27) (.leaf 27)) (.link 5 (.leaf 27) (.leaf 109)))))]],
  .fork [.unit (.link 0 (.link 8 (.leaf 56) (.link 8 (.link 3 (.leaf 4) (.leaf 47)) (.link 5 (.leaf 59) (.leaf 47)))) (.leaf 9)),
  .fork [.unit (.link 0 (.link 8 (.leaf 56) (.link 8 (.leaf 154) (.link 5 (.leaf 47) (.leaf 109)))) (.leaf 9))],
  .rank],
  .fork [.fork [.unit (.link 0 (.link 8 (.leaf 142) (.link 7 (.leaf 92) (.link 4 (.leaf 46) (.leaf 92)))) (.leaf 9)),
  .rank],.rank],.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.leaf 26) (.link 8 (.link 3 (.leaf 4) (.leaf 47)) (.link 5 (.leaf 47) (.leaf 109)))) (.leaf 9))],
  .fork [.unit (.link 0 (.link 8 (.leaf 144) (.link 6 (.leaf 172) (.link 3 (.leaf 9) (.leaf 27)))) (.leaf 9)),
  .rank],.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.leaf 133) (.link 6 (.leaf 154) (.leaf 198))) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 143) (.leaf 47)) (.link 4 (.leaf 4) (.leaf 32))) (.leaf 27)) (.leaf 6))],
  .rank],.route 17,.route 17,.route 17],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 153) (.link 4 (.leaf 172) (.leaf 47))) (.leaf 9)) (.leaf 6)),
  .rank],.rank,.rank],.route 17,.route 17],.rank,.rank],.route 7,.route 7,.route 7],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 6 (.leaf 198) (.leaf 4)) (.link 5 (.leaf 59) (.leaf 47))) (.leaf 10)),
  .fork [.unit (.link 0 (.link 7 (.leaf 199) (.link 5 (.leaf 154) (.leaf 92))) (.leaf 7))],
  .fork [.unit (.link 0 (.link 7 (.leaf 129) (.link 0 (.leaf 92) (.link 4 (.leaf 27) (.leaf 92)))) (.leaf 32)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.leaf 8) (.link 8 (.leaf 142) (.link 7 (.leaf 92) (.link 4 (.leaf 47) (.leaf 92))))),
  .rank],.rank,.rank],.rank,.rank],.route 9,.route 9,.route 9],.rank,.route 7,.route 7],.rank,.route 4,
  .route 4]

theorem pass7x7x6x6 : verify book 63 [7,7,6,6] 6 20 plan7x7x6x6 = true := by decide +kernel

def plan7x7x6x5 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 137) (.leaf 1)) (.link 3 (.leaf 27) (.leaf 27))) (.leaf 27)) (.leaf 32))],
  .fork [.unit (.link 0 (.link 0 (.link 4 (.link 0 (.leaf 135) (.leaf 27)) (.leaf 16)) (.link 5 (.leaf 27) (.leaf 59))) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 5 (.link 0 (.leaf 153) (.leaf 32)) (.leaf 27)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 1))]],
  .fork [.unit (.link 0 (.link 7 (.leaf 259) (.link 7 (.link 4 (.leaf 135) (.leaf 47)) (.leaf 47))) (.leaf 16)),
  .fork [.unit (.link 0 (.link 0 (.leaf 116) (.link 5 (.leaf 47) (.link 0 (.leaf 109) (.leaf 178)))) (.leaf 1))],
  .rank],.fork [.fork [.unit (.link 0 (.link 7 (.leaf 146) (.link 6 (.leaf 364) (.leaf 185))) (.leaf 16)),.rank],
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 4 (.leaf 134) (.leaf 47)) (.link 7 (.leaf 59) (.link 4 (.leaf 9) (.leaf 32)))) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 5 (.leaf 146) (.leaf 191)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 1))],
  .rank],.route 18,.route 18,.route 18],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 6 (.leaf 144) (.link 4 (.leaf 47) (.leaf 147))) (.leaf 109)) (.leaf 1)),
  .rank],.rank,.rank],.route 18,.route 18],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.leaf 133) (.link 6 (.leaf 198) (.link 3 (.leaf 1) (.leaf 47)))) (.leaf 6)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 116) (.link 0 (.leaf 92) (.link 3 (.leaf 47) (.leaf 47)))) (.leaf 6)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 143) (.leaf 92)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 6)) (.leaf 1)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 153) (.leaf 16)) (.link 4 (.leaf 47) (.leaf 92))) (.leaf 6)) (.leaf 1)),
  .rank],.rank,.rank],.rank,.rank],.route 10,.route 10,.route 10],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.leaf 203) (.link 8 (.link 6 (.leaf 198) (.leaf 4)) (.link 5 (.leaf 47) (.leaf 109))))],
  .fork [.unit (.link 0 (.link 0 (.link 4 (.link 0 (.leaf 146) (.leaf 32)) (.leaf 4)) (.link 5 (.leaf 47) (.leaf 109))) (.leaf 1)),
  .rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 4 (.leaf 71) (.leaf 92)) (.link 7 (.leaf 148) (.link 5 (.leaf 4) (.leaf 109)))),
  .rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank,.rank],.rank,.route 7,.route 7],.rank,.rank,
  .route 4]

theorem pass7x7x6x5 : verify book 63 [7,7,6,5] 5 21 plan7x7x6x5 = true := by decide +kernel

def plan7x7x6x4 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 5 (.leaf 150) (.leaf 47)) (.link 6 (.leaf 59) (.link 4 (.leaf 1) (.leaf 92)))) (.leaf 1)),
  .rank],
  .fork [.unit (.link 0 (.link 0 (.link 4 (.link 0 (.leaf 146) (.leaf 92)) (.leaf 1)) (.link 5 (.leaf 27) (.leaf 109))) (.leaf 1)),
  .rank,.rank],.rank,.rank],.rank,.rank,.rank],.rank,.route 16,.route 16],.rank,.route 6,.route 6],.rank,
  .route 3,
  .route 3]

theorem pass7x7x6x4 : verify book 63 [7,7,6,4] 4 22 plan7x7x6x4 = true := by decide +kernel

def plan7x7x6x3 : Plan :=
  .rank

theorem pass7x7x6x3 : verify book 63 [7,7,6,3] 3 23 plan7x7x6x3 = true := by decide +kernel

def plan7x7x6x2 : Plan :=
  .route 26

theorem pass7x7x6x2 : verify book 63 [7,7,6,2] 2 24 plan7x7x6x2 = true := by decide +kernel

def plan7x7x6x1 : Plan :=
  .route 26

theorem pass7x7x6x1 : verify book 63 [7,7,6,1] 1 25 plan7x7x6x1 = true := by decide +kernel

def plan7x7x6 : Plan :=
  .fork [plan7x7x6x6,plan7x7x6x5,plan7x7x6x4,plan7x7x6x3,plan7x7x6x2,plan7x7x6x1]

theorem pass7x7x6 : verify book 64 [7,7,6] 6 26 plan7x7x6 = true := by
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
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 199) (.link 3 (.leaf 27) (.leaf 27))) (.leaf 32)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 8 (.leaf 116) (.link 7 (.leaf 116) (.link 4 (.leaf 27) (.leaf 92)))) (.leaf 27))]],
  .fork [.unit (.link 0 (.link 7 (.leaf 141) (.link 6 (.leaf 51) (.link 3 (.leaf 47) (.leaf 47)))) (.leaf 32)),
  .fork [.unit (.link 0 (.link 7 (.leaf 53) (.link 0 (.leaf 92) (.link 3 (.leaf 47) (.leaf 75)))) (.leaf 32))],
  .rank],.route 19,.route 19,.route 19],
  .fork [.fork [.unit (.link 0 (.link 8 (.leaf 141) (.link 6 (.leaf 133) (.link 3 (.leaf 47) (.leaf 47)))) (.leaf 9)),
  .fork [.unit (.link 0 (.link 8 (.leaf 107) (.link 6 (.leaf 144) (.link 3 (.leaf 47) (.leaf 47)))) (.leaf 9))],
  .fork [.unit (.link 0 (.link 8 (.leaf 153) (.link 7 (.leaf 116) (.link 4 (.leaf 9) (.leaf 92)))) (.leaf 27)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 6 (.leaf 144) (.link 3 (.leaf 46) (.leaf 47))) (.leaf 109)) (.leaf 9)),
  .rank],.rank,.rank],.route 19,.route 19],.route 12,.route 12,.route 12],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.leaf 141) (.link 6 (.leaf 143) (.link 3 (.leaf 47) (.leaf 47)))) (.leaf 6))],
  .fork [.unit (.link 0 (.link 8 (.leaf 116) (.link 7 (.leaf 92) (.link 4 (.leaf 47) (.leaf 92)))) (.leaf 14)),
  .rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 5 (.leaf 321) (.leaf 335)) (.link 6 (.leaf 92) (.leaf 339))),.rank,.rank],
  .rank,.rank],.route 19,.route 19],.rank,.route 12,.route 12],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.leaf 8) (.link 8 (.link 6 (.leaf 144) (.link 3 (.leaf 47) (.leaf 47))) (.leaf 109))),
  .rank],
  .fork [.unit (.link 0 (.link 4 (.leaf 143) (.leaf 27)) (.link 7 (.leaf 148) (.link 5 (.leaf 4) (.leaf 109)))),
  .rank,.rank],.rank,.rank],.rank,.route 19,.route 19],.rank,.route 12,.route 12],.rank,.route 7,.route 7],.rank,
  .route 31,.route 4],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 6 (.leaf 148) (.link 5 (.leaf 153) (.leaf 1))) (.link 5 (.leaf 47) (.leaf 109))),
  .rank,.rank],.rank,.rank,.rank],.rank,.route 19,.route 19],.rank,.route 12,.route 12],.rank,.rank,.rank],.rank,
  .rank,.route 31],.rank,.rank,
  .route 26]

theorem pass7x7x5 : verify book 64 [7,7,5] 5 27 plan7x7x5 = true := by decide +kernel

def plan7x7x4 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 5 (.leaf 150) (.leaf 92)) (.link 6 (.leaf 146) (.leaf 155))),
  .rank,.rank,.rank],.rank,.rank,.rank],.rank,.route 19,.route 19],.rank,.route 12,.route 12],.rank,.route 36,
  .route 36],.rank,.rank,.route 31],.rank,.rank,
  .rank]

theorem pass7x7x4 : verify book 64 [7,7,4] 4 28 plan7x7x4 = true := by decide +kernel

def plan7x7x3 : Plan :=
  .route 0

theorem pass7x7x3 : verify book 64 [7,7,3] 3 29 plan7x7x3 = true := by decide +kernel

def plan7x7x2 : Plan :=
  .route 0

theorem pass7x7x2 : verify book 64 [7,7,2] 2 30 plan7x7x2 = true := by decide +kernel

def plan7x7x1 : Plan :=
  .route 0

theorem pass7x7x1 : verify book 64 [7,7,1] 1 31 plan7x7x1 = true := by decide +kernel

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
end KiwiLean.S0047.FiniteCore.Prefix.FortySix
