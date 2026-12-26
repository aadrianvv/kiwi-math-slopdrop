import KiwiLean.S0047.FinitePrefixBranches
import KiwiLean.S0047.FinitePrefix46Book

namespace KiwiLean.S0047.FiniteCore.Prefix.FortySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan9x8x8 : Plan :=
  .fork [.fork [.fork [.short,
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 88) (.leaf 147)) (.link 4 (.leaf 9) (.leaf 16))) (.leaf 6)) (.leaf 6)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 76) (.leaf 94)) (.leaf 185)) (.leaf 9)) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 170) (.link 4 (.leaf 69) (.leaf 147))) (.leaf 6)) (.leaf 6)) (.leaf 0))]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 88) (.leaf 94)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 6)) (.leaf 6)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 88) (.leaf 80)) (.link 3 (.leaf 9) (.leaf 47))) (.leaf 6)) (.leaf 6)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 88) (.leaf 94)) (.link 4 (.leaf 6) (.leaf 92))) (.leaf 6)) (.leaf 6)) (.leaf 0))]]]]],
  .fork [.short,.fork [.route 11],.fork [.route 11,.route 11],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 55) (.leaf 80)) (.leaf 185)) (.leaf 16)) (.leaf 6)) (.leaf 0)),
  .route 11,.route 11],.fork [.fork [.route 20,
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 55) (.leaf 16)) (.link 4 (.leaf 88) (.leaf 47))) (.leaf 6)) (.leaf 6)) (.leaf 0))]],
  .route 11],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 50) (.leaf 6)) (.link 4 (.leaf 101) (.leaf 276))) (.leaf 6)) (.leaf 6)) (.leaf 0))]]]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 142) (.link 4 (.leaf 89) (.leaf 147))) (.leaf 9)) (.leaf 9)) (.leaf 0))],
  .fork [.route 11,.route 11],.route 14,.route 14,.route 14,.route 14],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 89) (.leaf 33)) (.leaf 185)) (.leaf 16)) (.leaf 9)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 89) (.leaf 33)) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 16)) (.leaf 9)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 89) (.leaf 47)) (.link 4 (.leaf 9) (.leaf 35))) (.leaf 9)) (.leaf 9)) (.leaf 0))]]],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 171) (.leaf 4)) (.leaf 178)) (.leaf 25)) (.leaf 6)) (.leaf 0)),
  .route 11,.route 11,.route 11],.route 14,.route 14,.route 14],.route 4,.route 4,.route 4,.route 4],
  .fork [.fork [.short,.fork [.route 13],.fork [.route 13,.route 13],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 176) (.leaf 6)) (.leaf 122)) (.link 4 (.leaf 9) (.leaf 16))) (.leaf 1)) (.leaf 0)),
  .route 13,.route 13],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 4 (.leaf 88) (.leaf 101)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 16)) (.leaf 1)) (.leaf 0))],
  .fork [.route 21,
  .fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 113) (.link 0 (.link 4 (.leaf 9) (.leaf 16)) (.link 3 (.leaf 47) (.leaf 66)))) (.leaf 1)) (.leaf 0))]],
  .route 13],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 88) (.leaf 80)) (.link 4 (.leaf 32) (.leaf 47))) (.leaf 6)) (.leaf 1)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 4 (.leaf 88) (.leaf 101)) (.link 4 (.leaf 6) (.leaf 92))) (.leaf 16)) (.leaf 1)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 88) (.leaf 6)) (.link 4 (.leaf 268) (.leaf 276))) (.leaf 6)) (.leaf 1)) (.leaf 0))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 76) (.leaf 6)) (.link 4 (.leaf 94) (.leaf 322))) (.leaf 6)) (.leaf 1)) (.leaf 0))]]]]]]],
  .fork [.fork [.route 13,.route 13],.fork [.route 11,.route 11,.route 11],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 5 (.leaf 104) (.leaf 4)) (.link 6 (.leaf 179) (.leaf 185))) (.leaf 1)) (.leaf 0)),
  .route 11,.route 11,.route 11],.fork [.fork [.route 20,
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 171) (.leaf 4)) (.link 4 (.leaf 47) (.leaf 80))) (.leaf 6)) (.leaf 1)) (.leaf 0))]],
  .route 11,.route 11],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 55) (.leaf 59)) (.link 3 (.leaf 47) (.leaf 69))) (.leaf 6)) (.leaf 1)) (.leaf 0)),
  .route 20],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 88) (.leaf 6)) (.link 4 (.leaf 276) (.leaf 269))) (.leaf 6)) (.leaf 1)) (.leaf 0))]]]],
  .route 11],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 88) (.leaf 361)) (.link 4 (.leaf 4) (.leaf 84))) (.leaf 6)) (.leaf 1)) (.leaf 0))]]]]]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 173) (.leaf 37)) (.leaf 185)) (.leaf 9)) (.leaf 1)) (.leaf 0)),
  .route 13,.route 13,.route 13],.route 5,.route 5,.route 5,.route 5],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 154) (.leaf 16)) (.link 3 (.leaf 27) (.leaf 21))) (.leaf 16)) (.leaf 1)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 171) (.leaf 4)) (.link 3 (.leaf 4) (.link 0 (.leaf 4) (.leaf 47)))) (.leaf 16)) (.leaf 1)) (.leaf 0))]],
  .fork [.route 21,.fork [.route 21],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 5 (.leaf 114) (.link 0 (.leaf 92) (.leaf 178))) (.leaf 35)) (.leaf 1)) (.leaf 0))]]],
  .route 13,.route 13],.route 5,.route 5,.route 5],.route 4,.route 4,.route 4],.fork [.fork [.fork [.route 13,
  .route 13,.route 13],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 7 (.leaf 176) (.link 4 (.leaf 90) (.leaf 6))) (.link 4 (.leaf 9) (.leaf 16))) (.leaf 1)) (.leaf 0)),
  .route 13,.route 13,.route 13],.route 6,.route 6,.route 6,.route 6],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 5 (.leaf 106) (.leaf 4)) (.link 6 (.leaf 179) (.leaf 185))) (.leaf 1)) (.leaf 0)),
  .route 8,.route 8,.route 8,.route 8],.route 34,.route 6,.route 6,.route 6],.route 3,.route 3,.route 3,
  .route 3],.fork [.fork [.fork [.fork [.route 58],.route 40,.route 13,.route 13,.route 13],
  .fork [.fork [.route 58,.fork [.route 58],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.link 4 (.leaf 103) (.leaf 1)) (.leaf 92)) (.leaf 185)) (.leaf 6)) (.leaf 1)) (.leaf 0))]]],
  .route 40,.route 13,.route 13],.route 6,.route 6,.route 6],.route 28,.route 3,.route 3,.route 3],
  .fork [.fork [.fork [.fork [.fork [.route 58],.fork [.route 58,.route 58],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 9 (.link 4 (.leaf 103) (.leaf 16)) (.link 4 (.leaf 1) (.link 0 (.leaf 47) (.leaf 92)))) (.leaf 1)) (.leaf 1)) (.leaf 0))],
  .route 58],.rank],.route 40,.route 13,.route 13],.fork [.fork [.fork [.fork [.route 110],.route 58,.route 58],
  .rank,.rank],.route 40,.route 13],.route 6,.route 6],.route 28,.route 3,.route 3],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.leaf 164) (.link 4 (.leaf 92) (.leaf 92))) (.link 3 (.leaf 1) (.leaf 230))) (.leaf 0)),
  .rank,.route 110],.route 58,.route 58],.rank,.rank],.route 40,.route 13],.rank,.route 6],.route 28,.route 3],
  .rank,
  .rank]

theorem pass9x8x8 : verify book 64 [9,8,8] 8 21 plan9x8x8 = true := by decide +kernel

def plan9x8x7 : Plan :=
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 5 (.leaf 151) (.leaf 9)) (.link 6 (.leaf 56) (.link 3 (.leaf 9) (.leaf 9)))) (.leaf 9)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 26) (.leaf 145)) (.leaf 185)) (.leaf 9)) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 145) (.leaf 96)) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 9)) (.leaf 6)) (.leaf 0))]],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 56) (.link 8 (.link 4 (.leaf 145) (.leaf 6)) (.leaf 178))) (.leaf 6)) (.leaf 0)),
  .fork [.route 22],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 3 (.leaf 24) (.leaf 9)) (.link 5 (.leaf 151) (.leaf 47))) (.leaf 6)) (.leaf 6)) (.leaf 0))]]],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 56) (.leaf 80)) (.leaf 185)) (.leaf 16)) (.leaf 6)) (.leaf 0)),
  .fork [.route 22],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 91) (.leaf 147)) (.link 4 (.leaf 6) (.leaf 32))) (.leaf 6)) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 158) (.link 4 (.leaf 134) (.leaf 147))) (.leaf 6)) (.leaf 6)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 150) (.leaf 147)) (.link 3 (.leaf 6) (.leaf 9))) (.leaf 6)) (.leaf 6)) (.leaf 0))]]]],
  .fork [.fork [.route 22,
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 134) (.leaf 118)) (.leaf 185)) (.leaf 6)) (.leaf 6)) (.leaf 0))]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 134) (.leaf 118)) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 6)) (.leaf 6)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 51) (.leaf 9)) (.link 4 (.leaf 92) (.leaf 101))) (.leaf 6)) (.leaf 6)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 3 (.leaf 22) (.leaf 6)) (.link 5 (.leaf 297) (.leaf 276))) (.leaf 6)) (.leaf 6)) (.leaf 0))]]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 134) (.leaf 47)) (.link 4 (.leaf 6) (.leaf 101))) (.leaf 6)) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 150) (.leaf 94)) (.link 3 (.leaf 6) (.leaf 27))) (.leaf 6)) (.leaf 6)) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 51) (.leaf 6)) (.link 4 (.leaf 101) (.leaf 276))) (.leaf 6)) (.leaf 6)) (.leaf 0))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 336) (.leaf 322)) (.leaf 301)) (.leaf 6)) (.leaf 6)) (.leaf 0))]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 336) (.leaf 361)) (.leaf 118)) (.leaf 6)) (.leaf 6)) (.leaf 0))]]]]]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 45) (.leaf 119)) (.leaf 185)) (.leaf 9)) (.leaf 9)) (.leaf 0)),
  .fork [.route 22],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 36) (.leaf 9)) (.link 4 (.leaf 89) (.leaf 47))) (.leaf 9)) (.leaf 9)) (.leaf 0))]]],
  .fork [.route 11,.route 11,.route 11,.route 11],.route 7,.route 7,.route 7,.route 7],.fork [.fork [.route 51,
  .route 9,.route 9,.route 9,.route 9],.route 35,.route 7,.route 7,.route 7],.fork [.fork [.fork [.route 51,
  .route 51,.route 51],.route 9,.route 9,.route 9],.route 35,.route 7,.route 7],.route 4,.route 4,.route 4],
  .fork [.fork [.fork [.route 13,.route 13,.route 13,.route 13],.fork [.route 53,.route 10,.route 10,.route 10,
  .route 10],.route 37,.route 37,.route 37,.route 37],.fork [.fork [.fork [.route 22],.route 42,.route 13,
  .route 13,.route 13],.fork [.fork [.route 17,.route 17,.route 17],.route 10,.route 10,.route 10],.route 7,
  .route 7,.route 7],.route 29,.route 29,.route 4,.route 4],.fork [.fork [.fork [.fork [.route 22,
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 53) (.leaf 16)) (.link 3 (.leaf 71) (.leaf 47))) (.leaf 16)) (.leaf 1)) (.leaf 0))]],
  .fork [.route 18,.route 18,.route 18],.route 13,.route 13,.route 13],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 12) (.link 0 (.link 4 (.leaf 27) (.leaf 32)) (.link 3 (.leaf 1) (.link 0 (.leaf 27) (.leaf 27))))) (.leaf 1)) (.leaf 0)),
  .route 53,.route 53,.route 53],.route 10,.route 10,.route 10],.route 6,.route 6,.route 6],
  .fork [.fork [.fork [.fork [.route 59],.fork [.route 22,.route 22],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 3 (.leaf 71) (.leaf 47)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 7)) (.leaf 1)) (.leaf 0))],
  .route 22],.rank],.route 8,.route 8,.route 8],.route 34,.route 6,.route 6],.route 3,.route 3,.route 3],
  .fork [.fork [.fork [.fork [.fork [.route 58,.route 58],.route 49,.route 49,.route 49],.route 40,.route 13,
  .route 13],.route 32,.route 6,.route 6],.route 28,.route 3,.route 3],.route 26,.route 26,
  .route 26]

theorem pass9x8x7 : verify book 64 [9,8,7] 7 22 plan9x8x7 = true := by decide +kernel

def plan9x8x6 : Plan :=
  .fork [.fork [.fork [.fork [.route 19,.route 12,.route 12,.route 12,.route 12],.fork [.fork [.route 19],
  .route 44,.route 12,.route 12,.route 12],.fork [.fork [.route 22,.route 19,.route 19],.route 44,.route 12,
  .route 12],.fork [.fork [.fork [.route 61,.route 61],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 88) (.leaf 16)) (.link 4 (.leaf 47) (.leaf 92))) (.leaf 6)) (.leaf 5)) (.leaf 0))],
  .route 22],.route 19],.route 44,.route 12],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 88) (.leaf 276)) (.link 4 (.leaf 6) (.leaf 92))) (.leaf 6)) (.leaf 5)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 76) (.leaf 47)) (.link 4 (.leaf 6) (.leaf 322))) (.leaf 6)) (.leaf 5)) (.leaf 0))]]],
  .route 61],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.leaf 338) (.link 5 (.leaf 6) (.leaf 381))) (.leaf 118)) (.leaf 5)) (.leaf 0))]]]]]]],
  .route 44],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.leaf 88) (.link 4 (.leaf 88) (.leaf 404))) (.leaf 6)) (.leaf 5)) (.leaf 0))]]]]]]]]]]],
  .fork [.fork [.fork [.route 19,.route 19],.fork [.route 55,.route 19,.route 19],.route 12,.route 12,.route 12],
  .fork [.fork [.route 20,.route 17,.route 17,.route 17],.route 11,.route 11,.route 11],.route 7,.route 7,
  .route 7],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 6 (.leaf 154) (.leaf 159)) (.link 5 (.leaf 27) (.leaf 59))) (.leaf 5)) (.leaf 0))],
  .route 51,.route 19,.route 19],.route 9,.route 9,.route 9],.route 35,.route 7,.route 7],.route 31,.route 4,
  .route 4],.route 1,.route 1,.route 1,.route 1,
  .route 1]

theorem pass9x8x6 : verify book 64 [9,8,6] 6 23 plan9x8x6 = true := by decide +kernel

def plan9x8x5 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.route 22,.route 19,.route 19,.route 19],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 133) (.leaf 27)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 9)) (.leaf 5)) (.leaf 0))],
  .route 55,.route 19,.route 19],.route 12,.route 12,.route 12],.fork [.fork [.fork [.route 61,.route 61],
  .route 52,.route 19,.route 19],.route 44,.route 12,.route 12],.route 36,.route 36,.route 36],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 133) (.link 6 (.leaf 154) (.leaf 198))) (.leaf 5)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 143) (.leaf 47)) (.link 4 (.leaf 4) (.leaf 32))) (.leaf 27)) (.leaf 5)) (.leaf 0))],
  .rank],.route 79,.route 19,.route 19],.route 41,.route 12,.route 12],.route 70,.route 7,.route 7],.rank,
  .route 31,.route 4],.route 1,.route 1,.route 1,
  .route 1]

theorem pass9x8x5 : verify book 64 [9,8,5] 5 24 plan9x8x5 = true := by decide +kernel

def plan9x8x4 : Plan :=
  .route 0

theorem pass9x8x4 : verify book 64 [9,8,4] 4 25 plan9x8x4 = true := by decide +kernel

def plan9x8x3 : Plan :=
  .route 0

theorem pass9x8x3 : verify book 64 [9,8,3] 3 26 plan9x8x3 = true := by decide +kernel

def plan9x8x2 : Plan :=
  .route 0

theorem pass9x8x2 : verify book 64 [9,8,2] 2 27 plan9x8x2 = true := by decide +kernel

def plan9x8x1 : Plan :=
  .route 0

theorem pass9x8x1 : verify book 64 [9,8,1] 1 28 plan9x8x1 = true := by decide +kernel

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
end KiwiLean.S0047.FiniteCore.Prefix.FortySix
