import KiwiLean.S0047.FinitePrefixBranches
import KiwiLean.S0047.FinitePrefix46Book

namespace KiwiLean.S0047.FiniteCore.Prefix.FortySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan9x9x9 : Plan :=
  .fork [.fork [.short,.fork [.short,
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 88) (.leaf 101)) (.link 4 (.leaf 16) (.leaf 42))) (.leaf 6)) (.leaf 6))]],
  .fork [.short,.route 14,.route 14],.fork [.short,.route 14,.route 14,.route 14],.route 4,.route 4,.route 4,
  .route 4,.route 4],.fork [.fork [.short,
  .fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 158) (.link 7 (.leaf 118) (.link 3 (.leaf 9) (.leaf 73)))) (.leaf 6)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 170) (.link 4 (.leaf 101) (.leaf 94))) (.leaf 6)) (.leaf 6)) (.leaf 1))]]],
  .fork [.short,.fork [.route 15],
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 64) (.link 5 (.leaf 94) (.leaf 178))) (.leaf 6)) (.leaf 6)) (.leaf 1)),
  .route 15],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.link 4 (.leaf 55) (.leaf 6)) (.link 4 (.leaf 47) (.leaf 101))) (.leaf 6)) (.leaf 6)) (.leaf 1))]]]],
  .fork [.short,.route 5,.route 5,.route 5,.route 5],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 142) (.link 4 (.leaf 4) (.leaf 147))) (.leaf 123)) (.leaf 9)) (.leaf 1))],
  .route 5,.route 5,.route 5,.route 5],.route 4,.route 4,.route 4,.route 4],.fork [.fork [.short,.route 6,
  .route 6,.route 6,.route 6],.fork [.short,.fork [.route 8],.route 6,.route 6,.route 6,.route 6],.route 3,
  .route 3,.route 3,.route 3,.route 3],.fork [.fork [.fork [.route 16],.fork [.route 16,.route 16],.route 6,
  .route 6,.route 6,.route 6],.fork [.fork [.route 8,.route 8,.route 8],.route 47,.route 6,.route 6,.route 6],
  .route 3,.route 3,.route 3,.route 3],.fork [.fork [.fork [.route 48,.route 16,.route 16,.route 16],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.link 5 (.leaf 120) (.leaf 178)) (.link 4 (.leaf 1) (.leaf 32))) (.leaf 6)) (.leaf 1)) (.leaf 1))],
  .route 48,.route 16,.route 16],.route 6,.route 6,.route 6],.route 30,.route 3,.route 3,.route 3],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.link 0 (.leaf 90) (.link 3 (.leaf 1) (.leaf 27))) (.leaf 1)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 1)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.link 0 (.leaf 90) (.link 3 (.leaf 1) (.leaf 47))) (.leaf 1)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 1)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 103) (.leaf 173)) (.link 4 (.leaf 209) (.leaf 92))) (.leaf 1)) (.leaf 1))]]],
  .route 48,.route 16,.route 16],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.link 0 (.leaf 152) (.leaf 226)) (.leaf 1)) (.link 4 (.leaf 32) (.leaf 47))) (.leaf 1)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 29) (.leaf 27)) (.link 5 (.leaf 1) (.link 0 (.leaf 92) (.link 3 (.leaf 1) (.leaf 27))))) (.leaf 1)) (.leaf 1))]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.link 0 (.leaf 90) (.link 3 (.leaf 1) (.leaf 47))) (.leaf 1)) (.link 4 (.leaf 6) (.leaf 92))) (.leaf 1)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.link 5 (.leaf 120) (.leaf 283)) (.link 4 (.leaf 1) (.leaf 276))) (.leaf 6)) (.leaf 1)) (.leaf 1))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.link 5 (.leaf 115) (.leaf 1)) (.leaf 322)) (.link 3 (.leaf 1) (.leaf 303))) (.leaf 1)) (.leaf 1))]]]]],
  .route 48,.route 16],.route 6,.route 6],.route 30,.route 3,.route 3],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.link 5 (.leaf 152) (.leaf 1)) (.leaf 92)) (.link 3 (.leaf 1) (.link 0 (.leaf 1) (.leaf 47)))) (.leaf 1)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 164) (.leaf 213)) (.leaf 92)) (.link 3 (.leaf 208) (.leaf 27))) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 7 (.link 5 (.leaf 270) (.link 3 (.leaf 1) (.leaf 47))) (.link 4 (.leaf 1) (.leaf 276))) (.leaf 208)) (.leaf 1))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 329) (.leaf 322)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 1)) (.leaf 1))]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.link 0 (.leaf 103) (.leaf 276)) (.leaf 1)) (.link 5 (.leaf 211) (.leaf 109))) (.leaf 1)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.link 5 (.leaf 115) (.leaf 1)) (.leaf 322)) (.link 3 (.leaf 1) (.leaf 304))) (.leaf 1)) (.leaf 1))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 7 (.link 4 (.leaf 259) (.leaf 283)) (.leaf 363)) (.leaf 211)) (.leaf 1)) (.leaf 1))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 348) (.link 5 (.leaf 385) (.leaf 381))) (.leaf 1)) (.leaf 1))]]]]]]],
  .route 48,.route 16],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 284) (.leaf 322)) (.link 4 (.leaf 209) (.leaf 276))) (.leaf 1)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.link 5 (.leaf 364) (.leaf 1)) (.link 4 (.leaf 213) (.leaf 361))) (.leaf 6)) (.leaf 1)) (.leaf 1))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.link 4 (.leaf 315) (.leaf 1)) (.leaf 381)) (.leaf 302)) (.leaf 1)) (.leaf 1))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.leaf 273) (.link 5 (.leaf 250) (.leaf 399))) (.leaf 6)) (.leaf 1)) (.leaf 1))]]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.leaf 257) (.link 6 (.leaf 251) (.leaf 404))) (.leaf 6)) (.leaf 1)) (.leaf 1))]]]]]]]]],
  .route 48],.route 6],.route 30,.route 3],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 308) (.leaf 1)) (.link 5 (.leaf 322) (.leaf 363))) (.leaf 1)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 348) (.link 5 (.leaf 381) (.leaf 389))) (.leaf 1)) (.leaf 1))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 0 (.link 4 (.leaf 357) (.leaf 399)) (.leaf 212)) (.leaf 211)) (.leaf 1)) (.leaf 1))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 0 (.link 4 (.leaf 312) (.leaf 404)) (.leaf 212)) (.leaf 211)) (.leaf 1)) (.leaf 1))]]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 7 (.leaf 386) (.link 5 (.leaf 1) (.leaf 410))) (.leaf 211)) (.leaf 1)) (.leaf 1))]]]]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 332) (.link 5 (.leaf 254) (.leaf 414))) (.leaf 1)) (.leaf 1))]]]]]]]]]]],
  .route 48],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 292) (.link 6 (.leaf 235) (.leaf 421))) (.leaf 1)) (.leaf 1))]]]]]]]]]]]]]]],
  .route 30],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.leaf 427) (.leaf 250)) (.leaf 211))]]]]]]]]]]]]]]]]]]]

theorem pass9x9x9 : verify book 64 [9,9,9] 9 19 plan9x9x9 = true := by decide +kernel

def plan9x9x8 : Plan :=
  .fork [.fork [.fork [.short,
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 51) (.leaf 6)) (.link 4 (.leaf 145) (.leaf 94))) (.leaf 6)) (.leaf 6))],
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 56) (.leaf 16)) (.link 4 (.leaf 88) (.leaf 73))) (.leaf 6)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 88) (.leaf 9)) (.link 4 (.leaf 76) (.leaf 96))) (.leaf 6)) (.leaf 6))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 76) (.leaf 6)) (.link 4 (.leaf 135) (.leaf 94))) (.leaf 6)) (.leaf 6))]]]],
  .fork [.short,.route 7,.route 7,.route 7,.route 7],.fork [.short,.fork [.route 9],.route 7,.route 7,.route 7,
  .route 7],.fork [.fork [.route 9,.route 9],.fork [.route 9,.route 9,.route 9],.route 7,.route 7,.route 7],
  .route 4,.route 4,.route 4,.route 4],.fork [.fork [.short,.fork [.route 10],.fork [.route 10,.route 10],
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.link 5 (.leaf 56) (.leaf 118)) (.leaf 185)) (.leaf 6)) (.leaf 6)) (.leaf 1)),
  .route 10,.route 10],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 170) (.link 4 (.leaf 101) (.leaf 96))) (.leaf 6)) (.leaf 6)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.link 4 (.leaf 56) (.leaf 6)) (.link 4 (.leaf 47) (.leaf 101))) (.leaf 6)) (.leaf 6)) (.leaf 1))]],
  .route 10],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 18) (.leaf 88)) (.link 4 (.leaf 66) (.leaf 276))) (.leaf 6)) (.leaf 1))]]]]]],
  .fork [.fork [.route 18],.fork [.route 10,.route 10],.route 7,.route 7,.route 7,.route 7],
  .fork [.fork [.route 9,.route 9,.route 9],.route 5,.route 5,.route 5,.route 5],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 142) (.link 0 (.leaf 159) (.leaf 184))) (.leaf 10)) (.leaf 1))],
  .route 9,.route 9,.route 9],.route 5,.route 5,.route 5],.route 4,.route 4,.route 4],
  .fork [.fork [.fork [.route 16,.route 16],.fork [.route 10,.route 10,.route 10],.route 6,.route 6,.route 6,
  .route 6],.fork [.fork [.route 8,.route 8,.route 8,.route 8],.fork [.fork [.route 17],.route 8,.route 8,
  .route 8],.route 6,.route 6,.route 6],.route 3,.route 3,.route 3,.route 3],.fork [.fork [.fork [.route 49,
  .fork [.route 18],.route 16,.route 16,.route 16],.route 32,.route 6,.route 6,.route 6],
  .fork [.fork [.fork [.route 49,.route 49,.route 49],.route 8,.route 8,.route 8],.route 32,.route 6,.route 6],
  .route 3,.route 3,.route 3],.route 26,.route 26,.route 26,
  .route 26]

theorem pass9x9x8 : verify book 64 [9,9,8] 8 20 plan9x9x8 = true := by decide +kernel

def plan9x9x7 : Plan :=
  .fork [.fork [.fork [.short,.fork [.route 12],.fork [.route 12,.route 12],.fork [.route 19,.route 12,
  .route 12],.fork [.fork [.route 19],
  .fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 113) (.link 0 (.leaf 170) (.link 3 (.leaf 9) (.leaf 27)))) (.leaf 6)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 113) (.link 0 (.leaf 158) (.link 3 (.leaf 9) (.leaf 47)))) (.leaf 6)) (.leaf 5))]],
  .route 12],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 113) (.link 0 (.leaf 88) (.link 3 (.leaf 27) (.leaf 47)))) (.leaf 6)) (.leaf 5))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 158) (.leaf 92)) (.link 3 (.leaf 6) (.leaf 69))) (.leaf 6)) (.leaf 5))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 7 (.leaf 297) (.link 3 (.leaf 6) (.leaf 73))) (.leaf 276)) (.leaf 6)) (.leaf 5))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 88) (.leaf 330)) (.link 3 (.leaf 6) (.leaf 69))) (.leaf 6)) (.leaf 5))]]]]]]],
  .fork [.fork [.route 12,.route 12],.fork [.route 12,.route 12,.route 12],.route 7,.route 7,.route 7,.route 7],
  .fork [.fork [.route 9,.route 9,.route 9,.route 9],.fork [.fork [.route 17],.route 9,.route 9,.route 9],
  .route 7,.route 7,.route 7],.route 31,.route 4,.route 4,.route 4],.fork [.fork [.fork [.route 12,.route 12,
  .route 12],.fork [.route 10,.route 10,.route 10,.route 10],.fork [.fork [.route 19],.route 10,.route 10,
  .route 10],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 7 (.link 4 (.leaf 88) (.leaf 27)) (.link 3 (.leaf 6) (.leaf 27))) (.leaf 32)) (.leaf 5)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 156) (.link 6 (.leaf 88) (.link 3 (.leaf 27) (.leaf 47)))) (.leaf 5)) (.leaf 1))],
  .route 19],.route 10,.route 10],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 113) (.link 0 (.leaf 92) (.link 3 (.leaf 47) (.leaf 73)))) (.leaf 5)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 113) (.link 7 (.leaf 94) (.link 4 (.leaf 27) (.leaf 276)))) (.leaf 5)) (.leaf 1))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 158) (.link 7 (.leaf 122) (.link 4 (.leaf 6) (.leaf 322)))) (.leaf 5)) (.leaf 1))]]]]],
  .route 10],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 88) (.leaf 381)) (.link 4 (.leaf 6) (.leaf 80))) (.leaf 5)) (.leaf 1))]]]]]]]]],
  .fork [.fork [.route 19,.fork [.route 18],.route 12,.route 12,.route 12],.route 33,.route 7,.route 7,.route 7],
  .fork [.fork [.fork [.route 50,.route 19,.route 19],.route 9,.route 9,.route 9],.route 5,.route 5,.route 5],
  .route 31,.route 4,.route 4],.fork [.fork [.fork [.fork [.route 19],.route 39,.route 12,.route 12,.route 12],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 190) (.leaf 245)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 1)) (.leaf 1)),
  .route 19,.route 19],.route 10,.route 10,.route 10],.route 6,.route 6,.route 6],.route 27,.route 3,.route 3,
  .route 3],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.link 0 (.leaf 152) (.leaf 27)) (.leaf 1)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 5)) (.leaf 1))],
  .route 49,.route 19,.route 19],.route 39,.route 12,.route 12],.route 32,.route 6,.route 6],.route 27,.route 3,
  .route 3],.route 26,.route 26,
  .route 26]

theorem pass9x9x7 : verify book 64 [9,9,7] 7 21 plan9x9x7 = true := by decide +kernel

def plan9x9x6 : Plan :=
  .fork [.fork [.fork [.fork [.route 12,.route 12,.route 12,.route 12],.fork [.route 19,.fork [.route 19],
  .route 12,.route 12,.route 12],.route 36,.route 36,.route 36,.route 36],.fork [.fork [.fork [.route 19],
  .route 41,.route 12,.route 12,.route 12],.fork [.fork [.route 17,.route 17,.route 17],.route 41,.route 12,
  .route 12],.route 7,.route 7,.route 7],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.leaf 8) (.link 8 (.link 6 (.leaf 159) (.leaf 32)) (.link 3 (.leaf 27) (.leaf 27)))) (.leaf 5)),
  .fork [.route 108],.route 19,.route 19],.route 9,.route 9,.route 9],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 141) (.link 6 (.leaf 35) (.link 3 (.leaf 47) (.leaf 47)))) (.leaf 6)) (.leaf 5)),
  .fork [.route 108],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.link 3 (.leaf 8) (.leaf 27)) (.link 4 (.leaf 4) (.leaf 276))) (.leaf 32)) (.leaf 6)) (.leaf 5))]]],
  .route 17,.route 17],.route 9,.route 9],.route 7,.route 7],.route 31,.route 4,.route 4],
  .fork [.fork [.fork [.fork [.route 19,.route 19],.fork [.route 18,.route 18,.route 18],.route 12,.route 12,
  .route 12],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 12) (.link 0 (.link 3 (.leaf 27) (.leaf 27)) (.link 4 (.leaf 27) (.leaf 32)))) (.leaf 5)) (.leaf 1)),
  .route 52,.route 19,.route 19],.route 10,.route 10,.route 10],.route 36,.route 36,.route 36],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 91) (.leaf 47)) (.link 4 (.leaf 4) (.leaf 32))) (.leaf 27)) (.leaf 5)) (.leaf 1))],
  .route 50,.route 19,.route 19],.route 41,.route 12,.route 12],.route 33,.route 7,.route 7],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 129) (.link 0 (.leaf 92) (.link 4 (.leaf 47) (.leaf 92)))) (.leaf 5)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 274) (.leaf 47)) (.leaf 276)) (.leaf 40)) (.leaf 5)) (.leaf 1))]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 8) (.link 0 (.link 4 (.leaf 4) (.leaf 276)) (.link 4 (.leaf 27) (.leaf 92)))) (.leaf 5)) (.leaf 1))],
  .route 108],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 8) (.link 0 (.link 3 (.leaf 27) (.leaf 27)) (.link 5 (.leaf 4) (.leaf 363)))) (.leaf 5)) (.leaf 1))]]]]],
  .route 50,.route 19],.route 9,.route 9],.route 5,.route 5],.route 31,.route 4],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 134) (.leaf 27)) (.link 5 (.leaf 107) (.leaf 135))) (.leaf 1)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 7 (.link 3 (.leaf 203) (.leaf 27)) (.link 4 (.leaf 27) (.leaf 92))) (.leaf 32)) (.leaf 5)) (.leaf 1))]],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 134) (.leaf 47)) (.link 5 (.leaf 247) (.leaf 135))) (.leaf 1)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 62) (.leaf 27)) (.link 4 (.leaf 134) (.leaf 146))) (.leaf 1)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 7 (.link 3 (.leaf 45) (.leaf 27)) (.link 4 (.leaf 1) (.leaf 276))) (.leaf 32)) (.leaf 5)) (.leaf 1))]]],
  .route 19,.route 19],.route 39,.route 12,.route 12],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 134) (.leaf 6)) (.link 5 (.leaf 146) (.leaf 150))) (.leaf 1)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 135) (.leaf 47)) (.link 4 (.leaf 1) (.leaf 276))) (.leaf 6)) (.leaf 5)) (.leaf 1))]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 261) (.link 0 (.leaf 92) (.link 4 (.leaf 27) (.leaf 276)))) (.leaf 5)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 134) (.leaf 6)) (.link 5 (.leaf 320) (.leaf 330))) (.leaf 1)) (.leaf 1))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 87) (.leaf 5)) (.link 5 (.leaf 365) (.leaf 361))) (.leaf 1)) (.leaf 1))]]]]],
  .route 52,.route 19],.route 10,.route 10],.route 6,.route 6],.route 27,.route 3,.route 3],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 5 (.leaf 228) (.link 0 (.leaf 92) (.leaf 92))) (.link 4 (.leaf 2) (.leaf 276))) (.leaf 1))],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 228) (.link 0 (.leaf 276) (.link 4 (.leaf 47) (.leaf 276)))) (.leaf 5)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 307) (.leaf 5)) (.link 5 (.leaf 149) (.leaf 322))) (.leaf 1)) (.leaf 1))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 287) (.leaf 5)) (.link 4 (.leaf 316) (.leaf 361))) (.leaf 1)) (.leaf 1))]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 320) (.leaf 330)) (.link 4 (.leaf 202) (.leaf 276))) (.leaf 1)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 7 (.link 4 (.leaf 328) (.leaf 283)) (.leaf 363)) (.leaf 5)) (.leaf 1)) (.leaf 1))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 388) (.leaf 381)) (.leaf 349)) (.leaf 1)) (.leaf 1))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 7 (.link 5 (.leaf 112) (.leaf 27)) (.link 4 (.leaf 1) (.leaf 399))) (.leaf 5)) (.leaf 1)) (.leaf 1))]]]]]]],
  .route 49,.route 19],.route 39,.route 12],.route 32,.route 6],.route 27,.route 3],.route 26,
  .route 26]

theorem pass9x9x6 : verify book 64 [9,9,6] 6 22 plan9x9x6 = true := by decide +kernel

def plan9x9x5 : Plan :=
  .route 0

theorem pass9x9x5 : verify book 64 [9,9,5] 5 23 plan9x9x5 = true := by decide +kernel

def plan9x9x4 : Plan :=
  .route 0

theorem pass9x9x4 : verify book 64 [9,9,4] 4 24 plan9x9x4 = true := by decide +kernel

def plan9x9x3 : Plan :=
  .route 0

theorem pass9x9x3 : verify book 64 [9,9,3] 3 25 plan9x9x3 = true := by decide +kernel

def plan9x9x2 : Plan :=
  .route 0

theorem pass9x9x2 : verify book 64 [9,9,2] 2 26 plan9x9x2 = true := by decide +kernel

def plan9x9x1 : Plan :=
  .route 0

theorem pass9x9x1 : verify book 64 [9,9,1] 1 27 plan9x9x1 = true := by decide +kernel

def plan9x9 : Plan :=
  .fork [plan9x9x9,plan9x9x8,plan9x9x7,plan9x9x6,plan9x9x5,plan9x9x4,plan9x9x3,plan9x9x2,plan9x9x1]

theorem pass9x9 : start book 9 9 plan9x9 = true := by
  refine verify_fork (by decide) ?_
  refine branches_step ?_ ?_
  · exact pass9x9x9
  refine branches_step ?_ ?_
  · exact pass9x9x8
  refine branches_step ?_ ?_
  · exact pass9x9x7
  refine branches_step ?_ ?_
  · exact pass9x9x6
  refine branches_step ?_ ?_
  · exact pass9x9x5
  refine branches_step ?_ ?_
  · exact pass9x9x4
  refine branches_step ?_ ?_
  · exact pass9x9x3
  refine branches_step ?_ ?_
  · exact pass9x9x2
  refine branches_step ?_ ?_
  · exact pass9x9x1
  exact branches_done

#print axioms pass9x9
end
end KiwiLean.S0047.FiniteCore.Prefix.FortySix
