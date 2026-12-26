import KiwiLean.S0047.FinitePrefixBranches
import KiwiLean.S0047.FinitePrefix46Book

namespace KiwiLean.S0047.FiniteCore.Prefix.FortySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan8x8x8x8 : Plan :=
  .fork [.fork [.short,
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 145) (.leaf 9)) (.link 3 (.leaf 9) (.leaf 69))) (.leaf 16)) (.leaf 6))],
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 151) (.leaf 69)) (.leaf 185)) (.leaf 6)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 151) (.leaf 69)) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 6)) (.leaf 6))]],
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 88) (.leaf 80)) (.leaf 185)) (.leaf 16)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 88) (.leaf 73)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 9)) (.leaf 6))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 151) (.leaf 47)) (.link 3 (.leaf 6) (.leaf 67))) (.leaf 6)) (.leaf 6))]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 76) (.leaf 94)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 6)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 88) (.leaf 16)) (.link 4 (.leaf 88) (.leaf 47))) (.leaf 6)) (.leaf 6))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 76) (.leaf 94)) (.link 4 (.leaf 9) (.leaf 92))) (.leaf 6)) (.leaf 6))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 76) (.leaf 6)) (.link 4 (.leaf 101) (.leaf 276))) (.leaf 6)) (.leaf 6))]]]]]],
  .fork [.short,
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 145) (.leaf 9)) (.link 3 (.leaf 9) (.leaf 70))) (.leaf 16)) (.leaf 6))],
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 151) (.leaf 70)) (.leaf 185)) (.leaf 6)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 151) (.leaf 70)) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 6)) (.leaf 6))]],
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 89) (.leaf 80)) (.leaf 185)) (.leaf 16)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 88) (.leaf 74)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 9)) (.leaf 6))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 3 (.leaf 68) (.leaf 6)) (.link 5 (.leaf 151) (.leaf 47))) (.leaf 6)) (.leaf 6))]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 154) (.leaf 66)) (.leaf 185)) (.leaf 6)) (.leaf 6))],
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 154) (.leaf 66)) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 6)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 89) (.leaf 16)) (.link 4 (.leaf 88) (.leaf 47))) (.leaf 6)) (.leaf 6))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 151) (.leaf 92)) (.link 3 (.leaf 4) (.leaf 67))) (.leaf 6)) (.leaf 6))]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 52) (.leaf 32)) (.link 4 (.leaf 88) (.leaf 47))) (.leaf 6)) (.leaf 6))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 55) (.leaf 16)) (.link 4 (.leaf 92) (.leaf 73))) (.leaf 6)) (.leaf 6))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 55) (.leaf 6)) (.link 4 (.leaf 268) (.leaf 276))) (.leaf 6)) (.leaf 6))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 55) (.leaf 6)) (.link 4 (.leaf 73) (.leaf 322))) (.leaf 6)) (.leaf 6))]]]]]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 119) (.leaf 68)) (.leaf 185)) (.leaf 9)) (.leaf 9)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 68) (.leaf 147)) (.link 4 (.leaf 4) (.leaf 32))) (.leaf 9)) (.leaf 9))]],
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 89) (.leaf 81)) (.leaf 185)) (.leaf 16)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 89) (.leaf 74)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 9)) (.leaf 6))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 5 (.leaf 114) (.link 0 (.leaf 151) (.link 3 (.leaf 4) (.leaf 47)))) (.leaf 9)) (.leaf 6))]]],
  .route 14,.route 14,.route 14,.route 14],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 176) (.leaf 16)) (.link 2 (.leaf 4) (.leaf 19))) (.leaf 16)) (.leaf 9)),
  .fork [.unit (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 154) (.leaf 16)) (.link 3 (.leaf 4) (.leaf 252))) (.leaf 16)) (.leaf 9))],
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 68) (.leaf 40)) (.link 3 (.leaf 27) (.leaf 27))) (.leaf 9)) (.leaf 9)),
  .fork [.unit (.link 0 (.link 8 (.link 7 (.link 5 (.leaf 111) (.leaf 47)) (.link 3 (.leaf 9) (.leaf 23))) (.leaf 16)) (.leaf 9))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 114) (.link 4 (.leaf 172) (.leaf 95))) (.leaf 9)) (.leaf 9))]]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.link 5 (.link 0 (.leaf 154) (.leaf 4)) (.leaf 4)) (.leaf 184)) (.leaf 16)) (.leaf 6))],
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 89) (.leaf 32)) (.link 3 (.leaf 27) (.leaf 21))) (.leaf 16)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 8 (.link 4 (.leaf 171) (.leaf 4)) (.link 4 (.leaf 33) (.leaf 47))) (.leaf 9)) (.leaf 6))]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 5 (.leaf 105) (.link 0 (.leaf 154) (.link 3 (.leaf 4) (.leaf 47)))) (.leaf 9)) (.leaf 6))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 132) (.leaf 4)) (.link 4 (.leaf 92) (.leaf 102))) (.leaf 9)) (.leaf 6))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 8 (.link 4 (.leaf 89) (.leaf 276)) (.link 4 (.leaf 9) (.leaf 35))) (.leaf 9)) (.leaf 6))]]]]],
  .route 14,.route 14,.route 14],.route 4,.route 4,.route 4,
  .route 4]

theorem pass8x8x8x8 : verify book 63 [8,8,8,8] 8 14 plan8x8x8x8 = true := by decide +kernel

def plan8x8x8x7 : Plan :=
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 151) (.link 5 (.leaf 151) (.leaf 9))) (.link 4 (.leaf 9) (.leaf 16))) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 145) (.link 3 (.leaf 6) (.leaf 9))) (.leaf 185)) (.leaf 9)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 151) (.leaf 9)) (.link 3 (.leaf 9) (.link 0 (.leaf 9) (.leaf 27)))) (.leaf 6)) (.leaf 1))]],
  .fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 156) (.link 0 (.link 3 (.leaf 9) (.leaf 9)) (.leaf 185))) (.leaf 6)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 156) (.link 0 (.link 3 (.leaf 9) (.leaf 9)) (.link 3 (.leaf 9) (.leaf 27)))) (.leaf 6)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 151) (.link 4 (.leaf 47) (.leaf 147))) (.leaf 6)) (.leaf 6)) (.leaf 1))]]],
  .fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 181) (.link 6 (.leaf 118) (.leaf 185))) (.leaf 6)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 182) (.link 6 (.leaf 118) (.leaf 185))) (.leaf 6)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 170) (.link 4 (.leaf 27) (.leaf 147))) (.leaf 6)) (.leaf 6)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 156) (.link 3 (.leaf 9) (.leaf 47))) (.link 3 (.leaf 6) (.leaf 9))) (.leaf 6)) (.leaf 1))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 145) (.leaf 69)) (.link 4 (.leaf 9) (.leaf 92))) (.leaf 6)) (.leaf 1))]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 113) (.link 0 (.leaf 158) (.link 3 (.leaf 27) (.leaf 27)))) (.leaf 6)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 183) (.link 6 (.leaf 118) (.leaf 185))) (.leaf 6)) (.leaf 1))]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 183) (.link 6 (.leaf 118) (.link 3 (.leaf 9) (.leaf 27)))) (.leaf 6)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.link 5 (.leaf 113) (.leaf 9)) (.link 4 (.leaf 92) (.leaf 101))) (.leaf 16)) (.leaf 1))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 268) (.leaf 6)) (.link 4 (.leaf 264) (.leaf 276))) (.leaf 6)) (.leaf 1))]]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 113) (.link 0 (.leaf 88) (.link 3 (.leaf 47) (.leaf 47)))) (.leaf 6)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 170) (.leaf 92)) (.link 3 (.leaf 6) (.leaf 69))) (.leaf 6)) (.leaf 1))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 76) (.leaf 6)) (.link 4 (.leaf 103) (.leaf 276))) (.leaf 6)) (.leaf 6))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 265) (.leaf 322)) (.link 4 (.leaf 6) (.leaf 80))) (.leaf 6)) (.leaf 1))]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 76) (.leaf 361)) (.link 4 (.leaf 6) (.leaf 80))) (.leaf 6)) (.leaf 1))]]]]]]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.leaf 114) (.link 7 (.leaf 185) (.link 6 (.leaf 16) (.link 3 (.leaf 9) (.leaf 9))))) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 190) (.leaf 9)) (.link 3 (.leaf 9) (.leaf 74))) (.leaf 9)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 77) (.link 3 (.leaf 9) (.leaf 9))) (.link 3 (.leaf 9) (.leaf 47))) (.leaf 9)) (.leaf 1))]]],
  .fork [.route 15,.route 15,.route 15,.route 15],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 142) (.link 0 (.leaf 170) (.leaf 185))) (.leaf 6)) (.leaf 1))],
  .route 15,.route 15,.route 15],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.link 5 (.leaf 154) (.leaf 27)) (.link 3 (.leaf 6) (.leaf 27))) (.leaf 6)) (.leaf 6)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 52) (.link 0 (.leaf 158) (.link 3 (.leaf 27) (.leaf 47)))) (.leaf 6)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 7 (.link 3 (.leaf 44) (.leaf 6)) (.leaf 178)) (.leaf 92)) (.leaf 6)) (.leaf 1))]]],
  .route 15,.route 15],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 64) (.link 0 (.leaf 92) (.link 4 (.leaf 47) (.leaf 94)))) (.leaf 6)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 55) (.leaf 32)) (.link 4 (.leaf 66) (.leaf 276))) (.leaf 6)) (.leaf 1))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 6 (.leaf 338) (.link 3 (.leaf 4) (.leaf 73))) (.leaf 330)) (.leaf 6)) (.leaf 1))]]]]],
  .route 15],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 5 (.leaf 390) (.leaf 118)) (.leaf 392)) (.leaf 6)) (.leaf 1))]]]]]]]]],
  .fork [.fork [.unit (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 171) (.leaf 4)) (.leaf 185)) (.leaf 216)) (.leaf 16)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 193) (.leaf 37)) (.leaf 185)) (.leaf 9)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 193) (.leaf 37)) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 9)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 173) (.leaf 47)) (.link 3 (.leaf 9) (.leaf 23))) (.leaf 9)) (.leaf 1))]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 174) (.leaf 47)) (.link 3 (.leaf 9) (.leaf 23))) (.leaf 9)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.link 5 (.leaf 114) (.leaf 9)) (.link 4 (.leaf 92) (.leaf 102))) (.leaf 16)) (.leaf 1))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 89) (.leaf 9)) (.link 4 (.leaf 4) (.link 0 (.leaf 9) (.leaf 276)))) (.leaf 9)) (.leaf 1))]]]]],
  .route 5,.route 5,.route 5,.route 5],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.link 5 (.leaf 154) (.leaf 33)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 32)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 173) (.leaf 47)) (.link 3 (.leaf 4) (.leaf 20))) (.leaf 27)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 142) (.leaf 178)) (.leaf 92)) (.leaf 35)) (.leaf 1))]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.link 0 (.leaf 28) (.leaf 47)) (.leaf 4)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 9)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 139) (.link 3 (.leaf 4) (.leaf 47))) (.leaf 47)) (.leaf 123)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 7 (.link 5 (.leaf 105) (.leaf 37)) (.link 4 (.leaf 27) (.leaf 92))) (.leaf 16)) (.leaf 1))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 263) (.leaf 276)) (.link 4 (.leaf 16) (.leaf 25))) (.leaf 9)) (.leaf 1))]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.link 0 (.leaf 28) (.leaf 47)) (.leaf 4)) (.link 4 (.leaf 9) (.leaf 92))) (.leaf 9)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 28) (.leaf 27)) (.link 4 (.leaf 4) (.link 0 (.leaf 9) (.leaf 276)))) (.leaf 9)) (.leaf 1))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 77) (.leaf 4)) (.link 4 (.leaf 266) (.leaf 322))) (.leaf 9)) (.leaf 1))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 318) (.leaf 363)) (.leaf 351)) (.leaf 9)) (.leaf 1))]]]]]]],
  .route 5,.route 5,.route 5],.route 4,.route 4,
  .route 4]

theorem pass8x8x8x7 : verify book 63 [8,8,8,7] 7 15 plan8x8x8x7 = true := by decide +kernel

def plan8x8x8x6 : Plan :=
  .fork [.fork [.fork [.route 16,.route 16,.route 16,.route 16],
  .fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 255) (.link 6 (.leaf 185) (.leaf 184))) (.leaf 6)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.link 5 (.leaf 120) (.leaf 27)) (.leaf 185)) (.leaf 9)) (.leaf 6)) (.leaf 1))],
  .route 16,.route 16,.route 16],.route 6,.route 6,.route 6,.route 6],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 142) (.link 5 (.leaf 176) (.link 3 (.leaf 1) (.leaf 27)))) (.leaf 16)) (.leaf 1))],
  .route 8,.route 8,.route 8,.route 8],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 190) (.leaf 57)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 1)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.leaf 154) (.link 6 (.leaf 47) (.leaf 184))) (.leaf 6)) (.leaf 1)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.link 4 (.leaf 82) (.leaf 4)) (.leaf 185)) (.leaf 92)) (.leaf 6)) (.leaf 1))]]],
  .route 8,.route 8,.route 8],.route 6,.route 6,.route 6],.route 3,.route 3,.route 3,
  .route 3]

theorem pass8x8x8x6 : verify book 63 [8,8,8,6] 6 16 plan8x8x8x6 = true := by decide +kernel

def plan8x8x8x5 : Plan :=
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 103) (.leaf 173)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 1)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 103) (.leaf 16)) (.link 5 (.leaf 173) (.leaf 47))) (.leaf 1)) (.leaf 1))]],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 190) (.leaf 246)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 1)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 103) (.leaf 16)) (.link 5 (.leaf 174) (.leaf 47))) (.leaf 1)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 103) (.leaf 173)) (.link 4 (.leaf 9) (.leaf 92))) (.leaf 1)) (.leaf 1))]]],
  .route 16,.route 16,.route 16],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 170) (.leaf 32)) (.link 3 (.leaf 27) (.leaf 27))) (.leaf 209)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 103) (.leaf 175)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 1)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 103) (.leaf 16)) (.link 5 (.leaf 175) (.leaf 47))) (.leaf 1)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.link 0 (.leaf 257) (.leaf 92)) (.leaf 1)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 6)) (.leaf 1))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.link 5 (.leaf 103) (.leaf 260)) (.link 4 (.leaf 6) (.leaf 276))) (.leaf 16)) (.leaf 1))]]]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 175) (.leaf 47)) (.link 4 (.leaf 32) (.leaf 246))) (.leaf 1)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 8 (.link 4 (.leaf 241) (.leaf 92)) (.leaf 1)) (.link 3 (.leaf 27) (.leaf 27))) (.leaf 6)) (.leaf 1))]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 103) (.leaf 175)) (.link 4 (.leaf 9) (.leaf 92))) (.leaf 1)) (.leaf 1))],
  .rank],.rank],.route 16,.route 16],.route 6,.route 6,.route 6],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.link 5 (.leaf 152) (.link 3 (.leaf 4) (.leaf 27))) (.link 4 (.leaf 1) (.leaf 32))) (.leaf 32)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 106) (.link 6 (.leaf 32) (.link 3 (.leaf 47) (.leaf 47)))) (.leaf 220)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.link 0 (.leaf 154) (.leaf 92)) (.leaf 1)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 1)) (.leaf 1))]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 172) (.leaf 1)) (.link 5 (.leaf 173) (.leaf 47))) (.leaf 1)) (.leaf 1))],
  .rank],.rank],.route 8,.route 8,.route 8],.route 47,.route 6,.route 6],.route 3,.route 3,
  .route 3]

theorem pass8x8x8x5 : verify book 63 [8,8,8,5] 5 17 plan8x8x8x5 = true := by decide +kernel

def plan8x8x8x4 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 152) (.leaf 32)) (.link 4 (.leaf 213) (.leaf 47))) (.leaf 27)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 238) (.leaf 1)) (.link 4 (.leaf 27) (.leaf 92))) (.leaf 27)) (.leaf 32))]],
  .fork [.unit (.link 0 (.link 9 (.leaf 106) (.link 6 (.leaf 212) (.link 0 (.leaf 47) (.link 3 (.leaf 47) (.leaf 47))))) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 152) (.leaf 92)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 212)) (.leaf 1))],
  .rank],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.link 4 (.leaf 103) (.leaf 92)) (.link 5 (.leaf 211) (.leaf 109))) (.leaf 16)) (.leaf 1)),
  .rank],.rank],.rank],.route 48,.route 16,.route 16],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 5 (.leaf 152) (.leaf 92)) (.link 4 (.leaf 209) (.leaf 92))) (.leaf 6)) (.leaf 1)),
  .rank],.rank,.rank],.rank,.rank],.route 48,.route 16],.route 6,.route 6],.route 30,.route 3,
  .route 3]

theorem pass8x8x8x4 : verify book 63 [8,8,8,4] 4 18 plan8x8x8x4 = true := by decide +kernel

def plan8x8x8x3 : Plan :=
  .rank

theorem pass8x8x8x3 : verify book 63 [8,8,8,3] 3 19 plan8x8x8x3 = true := by decide +kernel

def plan8x8x8x2 : Plan :=
  .rank

theorem pass8x8x8x2 : verify book 63 [8,8,8,2] 2 20 plan8x8x8x2 = true := by decide +kernel

def plan8x8x8x1 : Plan :=
  .rank

theorem pass8x8x8x1 : verify book 63 [8,8,8,1] 1 21 plan8x8x8x1 = true := by decide +kernel

def plan8x8x8 : Plan :=
  .fork [plan8x8x8x8,plan8x8x8x7,plan8x8x8x6,plan8x8x8x5,plan8x8x8x4,plan8x8x8x3,plan8x8x8x2,plan8x8x8x1]

theorem pass8x8x8 : verify book 64 [8,8,8] 8 22 plan8x8x8 = true := by
  refine verify_fork (by decide) ?_
  refine branches_step ?_ ?_
  · exact pass8x8x8x8
  refine branches_step ?_ ?_
  · exact pass8x8x8x7
  refine branches_step ?_ ?_
  · exact pass8x8x8x6
  refine branches_step ?_ ?_
  · exact pass8x8x8x5
  refine branches_step ?_ ?_
  · exact pass8x8x8x4
  refine branches_step ?_ ?_
  · exact pass8x8x8x3
  refine branches_step ?_ ?_
  · exact pass8x8x8x2
  refine branches_step ?_ ?_
  · exact pass8x8x8x1
  exact branches_done

def plan8x8x7x7 : Plan :=
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 24) (.leaf 151)) (.leaf 9)) (.leaf 185)) (.leaf 9)),
  .fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 116) (.link 4 (.leaf 145) (.leaf 9))) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 9))]],
  .fork [.unit (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 45) (.leaf 151)) (.leaf 185)) (.leaf 9)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 45) (.leaf 151)) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 9)) (.leaf 6))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 8 (.link 4 (.leaf 36) (.leaf 9)) (.link 4 (.leaf 145) (.leaf 47))) (.leaf 9)) (.leaf 6))]]],
  .fork [.unit (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 62) (.leaf 16)) (.leaf 178)) (.link 3 (.leaf 6) (.leaf 9))) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 145) (.leaf 46)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 6)) (.leaf 6))],
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 145) (.leaf 96)) (.link 4 (.leaf 9) (.leaf 32))) (.leaf 6)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 133) (.leaf 147)) (.link 4 (.leaf 9) (.leaf 16))) (.leaf 6)) (.leaf 6))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 3 (.leaf 22) (.leaf 9)) (.link 5 (.leaf 151) (.leaf 92))) (.leaf 6)) (.leaf 6))]]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 91) (.leaf 80)) (.leaf 185)) (.leaf 16)) (.leaf 6))],
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 88) (.leaf 75)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 9)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 0 (.link 5 (.leaf 113) (.link 0 (.leaf 138) (.leaf 178))) (.leaf 9)) (.leaf 6))]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 133) (.leaf 147)) (.link 4 (.leaf 6) (.leaf 32))) (.leaf 6)) (.leaf 6))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 158) (.link 4 (.leaf 143) (.leaf 147))) (.leaf 6)) (.leaf 6))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 36) (.leaf 9)) (.link 4 (.leaf 268) (.leaf 276))) (.leaf 6)) (.leaf 6))]]]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 76) (.leaf 96)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 6)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 133) (.leaf 94)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 6)) (.leaf 6))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 143) (.leaf 118)) (.leaf 185)) (.leaf 6)) (.leaf 6))]]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 138) (.leaf 80)) (.link 3 (.leaf 9) (.leaf 47))) (.leaf 6)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 143) (.leaf 118)) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 6)) (.leaf 6))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 56) (.leaf 6)) (.link 4 (.leaf 268) (.leaf 276))) (.leaf 6)) (.leaf 6))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 350) (.link 5 (.leaf 147) (.leaf 330))) (.leaf 6)) (.leaf 6))]]]]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 153) (.leaf 47)) (.link 3 (.leaf 6) (.leaf 67))) (.leaf 6)) (.leaf 6))],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 79) (.leaf 6)) (.link 4 (.leaf 101) (.leaf 276))) (.leaf 6)) (.leaf 6))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 325) (.leaf 322)) (.leaf 342)) (.leaf 6)) (.leaf 6))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 366) (.leaf 361)) (.leaf 118)) (.leaf 6)) (.leaf 6))]]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.leaf 347) (.link 5 (.leaf 118) (.leaf 381))) (.leaf 6)) (.leaf 6))]]]]]]]]],
  .fork [.fork [.unit (.link 0 (.leaf 8) (.link 8 (.link 6 (.leaf 179) (.leaf 9)) (.link 5 (.leaf 9) (.leaf 178)))),
  .fork [.unit (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 145) (.leaf 27)) (.leaf 185)) (.leaf 9)) (.leaf 7))],
  .fork [.unit (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 145) (.leaf 27)) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 9)) (.leaf 7)),
  .fork [.unit (.link 0 (.link 7 (.link 5 (.leaf 151) (.leaf 47)) (.link 6 (.leaf 16) (.link 3 (.leaf 9) (.leaf 9)))) (.leaf 7))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 7 (.link 5 (.leaf 151) (.leaf 9)) (.link 6 (.leaf 92) (.link 3 (.leaf 9) (.leaf 9)))) (.leaf 7))]]]],
  .fork [.route 17,.fork [.route 17],.fork [.route 17,.route 17],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 5 (.leaf 116) (.link 0 (.leaf 151) (.link 3 (.leaf 4) (.leaf 47)))) (.leaf 9)) (.leaf 6))],
  .route 17],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 8 (.link 5 (.link 4 (.leaf 36) (.leaf 4)) (.leaf 276)) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 9)) (.leaf 6))]]]]],
  .route 7,.route 7,.route 7,.route 7],
  .fork [.fork [.fork [.unit (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 171) (.leaf 4)) (.leaf 178)) (.leaf 27)) (.leaf 7))],
  .route 9,.route 9,.route 9,.route 9],.fork [.fork [.route 17,.route 17,.route 17],.route 9,.route 9,.route 9],
  .route 7,.route 7,.route 7],
  .fork [.fork [.fork [.unit (.link 0 (.link 7 (.link 7 (.link 5 (.leaf 154) (.leaf 32)) (.leaf 4)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 7)),
  .fork [.unit (.link 0 (.link 7 (.link 7 (.link 4 (.leaf 28) (.leaf 47)) (.leaf 27)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 7))],
  .fork [.unit (.link 0 (.link 7 (.leaf 198) (.link 6 (.leaf 4) (.link 0 (.leaf 4) (.leaf 184)))) (.leaf 7)),
  .fork [.unit (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 28) (.leaf 92)) (.leaf 178)) (.leaf 27)) (.leaf 7))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 7 (.link 7 (.leaf 298) (.link 4 (.leaf 16) (.leaf 282))) (.leaf 276)) (.leaf 7))]]]],
  .route 9,.route 9,.route 9],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 198) (.link 3 (.leaf 4) (.link 0 (.leaf 4) (.leaf 47)))) (.leaf 7)) (.leaf 6)),
  .fork [.unit (.link 0 (.link 0 (.leaf 8) (.link 5 (.link 0 (.leaf 154) (.link 3 (.leaf 4) (.leaf 47))) (.leaf 109))) (.leaf 6))],
  .rank],.route 17,.route 17],.route 9,.route 9],.route 7,.route 7],.route 4,.route 4,
  .route 4]

theorem pass8x8x7x7 : verify book 63 [8,8,7,7] 7 16 plan8x8x7x7 = true := by decide +kernel

def plan8x8x7x6 : Plan :=
  .fork [.fork [.fork [.route 18,.fork [.route 18],.fork [.route 18,.route 18],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 3 (.leaf 24) (.leaf 9)) (.link 5 (.leaf 174) (.leaf 47))) (.leaf 9)) (.leaf 1))],
  .route 18],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.link 0 (.leaf 34) (.leaf 9)) (.leaf 9)) (.link 4 (.leaf 9) (.leaf 276))) (.leaf 9)) (.leaf 1))]]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 87) (.link 6 (.leaf 185) (.leaf 184))) (.leaf 6)) (.leaf 1))],
  .route 10,.route 10,.route 10,.route 10],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 7 (.link 3 (.leaf 45) (.leaf 27)) (.link 3 (.leaf 6) (.leaf 27))) (.leaf 32)) (.leaf 6)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 181) (.link 3 (.leaf 27) (.leaf 47))) (.leaf 14)) (.leaf 6)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 7 (.link 3 (.leaf 45) (.leaf 6)) (.leaf 178)) (.leaf 92)) (.leaf 6)) (.leaf 1))]]],
  .route 10,.route 10,.route 10],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 198) (.link 3 (.leaf 13) (.leaf 27))) (.leaf 6)) (.leaf 6)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 143) (.link 3 (.leaf 6) (.leaf 27))) (.link 3 (.leaf 6) (.leaf 27))) (.leaf 6)) (.leaf 1))]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 113) (.link 0 (.leaf 92) (.link 3 (.leaf 46) (.leaf 47)))) (.leaf 6)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 56) (.leaf 32)) (.link 4 (.leaf 66) (.leaf 276))) (.leaf 6)) (.leaf 1))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 51) (.leaf 6)) (.link 4 (.leaf 311) (.leaf 322))) (.leaf 6)) (.leaf 1))]]]]],
  .route 10,.route 10],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 18) (.leaf 92)) (.link 4 (.leaf 66) (.leaf 276))) (.leaf 6)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 133) (.leaf 322)) (.link 4 (.leaf 6) (.leaf 80))) (.leaf 6)) (.leaf 1))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 6 (.leaf 336) (.leaf 372)) (.leaf 363)) (.leaf 6)) (.leaf 1))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 5 (.leaf 391) (.leaf 118)) (.leaf 392)) (.leaf 6)) (.leaf 1))]]]]]]],
  .route 10],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 88) (.link 4 (.leaf 309) (.leaf 404))) (.leaf 6)) (.leaf 1))]]]]]]]]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.link 5 (.leaf 51) (.leaf 154)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 16)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 171) (.link 5 (.leaf 47) (.leaf 178))) (.leaf 10)) (.leaf 1))]],
  .fork [.route 18,.route 18,.route 18],
  .fork [.fork [.unit (.link 0 (.link 9 (.leaf 8) (.link 8 (.link 5 (.leaf 27) (.leaf 59)) (.link 4 (.leaf 27) (.leaf 147)))) (.leaf 1))],
  .route 18,.route 18],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.link 0 (.leaf 30) (.leaf 47)) (.leaf 4)) (.link 4 (.leaf 9) (.leaf 92))) (.leaf 9)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 91) (.leaf 9)) (.link 4 (.leaf 4) (.link 0 (.leaf 9) (.leaf 276)))) (.leaf 9)) (.leaf 1))]]],
  .route 18],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 333) (.link 5 (.leaf 337) (.leaf 361))) (.leaf 7)) (.leaf 1))]]]]]]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.link 5 (.leaf 112) (.leaf 4)) (.link 3 (.leaf 27) (.leaf 27))) (.leaf 27)) (.leaf 6)) (.leaf 1)),
  .route 17,.route 17,.route 17],.route 10,.route 10,.route 10],.route 7,.route 7,.route 7],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.leaf 8) (.link 0 (.link 4 (.leaf 27) (.leaf 32)) (.link 4 (.leaf 4) (.link 0 (.leaf 32) (.leaf 47))))) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 133) (.leaf 32)) (.link 3 (.leaf 4) (.link 0 (.leaf 4) (.leaf 47)))) (.leaf 16)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 142) (.link 3 (.leaf 27) (.leaf 27))) (.leaf 92)) (.leaf 10)) (.leaf 1))]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.link 5 (.leaf 153) (.leaf 33)) (.link 4 (.leaf 16) (.leaf 47))) (.leaf 16)) (.leaf 1))],
  .rank],.rank],.route 9,.route 9,.route 9],.route 5,.route 5,.route 5],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 144) (.link 4 (.leaf 172) (.leaf 47))) (.leaf 40)) (.leaf 1)),
  .rank],.rank,.rank],.rank,.rank],.route 9,.route 9],.route 5,.route 5],.route 4,
  .route 4]

theorem pass8x8x7x6 : verify book 63 [8,8,7,6] 6 17 plan8x8x7x6 = true := by decide +kernel

def plan8x8x7x5 : Plan :=
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 173) (.leaf 27)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 205)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 173) (.leaf 47)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 205)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 9 (.link 6 (.leaf 181) (.leaf 92)) (.leaf 185)) (.leaf 205)) (.leaf 1))]]],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 174) (.leaf 27)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 205)) (.leaf 1)),
  .route 18,.route 18,.route 18],.route 16,.route 16,.route 16],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.link 5 (.leaf 112) (.leaf 1)) (.link 3 (.leaf 27) (.leaf 47))) (.leaf 27)) (.leaf 6)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 116) (.link 0 (.leaf 90) (.link 3 (.leaf 47) (.leaf 47)))) (.leaf 6)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 8 (.link 4 (.leaf 53) (.leaf 92)) (.leaf 1)) (.link 3 (.leaf 27) (.leaf 27))) (.leaf 6)) (.leaf 1))]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 115) (.link 0 (.leaf 92) (.link 3 (.leaf 46) (.leaf 47)))) (.leaf 6)) (.leaf 1))],
  .rank],.rank],.route 10,.route 10,.route 10],.route 6,.route 6,.route 6],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 107) (.link 6 (.leaf 32) (.link 3 (.leaf 47) (.leaf 47)))) (.leaf 220)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.leaf 8) (.link 0 (.link 4 (.leaf 27) (.leaf 32)) (.link 4 (.leaf 1) (.link 0 (.leaf 27) (.leaf 92))))) (.leaf 1))]],
  .fork [.unit (.link 0 (.link 9 (.leaf 106) (.link 6 (.leaf 10) (.link 0 (.leaf 47) (.link 3 (.leaf 47) (.leaf 47))))) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.leaf 203) (.link 6 (.link 0 (.leaf 142) (.link 3 (.leaf 27) (.leaf 47))) (.leaf 92))) (.leaf 1))],
  .rank],
  .fork [.fork [.unit (.link 0 (.link 9 (.leaf 8) (.link 8 (.leaf 185) (.link 6 (.leaf 92) (.link 4 (.leaf 1) (.leaf 92))))) (.leaf 1)),
  .rank],.rank],.rank],.route 8,.route 8,.route 8],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 144) (.leaf 4)) (.link 5 (.leaf 152) (.leaf 92))) (.leaf 6)) (.leaf 1)),
  .rank],.rank,.rank],.route 17,.route 17],.route 8,.route 8],.route 6,.route 6],.route 3,.route 3,
  .route 3]

theorem pass8x8x7x5 : verify book 63 [8,8,7,5] 5 18 plan8x8x7x5 = true := by decide +kernel

def plan8x8x7x4 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.leaf 107) (.link 6 (.leaf 212) (.link 0 (.leaf 47) (.link 3 (.leaf 47) (.leaf 47))))) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 152) (.leaf 143)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 1)) (.leaf 1))],
  .rank],.route 49,.route 49,.route 49],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 152) (.leaf 143)) (.link 4 (.leaf 9) (.leaf 92))) (.leaf 1)) (.leaf 1)),
  .rank],.rank,.rank],.route 18,.route 18],.route 16,.route 16],.route 32,.route 6,.route 6],.rank,.route 3,
  .route 3]

theorem pass8x8x7x4 : verify book 63 [8,8,7,4] 4 19 plan8x8x7x4 = true := by decide +kernel

def plan8x8x7x3 : Plan :=
  .route 26

theorem pass8x8x7x3 : verify book 63 [8,8,7,3] 3 20 plan8x8x7x3 = true := by decide +kernel

def plan8x8x7x2 : Plan :=
  .route 26

theorem pass8x8x7x2 : verify book 63 [8,8,7,2] 2 21 plan8x8x7x2 = true := by decide +kernel

def plan8x8x7x1 : Plan :=
  .route 26

theorem pass8x8x7x1 : verify book 63 [8,8,7,1] 1 22 plan8x8x7x1 = true := by decide +kernel

def plan8x8x7 : Plan :=
  .fork [plan8x8x7x7,plan8x8x7x6,plan8x8x7x5,plan8x8x7x4,plan8x8x7x3,plan8x8x7x2,plan8x8x7x1]

theorem pass8x8x7 : verify book 64 [8,8,7] 7 23 plan8x8x7 = true := by
  refine verify_fork (by decide) ?_
  refine branches_step ?_ ?_
  · exact pass8x8x7x7
  refine branches_step ?_ ?_
  · exact pass8x8x7x6
  refine branches_step ?_ ?_
  · exact pass8x8x7x5
  refine branches_step ?_ ?_
  · exact pass8x8x7x4
  refine branches_step ?_ ?_
  · exact pass8x8x7x3
  refine branches_step ?_ ?_
  · exact pass8x8x7x2
  refine branches_step ?_ ?_
  · exact pass8x8x7x1
  exact branches_done

def plan8x8x6 : Plan :=
  .fork [.fork [.fork [.fork [.route 19,.fork [.route 19],.route 12,.route 12,.route 12,.route 12],
  .fork [.fork [.route 19,.route 19],
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 158) (.leaf 32)) (.link 3 (.leaf 27) (.leaf 27))) (.leaf 9)) (.leaf 5)),
  .route 19,.route 19],.route 12,.route 12,.route 12],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.link 6 (.leaf 170) (.leaf 27)) (.link 3 (.leaf 6) (.leaf 27))) (.leaf 32)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 9 (.leaf 156) (.link 6 (.leaf 175) (.link 3 (.leaf 27) (.leaf 27)))) (.leaf 5))],
  .route 19,.route 19],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 198) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 6)) (.leaf 6)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 182) (.link 4 (.leaf 92) (.leaf 101))) (.leaf 32)) (.leaf 5))]],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.link 5 (.leaf 113) (.leaf 47)) (.leaf 92)) (.link 4 (.leaf 9) (.leaf 16))) (.leaf 5))],
  .rank],.route 19],.route 12,.route 12],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 198) (.leaf 47)) (.leaf 122)) (.leaf 6)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 113) (.link 0 (.leaf 92) (.link 3 (.leaf 27) (.leaf 47)))) (.leaf 6)) (.leaf 5))],
  .rank],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 6 (.leaf 158) (.leaf 101)) (.link 5 (.leaf 109) (.leaf 92))) (.leaf 5)),
  .rank],.rank],.route 19],.rank,.route 12],.rank,.rank],.fork [.fork [.fork [.route 19,.route 19,.route 19],
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 159) (.leaf 32)) (.link 3 (.leaf 27) (.leaf 27))) (.leaf 9)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 132) (.leaf 47)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 9)) (.leaf 5))],
  .route 19,.route 19],.route 12,.route 12,.route 12],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.leaf 157) (.link 6 (.leaf 175) (.link 3 (.leaf 27) (.leaf 27)))) (.leaf 5))],
  .route 17,.route 17,.route 17],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 198) (.link 3 (.leaf 4) (.leaf 47))) (.leaf 9)) (.leaf 6)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 114) (.link 0 (.leaf 92) (.link 3 (.leaf 27) (.leaf 47)))) (.leaf 6)) (.leaf 5))],
  .rank],.route 17,.route 17],.route 12,.route 12],.route 7,.route 7,.route 7],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 199) (.link 3 (.leaf 25) (.leaf 27))) (.leaf 32)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 0 (.link 5 (.link 0 (.leaf 154) (.leaf 154)) (.leaf 109)) (.leaf 32)) (.leaf 5))]],
  .fork [.unit (.link 0 (.link 9 (.link 7 (.leaf 199) (.link 3 (.leaf 21) (.leaf 47))) (.leaf 16)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 142) (.leaf 92)) (.link 3 (.leaf 4) (.leaf 47))) (.leaf 27)) (.leaf 5))],
  .rank],.route 19,.route 19],.route 9,.route 9,.route 9],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 4 (.leaf 48) (.leaf 47)) (.link 5 (.leaf 4) (.link 0 (.leaf 109) (.leaf 92)))) (.leaf 5)),
  .rank],.rank,.rank],.route 17,.route 17],.route 9,.route 9],.route 7,.route 7],.route 31,.route 4,.route 4],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 5 (.link 0 (.leaf 112) (.leaf 96)) (.leaf 32)) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 1)),
  .route 19,.route 19,.route 19],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 6 (.leaf 174) (.link 3 (.leaf 27) (.leaf 27))) (.link 5 (.leaf 3) (.leaf 59))) (.leaf 1))],
  .route 18,.route 18,.route 18],.route 12,.route 12,.route 12],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.leaf 199) (.link 3 (.leaf 6) (.link 0 (.leaf 27) (.leaf 27)))) (.leaf 5)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 91) (.leaf 143)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 6)) (.leaf 1))]],
  .fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 53) (.link 0 (.leaf 138) (.link 3 (.leaf 47) (.leaf 47)))) (.leaf 6)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 156) (.link 6 (.leaf 92) (.link 3 (.leaf 27) (.leaf 47)))) (.leaf 5)) (.leaf 1))],
  .rank],.route 19,.route 19],.route 10,.route 10,.route 10],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 134) (.leaf 144)) (.link 4 (.leaf 6) (.leaf 92))) (.leaf 6)) (.leaf 1)),
  .rank],.rank,.rank],.rank,.route 19],.route 10,.route 10],.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.leaf 107) (.link 6 (.leaf 10) (.link 0 (.leaf 47) (.link 3 (.leaf 47) (.leaf 47))))) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 7 (.leaf 154) (.link 4 (.leaf 32) (.leaf 47))) (.leaf 92)) (.leaf 5)) (.leaf 1))],
  .rank],.route 50,.route 19,.route 19],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 7 (.link 5 (.leaf 153) (.leaf 47)) (.leaf 92)) (.link 4 (.leaf 4) (.leaf 224))) (.leaf 1)),
  .rank],.rank,.rank],.route 18,.route 18],.route 12,.route 12],.route 33,.route 7,.route 7],.rank,.route 31,
  .route 4],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 134) (.leaf 47)) (.link 5 (.leaf 135) (.leaf 59))) (.leaf 1)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 134) (.leaf 27)) (.link 5 (.leaf 135) (.leaf 109))) (.leaf 1)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.leaf 146) (.leaf 150)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 1)) (.leaf 1)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 146) (.leaf 16)) (.link 5 (.leaf 150) (.leaf 47))) (.leaf 1)) (.leaf 1)),
  .rank],.rank,.rank],.route 19,.route 19],.route 39,.route 12,.route 12],.rank,.route 6,.route 6],.route 27,
  .route 3,.route 3],.rank,.route 26,
  .route 26]

theorem pass8x8x6 : verify book 64 [8,8,6] 6 24 plan8x8x6 = true := by decide +kernel

def plan8x8x5 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 5 (.link 0 (.leaf 112) (.leaf 32)) (.leaf 27)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 5)),
  .fork [.unit (.link 0 (.link 9 (.leaf 141) (.link 6 (.leaf 193) (.link 3 (.leaf 27) (.leaf 27)))) (.leaf 5))],
  .route 19,.route 19,.route 19],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 198) (.link 4 (.leaf 79) (.leaf 27))) (.leaf 9)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 0 (.link 5 (.link 0 (.leaf 153) (.leaf 32)) (.leaf 27)) (.link 4 (.leaf 9) (.leaf 32))) (.leaf 5))]],
  .fork [.unit (.link 0 (.link 9 (.link 7 (.link 3 (.leaf 22) (.leaf 47)) (.leaf 199)) (.leaf 16)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 9 (.link 7 (.link 5 (.leaf 116) (.leaf 47)) (.leaf 92)) (.link 4 (.leaf 9) (.leaf 16))) (.leaf 5))],
  .rank],.route 19,.route 19],.route 12,.route 12,.route 12],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 4 (.leaf 135) (.leaf 47)) (.link 5 (.leaf 27) (.leaf 59))) (.leaf 6)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 116) (.link 0 (.leaf 92) (.link 3 (.leaf 27) (.leaf 47)))) (.leaf 6)) (.leaf 5))],
  .rank],.route 52,.route 19,.route 19],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 133) (.leaf 92)) (.link 4 (.leaf 9) (.leaf 92))) (.leaf 6)) (.leaf 5)),
  .rank],.rank,.rank],.route 52,.route 19],.route 12,.route 12],.route 36,.route 36,.route 36],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.leaf 138) (.link 7 (.leaf 199) (.link 3 (.leaf 4) (.leaf 47)))) (.leaf 5)),
  .fork [.unit (.link 0 (.link 9 (.leaf 141) (.link 6 (.link 5 (.leaf 154) (.leaf 47)) (.leaf 92))) (.leaf 5))],
  .fork [.unit (.link 0 (.link 9 (.leaf 116) (.link 7 (.link 5 (.leaf 154) (.leaf 92)) (.leaf 92))) (.leaf 5)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 9 (.leaf 142) (.link 7 (.link 5 (.leaf 153) (.leaf 47)) (.leaf 92))) (.leaf 5)),
  .rank],.rank,.rank],.route 19,.route 19],.route 41,.route 12,.route 12],.rank,.route 7,.route 7],.rank,
  .route 31,.route 4],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 141) (.link 6 (.leaf 92) (.link 3 (.leaf 47) (.leaf 47)))) (.leaf 5)) (.leaf 1))],
  .fork [.unit (.link 0 (.link 9 (.link 9 (.link 5 (.leaf 135) (.leaf 109)) (.link 4 (.leaf 27) (.leaf 92))) (.leaf 5)) (.leaf 1)),
  .rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 6 (.leaf 56) (.link 4 (.leaf 1) (.leaf 92))) (.link 5 (.leaf 109) (.leaf 92))) (.leaf 5)),
  .rank,.rank],.rank,.rank],.route 19,.route 19],.rank,.route 12,.route 12],.rank,.route 36,.route 36],.rank,
  .rank,.route 31],.rank,.rank,
  .route 26]

theorem pass8x8x5 : verify book 64 [8,8,5] 5 25 plan8x8x5 = true := by decide +kernel

def plan8x8x4 : Plan :=
  .route 0

theorem pass8x8x4 : verify book 64 [8,8,4] 4 26 plan8x8x4 = true := by decide +kernel

def plan8x8x3 : Plan :=
  .route 0

theorem pass8x8x3 : verify book 64 [8,8,3] 3 27 plan8x8x3 = true := by decide +kernel

def plan8x8x2 : Plan :=
  .route 0

theorem pass8x8x2 : verify book 64 [8,8,2] 2 28 plan8x8x2 = true := by decide +kernel

def plan8x8x1 : Plan :=
  .route 0

theorem pass8x8x1 : verify book 64 [8,8,1] 1 29 plan8x8x1 = true := by decide +kernel

def plan8x8 : Plan :=
  .fork [plan8x8x8,plan8x8x7,plan8x8x6,plan8x8x5,plan8x8x4,plan8x8x3,plan8x8x2,plan8x8x1]

theorem pass8x8 : start book 8 8 plan8x8 = true := by
  refine verify_fork (by decide) ?_
  refine branches_step ?_ ?_
  · exact pass8x8x8
  refine branches_step ?_ ?_
  · exact pass8x8x7
  refine branches_step ?_ ?_
  · exact pass8x8x6
  refine branches_step ?_ ?_
  · exact pass8x8x5
  refine branches_step ?_ ?_
  · exact pass8x8x4
  refine branches_step ?_ ?_
  · exact pass8x8x3
  refine branches_step ?_ ?_
  · exact pass8x8x2
  refine branches_step ?_ ?_
  · exact pass8x8x1
  exact branches_done

#print axioms pass8x8
end
end KiwiLean.S0047.FiniteCore.Prefix.FortySix
