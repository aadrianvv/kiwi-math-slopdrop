import KiwiLean.S0047.FinitePrefixBranches
import KiwiLean.S0047.FinitePrefix48Book

namespace KiwiLean.S0047.FiniteCore.Prefix.FortyEight
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan10x10x10 : Plan :=
  .fork [.fork [.short,.short,.fork [.short,.route 5],.fork [.short,.route 5,.route 5],.fork [.short,.route 134,
  .route 5,.route 5],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.link 0 (.leaf 114) (.leaf 185)) (.leaf 37)) (.leaf 35)) (.leaf 4)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.link 0 (.leaf 114) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 37)) (.leaf 35)) (.leaf 4)) (.leaf 4))]],
  .route 134,.route 5],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.leaf 154) (.link 6 (.leaf 159) (.leaf 37))) (.leaf 35)) (.leaf 4)) (.leaf 4)),
  .fork [.route 161]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.leaf 172) (.link 4 (.leaf 28) (.leaf 37))) (.leaf 95)) (.leaf 4)) (.leaf 4))]]]],
  .route 134],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 28) (.leaf 25)) (.link 5 (.leaf 4) (.link 0 (.leaf 37) (.leaf 330)))) (.leaf 4)) (.leaf 4))]]]]]]]],
  .fork [.short,.short,.fork [.short,.route 5],.route 4,.route 4,.route 4,.route 4,.route 4,.route 4],
  .fork [.fork [.short,
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 331) (.leaf 118)) (.link 3 (.leaf 6) (.leaf 69))) (.leaf 6)) (.leaf 1)) (.leaf 1))]],
  .fork [.short,.fork [.route 6],.fork [.fork [.route 140]]],.route 3,.route 3,.route 3,.route 3,.route 3,
  .route 3],.fork [.fork [.short,.fork [.route 7],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 403) (.link 5 (.leaf 176) (.leaf 118))) (.leaf 1)) (.leaf 1)) (.leaf 1)),
  .fork [.route 142]],.fork [.fork [.fork [.route 162]]]],.fork [.short,.route 25,.route 25,.route 25,.route 25],
  .route 3,.route 3,.route 3,.route 3,.route 3],.fork [.fork [.short,.fork [.route 7],.fork [.route 7,.route 7],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 29) (.leaf 6)) (.link 5 (.leaf 331) (.leaf 178))) (.leaf 1)) (.leaf 1)) (.leaf 1)),
  .route 30,.route 7],.fork [.fork [.route 151,.fork [.route 83]],.route 30],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 278) (.leaf 276)) (.link 3 (.leaf 6) (.leaf 67))) (.leaf 6)) (.leaf 1)) (.leaf 1))]]]]]],
  .fork [.fork [.route 7,.route 7],.route 25,.route 25,.route 25,.route 25],.route 3,.route 3,.route 3,.route 3],
  .route 21,.route 21,.route 21,.route 21,
  .route 21]

theorem pass10x10x10 : verify book 64 [10,10,10] 10 18 plan10x10x10 = true := by decide +kernel

def plan10x10x9 : Plan :=
  .fork [.fork [.short,.fork [.short,.fork [.route 8]],.fork [.short,.route 5,.route 5],.fork [.short,.route 5,
  .route 5,.route 5],.fork [.short,.fork [.route 135],.route 5,.route 5,.route 5],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.link 5 (.leaf 371) (.leaf 371)) (.leaf 23)) (.leaf 10)) (.leaf 4)) (.leaf 4)),
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.link 6 (.leaf 394) (.leaf 37)) (.leaf 345)) (.leaf 10)) (.leaf 4)) (.leaf 4))]],
  .fork [.route 8,.route 135,.route 135],.route 5,.route 5],.fork [.fork [.fork [.route 215],
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.link 6 (.leaf 154) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 35)) (.leaf 10)) (.leaf 4)) (.leaf 4)),
  .route 215],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.link 6 (.leaf 396) (.leaf 37)) (.leaf 345)) (.leaf 10)) (.leaf 4)) (.leaf 4))]]]],
  .route 134,.route 5],.fork [.fork [.fork [.fork [.route 161,
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.leaf 144) (.link 4 (.leaf 326) (.leaf 37))) (.leaf 35)) (.leaf 4)) (.leaf 4))]],
  .route 215],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.link 4 (.leaf 100) (.leaf 9)) (.leaf 330)) (.leaf 351)) (.leaf 4)) (.leaf 4))]]]]]],
  .route 134],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.link 4 (.leaf 93) (.leaf 4)) (.leaf 381)) (.link 4 (.leaf 4) (.leaf 429))) (.leaf 4)) (.leaf 4))]]]]]]]]]],
  .fork [.fork [.short,.fork [.route 9],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 18) (.link 6 (.leaf 359) (.link 4 (.leaf 94) (.leaf 94)))) (.leaf 6)) (.leaf 1))]]],
  .fork [.short,.fork [.route 6],.fork [.route 8,.route 6],.fork [.fork [.fork [.route 163]]]],.fork [.short,
  .route 5,.route 5,.route 5,.route 5],.route 4,.route 4,.route 4,.route 4,.route 4],.fork [.fork [.short,
  .fork [.route 7],.fork [.route 9,.route 7],.fork [.fork [.route 147],.fork [.fork [.route 165]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 150) (.leaf 118)) (.link 3 (.leaf 6) (.leaf 69))) (.leaf 6)) (.leaf 1)) (.leaf 1))]]]]],
  .fork [.short,.fork [.route 6],.fork [.route 6,.route 6],.fork [.route 8,.route 6,.route 6],
  .fork [.fork [.route 90,.route 8],.route 6],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 18) (.leaf 276)) (.link 4 (.leaf 55) (.leaf 80))) (.leaf 6)) (.leaf 1)) (.leaf 1))]]]]]],
  .route 3,.route 3,.route 3,.route 3,.route 3],.fork [.fork [.fork [.route 7],.fork [.route 7,.route 7],
  .fork [.route 9,.route 7,.route 7],.fork [.fork [.route 37],.fork [.route 92,.route 9],.route 7],
  .fork [.fork [.fork [.route 97],.route 37],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 18) (.leaf 276)) (.link 5 (.leaf 297) (.leaf 80))) (.leaf 1)) (.leaf 1)) (.leaf 1))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 336) (.leaf 322)) (.link 4 (.leaf 6) (.leaf 98))) (.leaf 1)) (.leaf 1)) (.leaf 1))]]]]]]],
  .route 22,.route 3,.route 3,.route 3,.route 3],.route 19,.route 19,.route 19,.route 19,
  .route 19]

theorem pass10x10x9 : verify book 64 [10,10,9] 9 19 plan10x10x9 = true := by decide +kernel

def plan10x10x8 : Plan :=
  .fork [.fork [.fork [.short,
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.link 5 (.leaf 371) (.leaf 122)) (.leaf 128)) (.leaf 9)) (.leaf 6)) (.leaf 5))],
  .fork [.route 10,
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 5 (.link 0 (.leaf 297) (.leaf 122)) (.leaf 27)) (.leaf 118)) (.leaf 6)) (.leaf 5))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 177) (.link 4 (.leaf 6) (.leaf 101))) (.leaf 128)) (.leaf 6)) (.leaf 5))]]]],
  .fork [.short,.route 28,.route 28,.route 28,.route 28],.fork [.short,.fork [.route 8],.route 5,.route 5,
  .route 5,.route 5],.fork [.fork [.route 10,
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 6 (.leaf 333) (.link 3 (.leaf 9) (.leaf 27))) (.leaf 123)) (.leaf 4)) (.leaf 4)) (.leaf 5))]],
  .fork [.route 8,.route 212,.route 212],.route 5,.route 5,.route 5],.fork [.fork [.route 10,.route 124,
  .route 124,.route 124],.fork [.fork [.route 8,.route 8],.route 124,.route 124],.route 5,.route 5],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 154) (.leaf 33)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 4)) (.leaf 4)) (.leaf 5)),
  .fork [.route 146],.route 10],.route 124,.route 124],.route 202,.route 5],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 423) (.link 4 (.leaf 25) (.leaf 33))) (.leaf 4)) (.leaf 4)) (.leaf 5)),
  .route 161],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 4 (.link 0 (.leaf 326) (.leaf 322)) (.leaf 35)) (.leaf 35)) (.leaf 4)) (.leaf 5))]]]],
  .route 215],.route 124],.route 134],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 4 (.link 0 (.leaf 28) (.leaf 404)) (.leaf 25)) (.leaf 35)) (.leaf 4)) (.leaf 5))]]]]]]]]]]]],
  .fork [.fork [.short,.fork [.route 33],.fork [.route 33,.route 33],.fork [.route 10,.route 33,.route 33],
  .fork [.fork [.route 154,.fork [.route 168]],.route 33],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 88) (.leaf 276)) (.link 3 (.leaf 6) (.leaf 67))) (.leaf 6)) (.leaf 5)) (.leaf 1))]]]]]],
  .fork [.fork [.route 9],.fork [.route 6,.route 6],.route 28,.route 28,.route 28,.route 28],.route 23,.route 4,
  .route 4,.route 4,.route 4],.route 0,.route 0,.route 0,.route 0,.route 0,
  .route 0]

theorem pass10x10x8 : verify book 64 [10,10,8] 8 20 plan10x10x8 = true := by decide +kernel

def plan10x10x7 : Plan :=
  .fork [.fork [.fork [.short,.fork [.route 40],.fork [.route 10,
  .fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 394) (.link 4 (.leaf 36) (.leaf 281))) (.leaf 9)) (.leaf 6)) (.leaf 5))]],
  .fork [.route 10,.fork [.route 40],
  .fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 134) (.link 4 (.leaf 101) (.leaf 147))) (.leaf 9)) (.leaf 6)) (.leaf 5))]]],
  .fork [.fork [.route 10],.fork [.route 159,.route 40],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.link 6 (.leaf 150) (.link 4 (.leaf 101) (.leaf 281))) (.leaf 9)) (.leaf 6)) (.leaf 5))]]]],
  .fork [.fork [.fork [.route 174],.route 40],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 4 (.leaf 18) (.leaf 84)) (.link 4 (.leaf 265) (.leaf 276))) (.leaf 6)) (.leaf 5))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 8 (.leaf 18) (.link 6 (.leaf 322) (.link 4 (.leaf 101) (.leaf 94)))) (.leaf 6)) (.leaf 5))]]]]]]],
  .fork [.fork [.route 10,
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 36) (.link 5 (.leaf 387) (.leaf 147))) (.leaf 9)) (.leaf 4)) (.leaf 5))]],
  .fork [.route 8,.route 213,.route 213],.route 28,.route 28,.route 28,.route 28],.fork [.fork [.route 10,
  .route 125,.route 125,.route 125],.fork [.fork [.route 8],.fork [.route 8,.route 8],.route 125,.route 125],
  .route 5,.route 5,.route 5],.fork [.fork [.fork [.route 10,.route 10],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 116) (.link 5 (.leaf 154) (.leaf 387))) (.leaf 4)) (.leaf 4)) (.leaf 5)),
  .route 209,.route 10],.route 125,.route 125],.fork [.fork [.fork [.route 89],.route 8,.route 8],.route 203,
  .route 125],.route 5,.route 5],.fork [.fork [.fork [.fork [.route 95,
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 335) (.link 5 (.leaf 326) (.leaf 154))) (.leaf 4)) (.leaf 4)) (.leaf 5))]],
  .route 204,.route 10],.route 124,.route 124],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 150) (.leaf 57)) (.link 4 (.leaf 4) (.leaf 276))) (.leaf 4)) (.leaf 4)) (.leaf 5))],
  .route 211],.route 136],.route 8],.route 124],.route 5],.route 193,.route 193],.fork [.fork [.fork [.route 9,
  .route 214,.route 214],.fork [.route 33,.route 33,.route 33,.route 33],.fork [.fork [.route 10],.route 33,
  .route 33,.route 33],.fork [.fork [.route 154,.route 40,.route 10],.route 33,.route 33],
  .fork [.fork [.fork [.fork [.route 228],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 18) (.leaf 32)) (.link 4 (.leaf 101) (.leaf 276))) (.leaf 6)) (.leaf 5)) (.leaf 1))]]],
  .route 40],.route 33],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 6 (.link 4 (.leaf 18) (.leaf 101)) (.leaf 118)) (.leaf 381)) (.leaf 5)) (.leaf 1))]]]]]]]]],
  .fork [.fork [.route 10,.fork [.route 9],.fork [.route 9,.route 9],.fork [.fork [.route 145],.route 9],
  .route 214],.route 60,.route 28,.route 28,.route 28],.route 23,.route 4,.route 4,.route 4],.route 0,.route 0,
  .route 0,.route 0,
  .route 0]

theorem pass10x10x7 : verify book 64 [10,10,7] 7 21 plan10x10x7 = true := by decide +kernel

def plan10x10x6 : Plan :=
  .fork [.fork [.fork [.fork [.route 10,.fork [.route 10],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 387) (.link 4 (.leaf 318) (.leaf 27))) (.leaf 9)) (.leaf 5)) (.leaf 5)),
  .route 216],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 318) (.leaf 147)) (.leaf 92)) (.leaf 9)) (.leaf 5)) (.leaf 5))]]]],
  .fork [.route 10,.fork [.route 10],.fork [.route 40,.route 10],.fork [.fork [.route 221],.route 40],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 268) (.leaf 276)) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 9)) (.leaf 5)) (.leaf 5))]]]]],
  .route 62,.route 62,.route 62,.route 62],.fork [.fork [.fork [.route 10],.fork [.route 10,.route 10],
  .fork [.route 126,.fork [.route 126],.route 10],.fork [.fork [.route 231,.route 126],.route 216],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 333) (.link 5 (.leaf 322) (.leaf 337))) (.leaf 4)) (.leaf 5)) (.leaf 5))]]]]]],
  .fork [.fork [.route 8,.route 8,.route 8],.fork [.fork [.route 93],.route 8,.route 8],
  .fork [.fork [.fork [.route 231],.route 126],.route 8],.route 213],.route 28,.route 28,.route 28],
  .fork [.fork [.fork [.route 210,.fork [.route 210],.route 10,.route 10],.fork [.fork [.route 126,.route 126],
  .route 205,.route 10],.route 125,.route 125],.fork [.fork [.fork [.route 103,.route 206,.route 153],.route 8,
  .route 8],reserve0,.route 125],.route 5,.route 5],.fork [.fork [.fork [.fork [.fork [.route 207],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 28) (.leaf 27)) (.leaf 423)) (.leaf 4)) (.leaf 5)) (.leaf 5)),
  .route 171],.route 210],reserve0,.route 10],.route 194,.route 125],reserve0,.route 5],reserve0,.route 193],
  .fork [.fork [.fork [.fork [.route 10,.route 10],.fork [.route 9,.route 9,.route 9],.fork [.fork [.route 94],
  .route 9,.route 9],.fork [.fork [.fork [.route 129],.route 145],.route 9],.route 214],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 91) (.leaf 27)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 13)) (.leaf 5)) (.leaf 1)),
  .route 40,.route 10,.route 10],.route 33,.route 33,.route 33],.route 62,.route 62,.route 62],.route 57,
  .route 23,.route 4,.route 4],.route 0,.route 0,.route 0,
  .route 0]

theorem pass10x10x6 : verify book 64 [10,10,6] 6 22 plan10x10x6 = true := by decide +kernel

def plan10x10x5 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.route 10,.route 10,.route 10],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 34) (.link 0 (.link 4 (.leaf 27) (.leaf 32)) (.link 4 (.leaf 27) (.leaf 32)))) (.leaf 5)) (.leaf 5)),
  .fork [.route 234],.route 10,.route 10],.fork [.fork [.route 234,
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 387) (.link 4 (.leaf 321) (.leaf 27))) (.leaf 9)) (.leaf 5)) (.leaf 5))]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 367) (.link 4 (.leaf 321) (.leaf 47))) (.leaf 9)) (.leaf 5)) (.leaf 5))],
  .route 149],.route 10],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 321) (.leaf 147)) (.leaf 92)) (.leaf 9)) (.leaf 5)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 134) (.leaf 276)) (.link 3 (.leaf 9) (.leaf 9))) (.leaf 9)) (.leaf 5)) (.leaf 5))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 91) (.link 4 (.leaf 147) (.leaf 322))) (.leaf 9)) (.leaf 5)) (.leaf 5))]]]],
  .route 216],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 6 (.leaf 333) (.link 3 (.leaf 26) (.leaf 9))) (.leaf 381)) (.leaf 3)) (.leaf 5))]]]]]]]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 79) (.link 6 (.leaf 395) (.link 3 (.leaf 27) (.leaf 27)))) (.leaf 5)) (.leaf 5))],
  .route 40,.route 10,.route 10],.fork [.fork [.route 235,.fork [.route 234],.route 159],.route 40,.route 10],
  reserve0,reserve0],.route 62,.route 62,.route 62],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 133) (.leaf 4)) (.link 4 (.leaf 32) (.leaf 47))) (.leaf 27)) (.leaf 5)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 5 (.leaf 150) (.leaf 27)) (.link 3 (.leaf 4) (.leaf 27))) (.leaf 27)) (.leaf 5)) (.leaf 5))]],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 137) (.link 6 (.leaf 269) (.link 3 (.leaf 47) (.leaf 47)))) (.leaf 5)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 321) (.leaf 47)) (.leaf 294)) (.leaf 32)) (.leaf 5)) (.leaf 5))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.leaf 298) (.link 4 (.leaf 91) (.leaf 276))) (.leaf 27)) (.leaf 5)) (.leaf 5))]]],
  .route 10,.route 10],.fork [.fork [.fork [.route 208],.route 126,.route 126],reserve0,.route 10],.route 195,
  .route 195],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 134) (.leaf 6)) (.leaf 423)) (.leaf 4)) (.leaf 5)) (.leaf 5)),
  .route 178],reserve0,.route 224],.route 8,.route 8],reserve0,.route 195],.route 28,.route 28],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 144) (.leaf 4)) (.leaf 423)) (.leaf 4)) (.leaf 5)) (.leaf 5)),
  reserve0,reserve0],.route 196,.route 196],reserve0,.route 10],reserve0,.route 125],reserve0,.route 5],reserve0,
  reserve0],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 138) (.link 7 (.link 4 (.leaf 135) (.leaf 47)) (.leaf 96))) (.leaf 5)) (.leaf 1)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 7 (.link 4 (.leaf 321) (.leaf 27)) (.link 3 (.leaf 2) (.leaf 47))) (.leaf 32)) (.leaf 5)) (.leaf 1))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 91) (.leaf 276)) (.link 3 (.leaf 5) (.leaf 27))) (.leaf 27)) (.leaf 5)) (.leaf 1))]]],
  .route 73,.route 10,.route 10],.fork [.fork [.fork [.route 129,.route 129],reserve0,.route 225],.route 9,
  .route 9],reserve0,reserve0],.route 111,.route 62,.route 62],.route 57,.route 23,.route 4],.route 0,.route 0,
  .route 0]

theorem pass10x10x5 : verify book 64 [10,10,5] 5 23 plan10x10x5 = true := by decide +kernel

def plan10x10x4 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 137) (.link 6 (.leaf 134) (.link 3 (.leaf 47) (.leaf 47)))) (.leaf 5)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 153) (.link 4 (.leaf 134) (.leaf 47))) (.leaf 27)) (.leaf 5)) (.leaf 5))],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 423) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 3)) (.leaf 5)) (.leaf 5)),
  reserve0],reserve0],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 7 (.leaf 321) (.link 3 (.leaf 45) (.leaf 47))) (.leaf 92)) (.leaf 5)) (.leaf 5)),
  reserve0],reserve0,reserve0],.route 10,.route 10],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 423) (.link 4 (.leaf 9) (.leaf 92))) (.leaf 3)) (.leaf 5)) (.leaf 5)),
  reserve0,reserve0],.route 197,.route 197],reserve0,.route 10],reserve0,reserve0],reserve0,.route 62,.route 62],
  reserve0,.route 191,.route 191],.route 109,.route 0,
  .route 0]

theorem pass10x10x4 : verify book 64 [10,10,4] 4 24 plan10x10x4 = true := by decide +kernel

def plan10x10x3 : Plan :=
  reserve0

theorem pass10x10x3 : verify book 64 [10,10,3] 3 25 plan10x10x3 = true := by decide +kernel

def plan10x10x2 : Plan :=
  reserve0

theorem pass10x10x2 : verify book 64 [10,10,2] 2 26 plan10x10x2 = true := by decide +kernel

def plan10x10x1 : Plan :=
  reserve0

theorem pass10x10x1 : verify book 64 [10,10,1] 1 27 plan10x10x1 = true := by decide +kernel

def plan10x10 : Plan :=
  .fork [plan10x10x10,plan10x10x9,plan10x10x8,plan10x10x7,plan10x10x6,plan10x10x5,plan10x10x4,plan10x10x3,plan10x10x2,plan10x10x1]

theorem pass10x10 : start book 10 10 plan10x10 = true := by
  refine verify_fork (by decide) ?_
  refine branches_step ?_ ?_
  · exact pass10x10x10
  refine branches_step ?_ ?_
  · exact pass10x10x9
  refine branches_step ?_ ?_
  · exact pass10x10x8
  refine branches_step ?_ ?_
  · exact pass10x10x7
  refine branches_step ?_ ?_
  · exact pass10x10x6
  refine branches_step ?_ ?_
  · exact pass10x10x5
  refine branches_step ?_ ?_
  · exact pass10x10x4
  refine branches_step ?_ ?_
  · exact pass10x10x3
  refine branches_step ?_ ?_
  · exact pass10x10x2
  refine branches_step ?_ ?_
  · exact pass10x10x1
  exact branches_done

#print axioms pass10x10
end
end KiwiLean.S0047.FiniteCore.Prefix.FortyEight
