import KiwiLean.S0047.FinitePrefix48Book

namespace KiwiLean.S0047.FiniteCore.Prefix.FortyEight
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan11x11 : Plan :=
  .fork [.fork [.fork [.short,.short,.fork [.short,.route 134],
  .fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.link 0 (.leaf 154) (.link 3 (.leaf 4) (.leaf 21))) (.leaf 35)) (.leaf 35)) (.leaf 4)) (.leaf 4))]]]],
  .fork [.short,.short,.route 4,.route 4,.route 4],.fork [.short,.short,.route 3,.route 3,.route 3,.route 3],
  .fork [.short,.short,.route 3,.route 3,.route 3,.route 3,.route 3],.fork [.short,.fork [.short,.route 25],
  .route 3,.route 3,.route 3,.route 3,.route 3],.route 21,.route 21,.route 21,.route 21,.route 21,.route 21],
  .fork [.fork [.short,.short,.fork [.short,.route 5],.fork [.short,.route 134,.route 5],
  .fork [.fork [.route 215,
  .fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.link 6 (.leaf 154) (.link 3 (.leaf 4) (.leaf 74))) (.leaf 35)) (.leaf 10)) (.leaf 4)) (.leaf 4))]],
  .route 134],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 9 (.link 0 (.link 6 (.link 0 (.leaf 335) (.link 3 (.leaf 4) (.leaf 21))) (.leaf 37)) (.leaf 35)) (.leaf 4)) (.leaf 4))]]]]]],
  .fork [.short,.short,.route 4,.route 4,.route 4,.route 4,.route 4],.fork [.short,.short,.route 3,.route 3,
  .route 3,.route 3,.route 3,.route 3],.fork [.fork [.short,.fork [.route 37]],.route 22,.route 3,.route 3,
  .route 3,.route 3,.route 3],.route 19,.route 19,.route 19,.route 19,.route 19,.route 19],.fork [.fork [.short,
  .short,.fork [.short,.route 5],.fork [.short,.route 5,.route 5],.fork [.short,.route 202,.route 5,.route 5],
  .fork [.fork [.route 124,.route 124],.route 134,.route 5],.route 252,.route 252],.fork [.short,.fork [.short,
  .route 28],.route 23,.route 4,.route 4,.route 4,.route 4,.route 4],.route 0,.route 0,.route 0,.route 0,
  .route 0,.route 0,.route 0],.fork [.fork [.fork [.short,.fork [.route 40]],.fork [.short,.route 28,.route 28],
  .fork [.short,.route 5,.route 5,.route 5],.fork [.short,.fork [.route 125],.route 5,.route 5,.route 5],
  .fork [.fork [.route 124,.route 124],.fork [.route 8,.route 124,.route 124],.route 5,.route 5],.route 193,
  .route 193,.route 193],.fork [.fork [.short,.fork [.route 33],.fork [.route 10,.route 33],
  .fork [.fork [.fork [.route 228]]]],.fork [.short,.route 28,.route 28,.route 28,.route 28],.route 23,.route 4,
  .route 4,.route 4,.route 4],.route 0,.route 0,.route 0,.route 0,.route 0,.route 0],.fork [.fork [.fork [.short,
  .route 62,.route 62,.route 62,.route 62],.fork [.short,.fork [.route 213],.route 28,.route 28,.route 28,
  .route 28],.fork [.fork [.route 125,.route 125],.fork [.route 8,.route 125,.route 125],.route 5,.route 5,
  .route 5],.fork [.fork [.route 10,.route 194,.route 125,.route 125],.fork [.fork [.route 8,.route 8],
  .route 194,.route 125],.route 5,.route 5],.fork [.fork [.fork [.route 210,.route 204,.route 10],.route 124,
  .route 124],.route 247,.route 5],.route 193,.route 193],.fork [.fork [.fork [.route 214],.fork [.route 33,
  .route 33],.route 62,.route 62,.route 62,.route 62],.route 57,.route 23,.route 4,.route 4,.route 4],.route 0,
  .route 0,.route 0,.route 0,.route 0],.fork [.fork [.fork [.fork [.route 10,
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 91) (.link 4 (.leaf 318) (.leaf 147))) (.leaf 9)) (.leaf 5)) (.leaf 5))]],
  .fork [.route 10,.route 256,.route 256],.route 62,.route 62,.route 62,.route 62],.fork [.fork [.route 10,
  .route 195,.route 195,.route 195],.fork [.fork [.route 8],.fork [.route 8,.route 8],.route 195,.route 195],
  .route 28,.route 28,.route 28],.fork [.fork [.fork [.route 10,.route 10],.fork [.route 126,.route 205,
  .route 10],.route 125,.route 125],.fork [.fork [.fork [.route 153],.route 8,.route 8],.route 248,.route 125],
  .route 5,.route 5],.fork [.fork [.fork [.fork [.route 196,.route 196],.route 249,.route 10],.route 194,
  .route 125],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 9 (.link 4 (.leaf 143) (.leaf 276)) (.link 3 (.leaf 4) (.leaf 43))) (.leaf 4)) (.leaf 5)) (.leaf 5))],
  .route 207],.route 136],.route 8],.route 194],.route 5],.route 244,.route 193],.fork [.fork [.fork [.route 10,
  .fork [.route 9],.fork [.route 9,.route 9],.fork [.fork [.route 145],.route 9],.route 214],.route 111,
  .route 62,.route 62,.route 62],.route 57,.route 23,.route 4,.route 4],.route 0,.route 0,.route 0,.route 0],
  .fork [.fork [.fork [.fork [.fork [.route 10],.fork [.route 10,.route 10],.fork [.route 197,.fork [.route 149],
  .route 10],.fork [.fork [.route 261,.route 197],.route 216],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 333) (.link 5 (.leaf 322) (.leaf 337))) (.leaf 3)) (.leaf 5)) (.leaf 5))]]]]]],
  .fork [.fork [.route 40,.route 10,.route 10],.fork [.fork [.route 159],.route 40,.route 10],
  .fork [.fork [.fork [.route 261],.route 197],.route 40],.route 256],.route 62,.route 62,.route 62],
  .fork [.fork [.fork [.route 254,.fork [.route 254],.route 10,.route 10],.fork [.fork [.route 126,.route 126],
  .route 250,.route 10],.route 195,.route 195],.fork [.fork [.fork [.route 178,.route 251,.route 224],.route 8,
  .route 8],reserve0,.route 195],.route 28,.route 28],.route 191,.route 191,.route 191],.route 109,.route 0,
  .route 0,.route 0],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 133) (.leaf 3)) (.link 4 (.leaf 32) (.leaf 47))) (.leaf 27)) (.leaf 5)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 7 (.link 4 (.leaf 321) (.leaf 27)) (.link 3 (.leaf 2) (.leaf 27))) (.leaf 32)) (.leaf 5)) (.leaf 5))]],
  .fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 56) (.link 0 (.leaf 138) (.link 4 (.leaf 134) (.leaf 47)))) (.leaf 5)) (.leaf 5)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.leaf 153) (.link 4 (.leaf 134) (.leaf 46))) (.leaf 27)) (.leaf 5)) (.leaf 5))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 51) (.leaf 276)) (.link 3 (.leaf 3) (.leaf 27))) (.leaf 27)) (.leaf 5)) (.leaf 5))]]],
  .route 10,.route 10],.route 192,.route 192,.route 192],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 134) (.leaf 6)) (.leaf 423)) (.leaf 3)) (.leaf 5)) (.leaf 5)),
  .route 235],reserve0,.route 259],.route 40,.route 10],.route 192,.route 192],.route 62,.route 62],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.link 0 (.link 4 (.leaf 146) (.leaf 4)) (.leaf 423)) (.leaf 5)) (.leaf 5)) (.leaf 5)),
  reserve0,reserve0],.route 245,.route 245],.route 243,.route 10],.route 192,.route 192],reserve0,.route 28],
  .route 191,.route 191],.route 109,.route 0,.route 0],reserve0,reserve0,
  reserve0]

theorem pass11x11 : start book 11 11 plan11x11 = true := by decide +kernel

#print axioms pass11x11
end
end KiwiLean.S0047.FiniteCore.Prefix.FortyEight
