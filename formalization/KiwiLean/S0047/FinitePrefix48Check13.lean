import KiwiLean.S0047.FinitePrefixBranches
import KiwiLean.S0047.FinitePrefix48Book

namespace KiwiLean.S0047.FiniteCore.Prefix.FortyEight
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan10x9x9 : Plan :=
  .fork [.fork [.fork [.short,
  .fork [.unit (.link 0 (.link 10 (.link 0 (.link 5 (.link 0 (.leaf 338) (.leaf 94)) (.leaf 110)) (.leaf 118)) (.leaf 6)) (.leaf 0))]],
  .fork [.short,
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 371) (.leaf 69)) (.link 3 (.leaf 6) (.leaf 67))) (.leaf 6)) (.leaf 4)) (.leaf 0))],
  .fork [.fork [.route 11]]],.fork [.short,.route 5,.route 5,.route 5],.fork [.short,.route 5,.route 5,.route 5,
  .route 5],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 6 (.leaf 367) (.link 4 (.leaf 9) (.leaf 147))) (.leaf 35)) (.leaf 4)) (.leaf 4)) (.leaf 0))],
  .route 27,.route 5,.route 5,.route 5],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 6 (.leaf 385) (.link 4 (.leaf 16) (.leaf 37))) (.leaf 123)) (.leaf 4)) (.leaf 4)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 6 (.leaf 387) (.link 4 (.leaf 16) (.leaf 37))) (.leaf 123)) (.leaf 4)) (.leaf 4)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 6 (.link 5 (.leaf 333) (.leaf 37)) (.leaf 47)) (.leaf 123)) (.leaf 4)) (.leaf 4)) (.leaf 0))]]],
  .route 27,.route 5,.route 5],.fork [.fork [.fork [.route 150,.fork [.route 161]],.fork [.fork [.route 217],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 6 (.leaf 367) (.link 4 (.leaf 37) (.leaf 92))) (.leaf 35)) (.leaf 4)) (.leaf 4)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.leaf 114) (.link 5 (.leaf 276) (.link 4 (.leaf 37) (.leaf 95)))) (.leaf 4)) (.leaf 4)) (.leaf 0))]]]]],
  .route 27,.route 5],.route 201,.route 201],.fork [.fork [.short,
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 262) (.leaf 371)) (.link 3 (.leaf 6) (.leaf 67))) (.leaf 6)) (.leaf 1)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 378) (.leaf 118)) (.link 3 (.leaf 6) (.leaf 67))) (.leaf 6)) (.leaf 1)) (.leaf 0)),
  .fork [.route 12]],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 177) (.leaf 73)) (.link 3 (.leaf 6) (.leaf 67))) (.leaf 6)) (.leaf 1)) (.leaf 0))]]]],
  .fork [.short,.route 29,.route 29,.route 29,.route 29],.fork [.short,.fork [.route 6],.route 5,.route 5,
  .route 5,.route 5],.route 4,.route 4,.route 4,.route 4,.route 4],.fork [.fork [.short,.fork [.route 7],
  .fork [.route 7,.route 7],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 6 (.leaf 338) (.link 5 (.leaf 6) (.leaf 178))) (.leaf 94)) (.leaf 1)) (.leaf 1)) (.leaf 0)),
  .route 34,.route 7],.fork [.fork [.route 155,.fork [.route 169]],.route 34],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 104) (.leaf 122)) (.link 4 (.leaf 69) (.leaf 276))) (.leaf 1)) (.leaf 1)) (.leaf 0))]]]]]],
  .fork [.fork [.route 7],.fork [.route 6,.route 6],.route 29,.route 29,.route 29,.route 29],.route 3,.route 3,
  .route 3,.route 3,.route 3],.fork [.fork [.fork [.route 7,.route 7],.fork [.route 7,.route 7,.route 7],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.leaf 227) (.link 6 (.leaf 185) (.link 5 (.leaf 6) (.leaf 178)))) (.leaf 1)) (.leaf 1)) (.leaf 0)),
  .route 34,.route 7,.route 7],.fork [.fork [.route 46,.fork [.route 162]],.route 34,.route 7],
  .fork [.fork [.fork [.route 162,.route 46],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 0 (.link 4 (.leaf 319) (.leaf 276)) (.link 3 (.leaf 6) (.leaf 67))) (.leaf 1)) (.leaf 1)) (.leaf 1)) (.leaf 0))]]]],
  .route 34],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 0 (.link 4 (.leaf 88) (.leaf 361)) (.link 3 (.leaf 6) (.leaf 67))) (.leaf 1)) (.leaf 1)) (.leaf 1)) (.leaf 0))]]]]]]]],
  .route 20,.route 3,.route 3,.route 3,.route 3],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.leaf 120) (.link 6 (.leaf 185) (.link 5 (.leaf 1) (.leaf 178)))) (.leaf 1)) (.leaf 1)) (.leaf 0)),
  .route 30,.route 7,.route 7,.route 7],.route 59,.route 59,.route 59,.route 59],.route 20,.route 3,.route 3,
  .route 3],.route 21,.route 21,.route 21,
  .route 21]

theorem pass10x9x9 : verify book 64 [10,9,9] 9 20 plan10x9x9 = true := by decide +kernel

def plan10x9x8 : Plan :=
  .fork [.fork [.fork [.short,
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 0 (.leaf 297) (.link 4 (.leaf 314) (.leaf 358))) (.leaf 9)) (.leaf 6)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.link 5 (.leaf 331) (.leaf 391)) (.leaf 128)) (.leaf 9)) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 8 (.link 0 (.leaf 297) (.link 4 (.leaf 314) (.leaf 359))) (.leaf 9)) (.leaf 6)) (.leaf 0))]],
  .fork [.fork [.route 13],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 7 (.link 5 (.leaf 336) (.leaf 177)) (.leaf 128)) (.leaf 9)) (.leaf 6)) (.leaf 0))]]],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 0 (.leaf 401) (.link 3 (.leaf 69) (.leaf 69))) (.leaf 13)) (.leaf 6)) (.leaf 0))]]]]],
  .fork [.short,.fork [.route 35],.fork [.route 35,.route 35],.fork [.route 8,.route 35,.route 35],
  .fork [.fork [.route 11,.route 8],.route 35],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 18) (.leaf 88)) (.link 4 (.leaf 80) (.leaf 276))) (.leaf 6)) (.leaf 4)) (.leaf 0))]]]]]],
  .fork [.fork [.route 39],.fork [.route 35,.route 35],.route 5,.route 5,.route 5,.route 5],.route 24,.route 24,
  .route 24,.route 24,.route 24],.fork [.fork [.short,.fork [.route 36],.fork [.route 36,.route 36],
  .fork [.route 9,.route 36,.route 36],.fork [.fork [.route 41],.fork [.route 12,.route 9],.route 36],
  .fork [.fork [.fork [.route 175],.route 41],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 18) (.leaf 84)) (.link 4 (.leaf 268) (.leaf 276))) (.leaf 6)) (.leaf 1)) (.leaf 0))]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 8 (.link 5 (.leaf 336) (.leaf 330)) (.link 3 (.leaf 6) (.leaf 67))) (.leaf 6)) (.leaf 1)) (.leaf 0))]]]]]]],
  .route 1,.route 1,.route 1,.route 1,.route 1,.route 1],.fork [.fork [.fork [.route 7,.route 7,.route 7],
  .fork [.route 34,.route 7,.route 7,.route 7],.fork [.fork [.route 41],.route 34,.route 7,.route 7],
  .fork [.fork [.route 155,.route 41,.route 41],.route 34,.route 7],.fork [.fork [.fork [.fork [.route 229],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 107) (.leaf 122)) (.link 4 (.leaf 69) (.leaf 276))) (.leaf 1)) (.leaf 1)) (.leaf 0))]]],
  .route 41],.route 34],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 6 (.leaf 344) (.leaf 381)) (.link 3 (.leaf 6) (.leaf 67))) (.leaf 1)) (.leaf 1)) (.leaf 0))]]]]]]]]],
  .route 1,.route 1,.route 1,.route 1,.route 1],.fork [.fork [.fork [.fork [.route 37],.route 66,.route 7,
  .route 7,.route 7],.fork [.fork [.route 37,.route 37,.route 37],.route 34,.route 7,.route 7],
  .fork [.fork [.fork [.route 46,.route 46],.route 37,.route 37],.route 34,.route 7],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 0 (.link 4 (.leaf 321) (.leaf 276)) (.link 3 (.leaf 6) (.leaf 67))) (.leaf 1)) (.leaf 1)) (.leaf 1)) (.leaf 0))],
  .route 127],.route 46],.route 37],.route 34],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 0 (.link 4 (.leaf 314) (.leaf 404)) (.leaf 94)) (.leaf 1)) (.leaf 1)) (.leaf 1)) (.leaf 0))]]]]]]]]]]],
  .route 1,.route 1,.route 1,.route 1],.route 19,.route 19,.route 19,
  .route 19]

theorem pass10x9x8 : verify book 64 [10,9,8] 8 21 plan10x9x8 = true := by decide +kernel

def plan10x9x7 : Plan :=
  .fork [.fork [.fork [.fork [.route 43],.fork [.route 10,.fork [.route 47]],.fork [.route 10,.fork [.route 43],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 145) (.leaf 6)) (.link 4 (.leaf 145) (.leaf 47))) (.leaf 6)) (.leaf 5)) (.leaf 0))]]],
  .fork [.route 10,.fork [.route 10],.fork [.route 47,.route 43],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 145) (.leaf 6)) (.link 4 (.leaf 271) (.leaf 92))) (.leaf 6)) (.leaf 5)) (.leaf 0))]]]],
  .fork [.fork [.route 13,.route 10],.fork [.fork [.route 47],.route 43],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 145) (.leaf 6)) (.link 4 (.leaf 88) (.leaf 276))) (.leaf 6)) (.leaf 5)) (.leaf 0))]]]]],
  .fork [.fork [.fork [.route 179,.route 47],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 88) (.leaf 16)) (.link 4 (.leaf 88) (.leaf 276))) (.leaf 6)) (.leaf 5)) (.leaf 0))]]]],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 297) (.leaf 330)) (.link 3 (.leaf 6) (.leaf 66))) (.leaf 6)) (.leaf 5)) (.leaf 0))]]]]]],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 5 (.leaf 113) (.link 0 (.leaf 118) (.leaf 361))) (.leaf 118)) (.leaf 5)) (.leaf 0))]]]]]]]],
  .fork [.fork [.route 10,.fork [.route 43],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 151) (.link 4 (.leaf 47) (.leaf 147))) (.leaf 9)) (.leaf 4)) (.leaf 5)) (.leaf 0))]]],
  .fork [.route 35,.route 35,.route 35,.route 35],.route 28,.route 28,.route 28,.route 28],
  .fork [.fork [.route 10,.fork [.route 10],.fork [.route 39,.route 10],.fork [.fork [.route 220],.route 39],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 6 (.leaf 343) (.link 0 (.link 3 (.leaf 9) (.leaf 9)) (.link 4 (.leaf 4) (.leaf 276)))) (.leaf 4)) (.leaf 5)) (.leaf 0))]]]]],
  .route 61,.route 5,.route 5,.route 5],.route 24,.route 24,.route 24,.route 24],.fork [.fork [.fork [.route 36,
  .route 36,.route 36,.route 36],.fork [.route 10,.route 33,.route 33,.route 33,.route 33],.route 63,.route 63,
  .route 63,.route 63],.route 1,.route 1,.route 1,.route 1,.route 1],.route 0,.route 0,.route 0,.route 0,
  .route 0]

theorem pass10x9x7 : verify book 64 [10,9,7] 7 22 plan10x9x7 = true := by decide +kernel

def plan10x9x6 : Plan :=
  .fork [.fork [.fork [.fork [.route 10,.fork [.route 10],.fork [.route 43,.route 10],.fork [.fork [.route 222],
  .route 43],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 145) (.leaf 9)) (.link 4 (.leaf 22) (.leaf 276))) (.leaf 9)) (.leaf 5)) (.leaf 0))]]]]],
  .fork [.fork [.route 10],.route 68,.route 68,.route 68,.route 68],.fork [.fork [.route 40,.route 10,.route 10],
  .route 68,.route 68,.route 68],.fork [.fork [.fork [.route 47,.route 47],.route 40,.route 10],.route 68,
  .route 68],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 18) (.leaf 84)) (.link 4 (.leaf 92) (.leaf 276))) (.leaf 6)) (.leaf 5)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.leaf 395) (.link 4 (.leaf 314) (.leaf 322))) (.leaf 6)) (.leaf 5)) (.leaf 0))]]],
  .route 47],.route 40],.route 68],
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 336) (.leaf 407)) (.leaf 128)) (.leaf 6)) (.leaf 5)) (.leaf 0))]]]]]]]]]]],
  .fork [.fork [.fork [.route 10,.route 10],.fork [.route 43,.route 10,.route 10],.fork [.fork [.route 160],
  .route 43,.route 10],.fork [.fork [.fork [.route 131],.route 222],.route 43],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 34) (.leaf 145)) (.link 5 (.leaf 9) (.leaf 363))) (.leaf 4)) (.leaf 5)) (.leaf 0))]]]]]]],
  .fork [.fork [.route 11,.route 8,.route 8,.route 8],.route 35,.route 35,.route 35],.route 28,.route 28,
  .route 28],.route 58,.route 24,.route 24,.route 24],.route 15,.route 0,.route 0,.route 0,
  .route 0]

theorem pass10x9x6 : verify book 64 [10,9,6] 6 23 plan10x9x6 = true := by decide +kernel

def plan10x9x5 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.route 13,.route 10,.route 10,.route 10],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 182) (.link 3 (.leaf 27) (.leaf 47))) (.leaf 27)) (.leaf 3)) (.leaf 5)) (.leaf 0))],
  .route 43,.route 10,.route 10],.fork [.fork [.route 237,
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 343) (.link 3 (.leaf 27) (.leaf 47))) (.leaf 92)) (.leaf 3)) (.leaf 5)) (.leaf 0))],
  .route 160],.route 43,.route 10],reserve0,reserve0],.fork [.fork [.fork [.route 47,.route 47],.route 40,
  .route 10,.route 10],.route 68,.route 68,.route 68],.route 62,.route 62,.route 62],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 409) (.link 3 (.leaf 47) (.leaf 47))) (.leaf 2)) (.leaf 4)) (.leaf 5)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 159) (.link 3 (.leaf 27) (.leaf 47))) (.leaf 92)) (.leaf 3)) (.leaf 5)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 8 (.leaf 8) (.link 0 (.link 4 (.leaf 79) (.leaf 27)) (.link 4 (.leaf 32) (.leaf 276)))) (.leaf 5)) (.leaf 0))]]],
  .route 75,.route 10,.route 10],.fork [.fork [.fork [.route 131,.route 131],.route 126,.route 126],.route 43,
  .route 10],reserve0,reserve0],.route 112,.route 28,.route 28],.route 58,.route 24,.route 24],.route 15,
  .route 0,.route 0,
  .route 0]

theorem pass10x9x5 : verify book 64 [10,9,5] 5 24 plan10x9x5 = true := by decide +kernel

def plan10x9x4 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 138) (.link 3 (.leaf 47) (.leaf 47))) (.leaf 92)) (.leaf 3)) (.leaf 5)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 8 (.link 0 (.link 5 (.leaf 138) (.leaf 92)) (.link 4 (.leaf 32) (.leaf 92))) (.leaf 5)) (.leaf 5)) (.leaf 0)),
  reserve0],reserve0,reserve0],.route 120,.route 10,.route 10],reserve0,reserve0,reserve0],reserve0,.route 62,
  .route 62],.route 110,.route 58,.route 24],.route 15,.route 0,
  .route 0]

theorem pass10x9x4 : verify book 64 [10,9,4] 4 25 plan10x9x4 = true := by decide +kernel

def plan10x9x3 : Plan :=
  reserve0

theorem pass10x9x3 : verify book 64 [10,9,3] 3 26 plan10x9x3 = true := by decide +kernel

def plan10x9x2 : Plan :=
  .route 186

theorem pass10x9x2 : verify book 64 [10,9,2] 2 27 plan10x9x2 = true := by decide +kernel

def plan10x9x1 : Plan :=
  .route 186

theorem pass10x9x1 : verify book 64 [10,9,1] 1 28 plan10x9x1 = true := by decide +kernel

def plan10x9 : Plan :=
  .fork [plan10x9x9,plan10x9x8,plan10x9x7,plan10x9x6,plan10x9x5,plan10x9x4,plan10x9x3,plan10x9x2,plan10x9x1]

theorem pass10x9 : start book 10 9 plan10x9 = true := by
  refine verify_fork (by decide) ?_
  refine branches_step ?_ ?_
  · exact pass10x9x9
  refine branches_step ?_ ?_
  · exact pass10x9x8
  refine branches_step ?_ ?_
  · exact pass10x9x7
  refine branches_step ?_ ?_
  · exact pass10x9x6
  refine branches_step ?_ ?_
  · exact pass10x9x5
  refine branches_step ?_ ?_
  · exact pass10x9x4
  refine branches_step ?_ ?_
  · exact pass10x9x3
  refine branches_step ?_ ?_
  · exact pass10x9x2
  refine branches_step ?_ ?_
  · exact pass10x9x1
  exact branches_done

#print axioms pass10x9
end
end KiwiLean.S0047.FiniteCore.Prefix.FortyEight
