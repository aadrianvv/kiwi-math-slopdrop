import KiwiLean.S0047.FinitePrefixBranches
import KiwiLean.S0047.FinitePrefix46Book

namespace KiwiLean.S0047.FiniteCore.Prefix.FortySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan7x6x6x6 : Plan :=
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 7 (.leaf 190) (.link 4 (.leaf 16) (.leaf 27))) (.link 4 (.leaf 16) (.leaf 27))) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 171) (.link 5 (.leaf 47) (.leaf 178))) (.leaf 32)) (.leaf 0))],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 171) (.leaf 179)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 0))]]],
  .fork [.unit (.link 0 (.link 10 (.link 7 (.leaf 190) (.link 4 (.leaf 27) (.leaf 32))) (.link 4 (.leaf 9) (.leaf 32))) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 7 (.leaf 190) (.link 4 (.leaf 32) (.leaf 47))) (.link 4 (.leaf 9) (.leaf 16))) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 173) (.leaf 198)) (.link 4 (.leaf 9) (.leaf 16))) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 181) (.leaf 190)) (.link 4 (.leaf 9) (.leaf 92))) (.leaf 0))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 7 (.link 6 (.leaf 358) (.leaf 185)) (.leaf 276)) (.leaf 16)) (.leaf 0))]]]],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 7 (.leaf 191) (.link 4 (.leaf 27) (.leaf 32))) (.link 4 (.leaf 9) (.leaf 32))) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 174) (.leaf 198)) (.link 4 (.leaf 9) (.leaf 16))) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 7 (.leaf 190) (.link 4 (.leaf 9) (.leaf 92))) (.link 4 (.leaf 9) (.leaf 32))) (.leaf 0))]],
  .fork [.fork [.unit (.link 0 (.link 0 (.leaf 151) (.link 6 (.leaf 47) (.link 0 (.leaf 109) (.leaf 185)))) (.leaf 0))],
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 6 (.link 0 (.leaf 108) (.link 3 (.leaf 9) (.leaf 47))) (.leaf 9)) (.link 5 (.leaf 9) (.leaf 59))),
  .fork [.unit (.link 0 (.link 0 (.leaf 151) (.link 6 (.leaf 47) (.link 0 (.leaf 109) (.link 3 (.leaf 9) (.leaf 27))))) (.leaf 0))],
  .rank],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 275) (.leaf 92)) (.leaf 345)) (.leaf 16)) (.leaf 9)),
  .rank],.rank],.rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 170) (.leaf 32)) (.link 4 (.leaf 27) (.link 0 (.leaf 32) (.leaf 32)))) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 7 (.leaf 190) (.link 4 (.leaf 32) (.leaf 47))) (.link 4 (.leaf 6) (.leaf 32))) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 173) (.leaf 198)) (.link 4 (.leaf 6) (.leaf 32))) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 7 (.leaf 190) (.link 4 (.leaf 16) (.leaf 27))) (.link 4 (.leaf 6) (.leaf 92))) (.leaf 0))]],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 171) (.leaf 180)) (.link 4 (.leaf 16) (.leaf 92))) (.leaf 0))],
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 198) (.leaf 9)) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 6)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 170) (.leaf 32)) (.leaf 9)) (.link 4 (.leaf 32) (.leaf 92))) (.leaf 0))]],
  .fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 175) (.leaf 198)) (.link 4 (.leaf 9) (.leaf 16))) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 156) (.link 6 (.leaf 92) (.link 3 (.leaf 27) (.leaf 47)))) (.leaf 9)) (.leaf 0))],
  .rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 5 (.leaf 176) (.leaf 92)) (.link 5 (.leaf 6) (.link 0 (.leaf 9) (.leaf 109)))) (.leaf 0)),
  .rank],.rank],.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 8 (.link 6 (.leaf 198) (.leaf 9)) (.link 4 (.leaf 9) (.leaf 92))) (.leaf 6)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 8 (.leaf 170) (.link 7 (.link 4 (.leaf 0) (.leaf 92)) (.link 4 (.leaf 9) (.leaf 92)))) (.leaf 9)),
  .rank],.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.leaf 104) (.link 6 (.leaf 32) (.link 0 (.leaf 47) (.link 3 (.leaf 47) (.leaf 47))))) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.leaf 113) (.link 6 (.leaf 47) (.link 0 (.leaf 109) (.link 3 (.leaf 27) (.leaf 27))))) (.leaf 0))],
  .rank],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 7 (.leaf 199) (.link 4 (.leaf 92) (.leaf 101))) (.leaf 16)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 10 (.link 7 (.leaf 190) (.link 4 (.leaf 6) (.leaf 92))) (.link 4 (.leaf 6) (.leaf 92))) (.leaf 0)),
  .rank],.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 113) (.link 0 (.leaf 92) (.link 3 (.leaf 9) (.leaf 47)))) (.leaf 92)) (.leaf 0)),
  .rank],.rank,.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 0 (.link 4 (.leaf 210) (.leaf 92)) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 6)) (.leaf 6)),
  .rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.leaf 154) (.link 7 (.leaf 32) (.link 0 (.leaf 47) (.link 4 (.leaf 27) (.leaf 32))))) (.leaf 0))],
  .fork [.unit (.link 0 (.link 7 (.link 8 (.link 4 (.leaf 256) (.leaf 32)) (.link 3 (.leaf 4) (.leaf 47))) (.leaf 27)) (.leaf 16)),
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 142) (.link 3 (.leaf 27) (.leaf 27))) (.leaf 92)) (.leaf 32)) (.leaf 0))]],
  .fork [.unit (.link 0 (.link 10 (.link 7 (.link 6 (.leaf 198) (.leaf 4)) (.link 4 (.leaf 16) (.leaf 47))) (.leaf 16)) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 6 (.leaf 167) (.leaf 27)) (.link 5 (.leaf 176) (.leaf 92))) (.leaf 0))],
  .rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 142) (.leaf 178)) (.leaf 92)) (.leaf 92)) (.leaf 0)),
  .rank],.rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 10 (.leaf 105) (.link 6 (.leaf 32) (.link 0 (.leaf 47) (.link 3 (.leaf 47) (.leaf 47))))) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.link 7 (.link 7 (.leaf 154) (.link 4 (.leaf 32) (.leaf 47))) (.leaf 92)) (.leaf 9)) (.leaf 0))],
  .rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 139) (.link 6 (.leaf 92) (.link 3 (.leaf 47) (.leaf 47)))) (.leaf 9)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 10 (.link 6 (.leaf 193) (.leaf 92)) (.link 5 (.leaf 109) (.leaf 102))) (.leaf 0)),
  .rank],.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 114) (.link 0 (.leaf 92) (.link 3 (.leaf 9) (.leaf 47)))) (.leaf 92)) (.leaf 0)),
  .rank],.rank,.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 6 (.leaf 180) (.leaf 198)) (.link 5 (.leaf 4) (.leaf 59))) (.leaf 0)),
  .route 20,.route 20,.route 20],
  .fork [.fork [.unit (.link 0 (.link 8 (.leaf 142) (.link 7 (.leaf 92) (.link 4 (.leaf 92) (.leaf 258)))) (.leaf 6)),
  .rank],.route 20,.route 20],.rank,.rank],.route 11,.route 11,.route 11],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.link 6 (.leaf 28) (.link 0 (.leaf 47) (.link 3 (.leaf 47) (.leaf 47)))) (.leaf 109)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 8 (.leaf 172) (.link 6 (.leaf 32) (.link 4 (.leaf 4) (.leaf 92)))) (.leaf 258)),
  .rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 4 (.leaf 31) (.leaf 92)) (.link 7 (.leaf 4) (.link 0 (.leaf 92) (.link 5 (.leaf 4) (.leaf 109))))),
  .rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank,.rank],.rank,.route 14,.route 14],.rank,.route 4,
  .route 4]

theorem pass7x6x6x6 : verify book 63 [7,6,6,6] 6 21 plan7x6x6x6 = true := by decide +kernel

def plan7x6x6x5 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.leaf 199) (.link 5 (.leaf 27) (.link 0 (.leaf 32) (.link 3 (.leaf 1) (.leaf 27))))) (.leaf 0)),
  .fork [.unit (.link 0 (.link 10 (.link 6 (.leaf 195) (.leaf 92)) (.link 5 (.leaf 32) (.link 3 (.leaf 1) (.leaf 27)))) (.leaf 0))]],
  .fork [.unit (.link 0 (.link 10 (.leaf 106) (.link 6 (.leaf 32) (.link 0 (.leaf 47) (.link 3 (.leaf 47) (.leaf 47))))) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.leaf 115) (.link 6 (.leaf 47) (.link 0 (.leaf 109) (.link 3 (.leaf 27) (.leaf 27))))) (.leaf 0))],
  .rank],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 7 (.leaf 199) (.link 4 (.leaf 103) (.leaf 92))) (.leaf 16)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 10 (.link 7 (.link 6 (.leaf 369) (.leaf 185)) (.leaf 92)) (.leaf 32)) (.leaf 0)),
  .rank],.rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 5 (.link 0 (.leaf 108) (.leaf 47)) (.leaf 47)) (.link 3 (.leaf 1) (.leaf 47))) (.leaf 9)),
  .route 21,.route 21,.route 21],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 115) (.link 0 (.leaf 92) (.link 3 (.leaf 9) (.leaf 47)))) (.leaf 92)) (.leaf 0)),
  .rank],.route 21,.route 21],.rank,.rank],.route 13,.route 13,.route 13],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 199) (.link 5 (.leaf 92) (.link 3 (.leaf 1) (.leaf 47)))) (.leaf 6)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 6 (.link 0 (.leaf 183) (.leaf 92)) (.leaf 1)) (.link 4 (.leaf 32) (.leaf 92))) (.leaf 0)),
  .rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 5 (.leaf 305) (.leaf 109)) (.link 6 (.leaf 92) (.link 4 (.leaf 1) (.leaf 280)))),
  .rank,.rank],.rank,.rank],.rank,.rank],.rank,.route 13,.route 13],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 6 (.leaf 17) (.link 3 (.leaf 47) (.leaf 47))) (.leaf 109)) (.leaf 92)) (.leaf 0)),
  .rank],
  .fork [.unit (.link 0 (.link 6 (.link 0 (.link 4 (.leaf 275) (.leaf 1)) (.leaf 109)) (.leaf 4)) (.link 5 (.leaf 27) (.leaf 109))),
  .rank,.rank],.rank,.rank],.rank,.rank,.rank],.rank,.route 13,.route 13],.rank,.rank,.rank],.rank,.rank,
  .route 4]

theorem pass7x6x6x5 : verify book 63 [7,6,6,5] 5 22 plan7x6x6x5 = true := by decide +kernel

def plan7x6x6x4 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 5 (.leaf 306) (.leaf 109)) (.link 6 (.leaf 92) (.link 4 (.leaf 1) (.leaf 280)))),
  .rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.route 13,.route 13],.rank,.route 6,.route 6],.rank,
  .route 3,
  .route 3]

theorem pass7x6x6x4 : verify book 63 [7,6,6,4] 4 23 plan7x6x6x4 = true := by decide +kernel

def plan7x6x6x3 : Plan :=
  .rank

theorem pass7x6x6x3 : verify book 63 [7,6,6,3] 3 24 plan7x6x6x3 = true := by decide +kernel

def plan7x6x6x2 : Plan :=
  .rank

theorem pass7x6x6x2 : verify book 63 [7,6,6,2] 2 25 plan7x6x6x2 = true := by decide +kernel

def plan7x6x6x1 : Plan :=
  .rank

theorem pass7x6x6x1 : verify book 63 [7,6,6,1] 1 26 plan7x6x6x1 = true := by decide +kernel

def plan7x6x6 : Plan :=
  .fork [plan7x6x6x6,plan7x6x6x5,plan7x6x6x4,plan7x6x6x3,plan7x6x6x2,plan7x6x6x1]

theorem pass7x6x6 : verify book 64 [7,6,6] 6 27 plan7x6x6 = true := by
  refine verify_fork (by decide) ?_
  refine branches_step ?_ ?_
  · exact pass7x6x6x6
  refine branches_step ?_ ?_
  · exact pass7x6x6x5
  refine branches_step ?_ ?_
  · exact pass7x6x6x4
  refine branches_step ?_ ?_
  · exact pass7x6x6x3
  refine branches_step ?_ ?_
  · exact pass7x6x6x2
  refine branches_step ?_ ?_
  · exact pass7x6x6x1
  exact branches_done

def plan7x6x5 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 10 (.leaf 107) (.link 6 (.leaf 32) (.link 0 (.leaf 47) (.link 3 (.leaf 47) (.leaf 47))))) (.leaf 0)),
  .fork [.unit (.link 0 (.link 0 (.leaf 116) (.link 6 (.leaf 47) (.link 0 (.leaf 109) (.link 3 (.leaf 27) (.leaf 27))))) (.leaf 0))],
  .rank],
  .fork [.unit (.link 0 (.leaf 108) (.link 6 (.leaf 49) (.link 0 (.leaf 47) (.link 3 (.leaf 47) (.leaf 47))))),
  .route 22,.route 22,.route 22],
  .fork [.fork [.unit (.link 0 (.link 10 (.link 6 (.leaf 144) (.link 5 (.leaf 47) (.leaf 178))) (.leaf 109)) (.leaf 0)),
  .rank],.route 22,.route 22],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 7 (.leaf 141) (.link 6 (.leaf 92) (.link 3 (.leaf 47) (.leaf 47)))) (.leaf 9)) (.leaf 0))],
  .fork [.unit (.link 0 (.link 0 (.link 6 (.leaf 116) (.link 0 (.leaf 92) (.link 3 (.leaf 9) (.leaf 47)))) (.leaf 92)) (.leaf 0)),
  .rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 0 (.link 4 (.leaf 321) (.leaf 92)) (.link 6 (.leaf 165) (.leaf 92))) (.leaf 0)),
  .rank,.rank],.route 22,.route 22],.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 6 (.link 6 (.leaf 18) (.link 3 (.leaf 47) (.leaf 47))) (.leaf 109)) (.leaf 92)) (.leaf 0)),
  .rank],
  .fork [.unit (.link 0 (.link 0 (.link 4 (.leaf 321) (.leaf 92)) (.link 6 (.leaf 166) (.leaf 92))) (.leaf 0)),
  .rank,.rank],.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 5 (.link 0 (.leaf 153) (.leaf 109)) (.leaf 4)) (.link 5 (.leaf 47) (.leaf 109))) (.leaf 0)),
  .rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.route 7,.route 7],.rank,.rank,
  .route 4],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 0 (.link 4 (.leaf 321) (.leaf 92)) (.link 6 (.leaf 168) (.leaf 92))) (.leaf 0)),
  .rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.route 13,.route 13],.rank,.route 37,.route 37],
  .rank,.route 29,.route 29],.rank,.rank,
  .route 26]

theorem pass7x6x5 : verify book 64 [7,6,5] 5 28 plan7x6x5 = true := by decide +kernel

def plan7x6x4 : Plan :=
  .fork [.rank,.route 1,.route 1,
  .route 1]

theorem pass7x6x4 : verify book 64 [7,6,4] 4 29 plan7x6x4 = true := by decide +kernel

def plan7x6x3 : Plan :=
  .fork [.rank,.route 1,
  .route 1]

theorem pass7x6x3 : verify book 64 [7,6,3] 3 30 plan7x6x3 = true := by decide +kernel

def plan7x6x2 : Plan :=
  .route 0

theorem pass7x6x2 : verify book 64 [7,6,2] 2 31 plan7x6x2 = true := by decide +kernel

def plan7x6x1 : Plan :=
  .route 0

theorem pass7x6x1 : verify book 64 [7,6,1] 1 32 plan7x6x1 = true := by decide +kernel

def plan7x6 : Plan :=
  .fork [plan7x6x6,plan7x6x5,plan7x6x4,plan7x6x3,plan7x6x2,plan7x6x1]

theorem pass7x6 : start book 7 6 plan7x6 = true := by
  refine verify_fork (by decide) ?_
  refine branches_step ?_ ?_
  · exact pass7x6x6
  refine branches_step ?_ ?_
  · exact pass7x6x5
  refine branches_step ?_ ?_
  · exact pass7x6x4
  refine branches_step ?_ ?_
  · exact pass7x6x3
  refine branches_step ?_ ?_
  · exact pass7x6x2
  refine branches_step ?_ ?_
  · exact pass7x6x1
  exact branches_done

#print axioms pass7x6
end
end KiwiLean.S0047.FiniteCore.Prefix.FortySix
