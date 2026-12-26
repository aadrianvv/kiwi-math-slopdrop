import KiwiLean.S0047.FinitePrefix46Book

namespace KiwiLean.S0047.FiniteCore.Prefix.FortySix
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape Twist Pieces
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def plan6x6 : Plan :=
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.leaf 385) (.link 7 (.leaf 32) (.link 4 (.leaf 27) (.leaf 32)))) (.leaf 27)),
  .fork [.unit (.link 0 (.leaf 382) (.link 7 (.leaf 32) (.link 0 (.leaf 47) (.link 4 (.leaf 16) (.leaf 27)))))],
  .fork [.unit (.link 0 (.link 6 (.leaf 179) (.leaf 47)) (.link 5 (.leaf 59) (.leaf 379))),
  .fork [.unit (.link 0 (.link 6 (.leaf 181) (.leaf 173)) (.link 5 (.leaf 27) (.leaf 109)))]],
  .fork [.fork [.fork [.unit (.link 0 (.link 7 (.leaf 378) (.link 6 (.leaf 16) (.leaf 184))) (.leaf 276))]]]],
  .fork [.unit (.link 0 (.link 8 (.leaf 387) (.link 7 (.leaf 32) (.link 4 (.leaf 27) (.leaf 32)))) (.leaf 27)),
  .fork [.unit (.link 0 (.leaf 367) (.link 7 (.leaf 32) (.link 0 (.leaf 47) (.link 4 (.leaf 27) (.leaf 32)))))],
  .fork [.unit (.link 0 (.link 7 (.leaf 358) (.link 7 (.leaf 47) (.link 4 (.leaf 16) (.leaf 47)))) (.leaf 32)),
  .fork [.unit (.link 0 (.link 6 (.leaf 181) (.leaf 174)) (.link 5 (.leaf 27) (.leaf 109)))]],
  .fork [.fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 385) (.link 4 (.leaf 16) (.leaf 47))) (.leaf 92)) (.leaf 9))],
  .rank],.rank],.fork [.fork [.unit (.link 0 (.leaf 199) (.link 5 (.link 0 (.leaf 151) (.leaf 32)) (.leaf 27))),
  .fork [.unit (.link 0 (.link 6 (.leaf 182) (.leaf 174)) (.link 5 (.leaf 27) (.leaf 109)))]],
  .fork [.unit (.link 0 (.link 7 (.leaf 398) (.link 5 (.leaf 47) (.leaf 400))) (.leaf 16)),
  .fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 371) (.link 5 (.leaf 47) (.leaf 109))) (.leaf 27)) (.leaf 9))],
  .rank],.fork [.fork [.unit (.link 0 (.link 4 (.leaf 358) (.leaf 92)) (.link 7 (.leaf 92) (.leaf 373))),.rank],
  .rank],.rank],
  .fork [.fork [.fork [.unit (.link 0 (.leaf 199) (.link 5 (.link 0 (.leaf 151) (.leaf 92)) (.leaf 9)))],
  .fork [.unit (.link 0 (.link 4 (.leaf 318) (.leaf 92)) (.link 7 (.leaf 187) (.leaf 92))),.rank],.rank],.rank,
  .rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.leaf 368) (.link 7 (.leaf 32) (.link 0 (.leaf 47) (.link 4 (.leaf 27) (.leaf 32)))))],
  .fork [.unit (.link 0 (.link 7 (.leaf 325) (.link 7 (.leaf 47) (.link 4 (.leaf 32) (.leaf 47)))) (.leaf 32)),
  .fork [.unit (.link 0 (.link 8 (.link 6 (.leaf 156) (.link 3 (.leaf 27) (.leaf 27))) (.leaf 109)) (.leaf 27))]],
  .fork [.unit (.link 0 (.link 6 (.leaf 179) (.leaf 47)) (.link 5 (.leaf 59) (.leaf 380))),
  .fork [.unit (.link 0 (.leaf 162) (.link 5 (.leaf 47) (.link 0 (.leaf 109) (.leaf 178))))],.rank],
  .fork [.fork [.unit (.link 0 (.link 4 (.leaf 319) (.leaf 92)) (.link 7 (.leaf 186) (.leaf 92))),.rank],.rank],
  .rank],.fork [.fork [.unit (.link 0 (.link 6 (.leaf 162) (.leaf 198)) (.link 5 (.leaf 9) (.leaf 59))),
  .fork [.unit (.link 0 (.link 6 (.leaf 183) (.leaf 174)) (.link 5 (.leaf 27) (.leaf 109)))],.rank],
  .fork [.fork [.unit (.link 0 (.leaf 271) (.link 7 (.leaf 109) (.link 6 (.leaf 16) (.link 3 (.leaf 47) (.leaf 47)))))],
  .fork [.unit (.link 0 (.link 7 (.link 7 (.leaf 338) (.link 4 (.leaf 9) (.leaf 92))) (.leaf 92)) (.leaf 32)),
  .rank],.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.leaf 300) (.link 7 (.leaf 92) (.link 4 (.leaf 47) (.leaf 92)))) (.leaf 9)),
  .rank],.rank,.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 6 (.leaf 180) (.leaf 47)) (.link 5 (.leaf 59) (.leaf 380))),
  .fork [.unit (.link 0 (.leaf 113) (.link 7 (.leaf 32) (.link 0 (.leaf 47) (.link 4 (.leaf 47) (.leaf 92)))))],
  .fork [.unit (.link 0 (.link 4 (.leaf 359) (.leaf 92)) (.link 7 (.leaf 92) (.leaf 374))),.rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 4 (.leaf 319) (.leaf 92)) (.link 7 (.leaf 188) (.leaf 92))),.rank],.rank,
  .rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 8 (.leaf 401) (.link 4 (.leaf 92) (.leaf 92))) (.leaf 9)) (.leaf 6)),
  .rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 7 (.leaf 326) (.link 7 (.leaf 47) (.link 4 (.leaf 32) (.leaf 47)))) (.leaf 32)),
  .fork [.unit (.link 0 (.link 7 (.link 7 (.leaf 154) (.link 4 (.leaf 27) (.leaf 32))) (.leaf 92)) (.leaf 32))]],
  .fork [.unit (.link 0 (.link 6 (.leaf 193) (.leaf 198)) (.link 5 (.leaf 4) (.leaf 59))),
  .fork [.unit (.link 0 (.link 6 (.link 0 (.leaf 139) (.link 3 (.leaf 27) (.leaf 27))) (.leaf 47)) (.leaf 109))],
  .rank],.fork [.fork [.unit (.link 0 (.leaf 163) (.link 5 (.leaf 47) (.link 0 (.leaf 109) (.leaf 178))))],
  .fork [.unit (.link 0 (.link 8 (.leaf 383) (.link 6 (.leaf 109) (.leaf 185))) (.leaf 27)),.rank],.rank],.rank,
  .rank],.fork [.fork [.unit (.link 0 (.link 6 (.leaf 194) (.leaf 198)) (.link 5 (.leaf 4) (.leaf 59))),
  .fork [.unit (.link 0 (.link 0 (.leaf 154) (.link 5 (.leaf 47) (.link 0 (.leaf 47) (.leaf 109)))) (.leaf 9))],
  .fork [.unit (.link 0 (.link 7 (.link 7 (.leaf 154) (.link 4 (.leaf 9) (.leaf 92))) (.leaf 92)) (.leaf 32)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 8 (.leaf 142) (.link 7 (.leaf 92) (.link 4 (.leaf 47) (.leaf 92)))) (.leaf 9)),
  .rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 4 (.leaf 318) (.leaf 92)) (.link 7 (.leaf 189) (.leaf 92))),.rank,
  .rank],.rank,.rank],.rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 6 (.leaf 198) (.leaf 4)) (.link 5 (.leaf 47) (.leaf 109))) (.leaf 6))],
  .fork [.unit (.link 0 (.link 7 (.leaf 64) (.link 0 (.leaf 92) (.link 4 (.leaf 32) (.leaf 47)))) (.leaf 92)),
  .rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 4 (.leaf 319) (.leaf 92)) (.link 7 (.leaf 189) (.leaf 92))),.rank,.rank],
  .rank,.rank],.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 7 (.link 6 (.leaf 28) (.link 3 (.leaf 47) (.leaf 47))) (.leaf 109)) (.leaf 92)),
  .rank],.fork [.unit (.link 0 (.link 7 (.leaf 377) (.leaf 397)) (.link 4 (.leaf 32) (.leaf 92))),.rank,.rank],
  .rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.route 14,.route 14],.rank,.route 4,.route 4],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.leaf 199) (.link 5 (.link 0 (.leaf 152) (.leaf 32)) (.leaf 27))),
  .fork [.unit (.link 0 (.link 6 (.link 0 (.leaf 140) (.link 3 (.leaf 27) (.leaf 27))) (.leaf 47)) (.leaf 109))],
  .rank],.fork [.unit (.link 0 (.link 4 (.leaf 307) (.leaf 47)) (.link 7 (.leaf 59) (.leaf 408))),
  .fork [.unit (.link 0 (.link 7 (.leaf 199) (.link 5 (.leaf 92) (.link 3 (.leaf 1) (.leaf 27)))) (.leaf 16))],
  .fork [.unit (.link 0 (.link 7 (.leaf 360) (.leaf 197)) (.link 4 (.leaf 16) (.leaf 92))),.rank],.rank],
  .fork [.fork [.unit (.link 0 (.leaf 164) (.link 5 (.leaf 47) (.link 0 (.leaf 109) (.leaf 178)))),.rank],.rank,
  .rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 6 (.leaf 237) (.link 0 (.leaf 47) (.link 3 (.leaf 47) (.leaf 47)))) (.leaf 109))],
  .fork [.unit (.link 0 (.link 8 (.link 7 (.leaf 369) (.link 4 (.leaf 32) (.leaf 47))) (.leaf 92)) (.leaf 9)),
  .rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 4 (.leaf 360) (.leaf 92)) (.link 7 (.leaf 92) (.leaf 373))),.rank,.rank],
  .rank,.rank],.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 7 (.link 6 (.leaf 29) (.link 3 (.leaf 47) (.leaf 47))) (.leaf 109)) (.leaf 92)),
  .rank],.fork [.unit (.link 0 (.link 4 (.leaf 360) (.leaf 92)) (.link 7 (.leaf 92) (.leaf 374))),.rank,.rank],
  .rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 4 (.leaf 360) (.leaf 92)) (.link 7 (.leaf 92) (.leaf 375))),
  .rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.route 4],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 4 (.leaf 360) (.leaf 92)) (.link 7 (.leaf 92) (.leaf 376))),
  .rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.route 16,.route 16],.rank,.route 6,.route 6],
  .rank,.route 3,.route 3],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 6 (.link 0 (.leaf 141) (.leaf 47)) (.leaf 47)) (.leaf 409)),
  .fork [.unit (.link 0 (.link 8 (.link 6 (.leaf 87) (.link 3 (.leaf 47) (.leaf 47))) (.leaf 109)) (.leaf 27))],
  .fork [.unit (.link 0 (.link 8 (.link 6 (.leaf 341) (.link 3 (.leaf 27) (.leaf 27))) (.leaf 109)) (.leaf 27)),
  .rank],.rank],
  .fork [.fork [.unit (.link 0 (.link 6 (.leaf 49) (.link 0 (.leaf 47) (.link 3 (.leaf 47) (.leaf 47)))) (.leaf 109))],
  .fork [.unit (.link 0 (.link 6 (.leaf 144) (.link 6 (.leaf 47) (.leaf 402))) (.leaf 109)),.rank],.rank,.rank],
  .fork [.fork [.unit (.link 0 (.link 4 (.leaf 321) (.leaf 92)) (.link 7 (.leaf 186) (.leaf 92))),.rank,.rank],
  .rank,.rank],.rank,.rank],
  .fork [.fork [.fork [.unit (.link 0 (.link 8 (.link 6 (.leaf 144) (.link 3 (.leaf 47) (.leaf 47))) (.leaf 109)) (.leaf 9)),
  .rank],.fork [.unit (.link 0 (.link 4 (.leaf 321) (.leaf 92)) (.link 7 (.leaf 187) (.leaf 92))),.rank,.rank],
  .rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.unit (.link 0 (.link 4 (.leaf 321) (.leaf 92)) (.link 7 (.leaf 188) (.leaf 92))),
  .rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],
  .fork [.fork [.fork [.fork [.fork [.unit (.link 0 (.link 4 (.leaf 321) (.leaf 92)) (.link 7 (.leaf 189) (.leaf 92))),
  .rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.rank,.rank],.rank,.route 7,.route 7],.rank,
  .rank,.route 4],.rank,.rank,.rank,.rank],.fork [.rank,.rank,.rank,.rank],.fork [.rank,.rank,.rank],.route 0,
  .route 0]

theorem pass6x6 : start book 6 6 plan6x6 = true := by decide +kernel

def plan7x1 : Plan :=
  .fork [.fork [.rank]]

theorem pass7x1 : start book 7 1 plan7x1 = true := by decide +kernel

def plan7x2 : Plan :=
  .fork [.fork [.rank,.rank],
  .fork [.rank]]

theorem pass7x2 : start book 7 2 plan7x2 = true := by decide +kernel

def plan7x3 : Plan :=
  .fork [.fork [.rank,.rank,.route 2],.fork [.rank,.route 25],
  .fork [.rank]]

theorem pass7x3 : start book 7 3 plan7x3 = true := by decide +kernel

def plan7x4 : Plan :=
  .fork [.fork [.rank,.rank,.route 2,.route 2],.fork [.rank,.route 25,.route 2],.fork [.rank,.route 1],
  .route 24]

theorem pass7x4 : start book 7 4 plan7x4 = true := by decide +kernel

#print axioms pass7x4
end
end KiwiLean.S0047.FiniteCore.Prefix.FortySix
