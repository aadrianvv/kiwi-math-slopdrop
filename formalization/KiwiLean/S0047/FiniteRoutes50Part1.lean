import KiwiLean.S0047.FiniteRoutes50Part0

namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem route50x100 : Reach 40 [9,5,3,3,2,2,2,2] := by
  have H0 := Route.step (v:=[9,8,7,4,2,1]) (y:=[9]) (Route.start 12)
    routeAtom333x9 routeMove50x28 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,7,6,4,2,2,1,1]) (y:=[9,5,2,2]) H0
    routeAtom621x522 routeMove50x29 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,1]) (y:=[9,5,3,2,2,2,2]) H1
    routeAtom43x322 routeMove50x30 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,5,3,3,2,2,2,2]) H2
    routeAtom21x3 routeMove50x31 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x101 : Reach 40 [9,5,4,3,2,2,2,1] := by
  have H0 := Route.step (v:=[9,8,7,4,2,1]) (y:=[9]) (Route.start 12)
    routeAtom333x9 routeMove50x28 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,7,6,4,2,2,1,1]) (y:=[9,5,2,2]) H0
    routeAtom621x522 routeMove50x29 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,1]) (y:=[9,5,4,3,2,2]) H1
    routeAtom43x43 routeMove50x30 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,5,4,3,2,2,2,1]) H2
    routeAtom21x21 routeMove50x31 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x68 : ([9,8,7,4,2,1]++[4,3,1]).Perm [9,8,7,4,4,3,2,1,1] ∨ ShortTurn ([9,8,7,4,2,1]++[4,3,1]) [9,8,7,4,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route50x102 : Reach 40 [9,6,3,2,2,2,2,2] := by
  have H0 := Route.step (v:=[9,8,7,4,2,1]) (y:=[9]) (Route.start 12)
    routeAtom333x9 routeMove50x28 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,7,4,4,3,2,1,1]) (y:=[9,6,2]) H0
    routeAtom431x62 routeMove50x68 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,1]) (y:=[9,6,2,2,2,2,2]) H1
    routeAtom62x2222 routeMove50x62 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,3,2,2,2,2,2]) H2
    routeAtom21x3 routeMove50x31 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x69 : ([9,8,7,4,2,1]++[6,3]).Perm [9,8,7,6,4,3,2,1] ∨ ShortTurn ([9,8,7,4,2,1]++[6,3]) [9,8,7,6,4,3,2,1] :=
  Or.inl (by decide +kernel)

theorem routeMove50x70 : ([9,8,7,6,4,3,2,1]++[4,2,1]).Perm [11,9,7,6,4,4,3,2,1] ∨ ShortTurn ([9,8,7,6,4,3,2,1]++[4,2,1]) [11,9,7,6,4,4,3,2,1] :=
  Or.inr (by decide +kernel)

theorem route50x103 : Reach 40 [9,6,3,3,2,2,2,1] := by
  have H0 := Route.step (v:=[9,8,7,4,2,1]) (y:=[9]) (Route.start 12)
    routeAtom333x9 routeMove50x28 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,7,6,4,3,2,1]) (y:=[9,3,2,2,2]) H0
    routeAtom63x3222 routeMove50x69 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,1]) (y:=[9,6,3,2,2,2,1]) H1
    routeAtom421x61 routeMove50x70 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,3,3,2,2,2,1]) H2
    routeAtom21x3 routeMove50x31 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x104 : Reach 40 [9,6,4,3,2,2,1,1] := by
  have H0 := Route.step (v:=[9,8,7,4,2,1]) (y:=[9]) (Route.start 12)
    routeAtom333x9 routeMove50x28 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,7,6,4,3,2,1]) (y:=[9,4,2,2,1]) H0
    routeAtom63x4221 routeMove50x69 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,1]) (y:=[9,6,4,2,2,1,1]) H1
    routeAtom421x61 routeMove50x70 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,4,3,2,2,1,1]) H2
    routeAtom21x3 routeMove50x31 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x71 : ([6,4,3,2,1,1]++[4,3,2]).Perm [9,7,5,3,1,1] ∨ ShortTurn ([6,4,3,2,1,1]++[4,3,2]) [9,7,5,3,1,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x72 : ([9,7,5,3,1,1]++[5,2,2]).Perm [9,7,5,5,3,2,2,1,1] ∨ ShortTurn ([9,7,5,3,1,1]++[5,2,2]) [9,7,5,5,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem routeMove50x73 : ([9,7,5,5,3,2,2,1,1]++[4,4]).Perm [11,9,7,6,4,2,2,1,1] ∨ ShortTurn ([9,7,5,5,3,2,2,1,1]++[4,4]) [11,9,7,6,4,2,2,1,1] :=
  Or.inr (by decide +kernel)

theorem route50x105 : Reach 40 [6,6,4,4,4,3,3,3] := by
  have H0 := Route.step (v:=[9,7,5,3,1,1]) (y:=[6,3]) (Route.start 7)
    routeAtom432x63 routeMove50x71 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,5,3,2,2,1,1]) (y:=[6,6,3,3]) H0
    routeAtom522x63 routeMove50x72 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,2,1,1]) (y:=[6,6,4,4,3,3]) H1
    routeAtom44x44 routeMove50x73 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,6,4,4,4,3,3,3]) H2
    routeAtom43x43 routeMove50x5 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x74 : ([6,4,3,2,1,1]++[3,3,3]).Perm [9,7,6,2,1,1] ∨ ShortTurn ([6,4,3,2,1,1]++[3,3,3]) [9,7,6,2,1,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x75 : ([9,7,6,2,1,1]++[4,3,2]).Perm [9,7,6,4,3,2,2,1,1] ∨ ShortTurn ([9,7,6,2,1,1]++[4,3,2]) [9,7,6,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem routeMove50x76 : ([9,7,6,4,3,2,2,1,1]++[5,4]).Perm [11,9,7,6,4,3,2,1,1] ∨ ShortTurn ([9,7,6,4,3,2,2,1,1]++[5,4]) [11,9,7,6,4,3,2,1,1] :=
  Or.inr (by decide +kernel)

theorem route50x106 : Reach 40 [9,6,4,4,3,3,3,1] := by
  have H0 := Route.step (v:=[9,7,6,2,1,1]) (y:=[9]) (Route.start 7)
    routeAtom333x9 routeMove50x74 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,4,3,2,2,1,1]) (y:=[9,6,3]) H0
    routeAtom432x63 routeMove50x75 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,2,1,1]) (y:=[9,6,4,4,3,1]) H1
    routeAtom54x441 routeMove50x76 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,4,4,3,3,3,1]) H2
    routeAtom42x33 routeMove50x1 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x77 : ([6,4,2,2,1,1]++[3,3,2]).Perm [9,7,4,2,1,1] ∨ ShortTurn ([6,4,2,2,1,1]++[3,3,2]) [9,7,4,2,1,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x78 : ([9,7,4,2,1,1]++[4,3,2]).Perm [9,7,4,4,3,2,2,1,1] ∨ ShortTurn ([9,7,4,2,1,1]++[4,3,2]) [9,7,4,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem routeMove50x79 : ([9,7,4,4,3,2,2,1,1]++[5,4]).Perm [11,9,7,6,3,2,2,1,1] ∨ ShortTurn ([9,7,4,4,3,2,2,1,1]++[5,4]) [11,9,7,6,3,2,2,1,1] :=
  Or.inr (by decide +kernel)

theorem route50x107 : Reach 40 [8,5,4,4,4,3,3,3] := by
  have H0 := Route.step (v:=[9,7,4,2,1,1]) (y:=[8]) (Route.start 6)
    routeAtom332x8 routeMove50x77 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,4,4,3,2,2,1,1]) (y:=[8,5,4]) H0
    routeAtom432x54 routeMove50x78 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,3,2,2,1,1]) (y:=[8,5,4,3,3,3]) H1
    routeAtom54x333 routeMove50x79 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,5,4,4,4,3,3,3]) H2
    routeAtom44x44 routeMove50x3 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x108 : Reach 40 [8,8,4,4,3,3,3,1] := by
  have H0 := Route.step (v:=[9,7,4,2,1,1]) (y:=[8]) (Route.start 6)
    routeAtom332x8 routeMove50x77 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,4,4,3,2,2,1,1]) (y:=[8,8,1]) H0
    routeAtom432x81 routeMove50x78 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,3,2,2,1,1]) (y:=[8,8,3,3,3,1]) H1
    routeAtom54x333 routeMove50x79 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,8,4,4,3,3,3,1]) H2
    routeAtom44x44 routeMove50x3 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x80 : ([5,4,3,2,1]++[4,4,1]).Perm [8,6,5,4,1] ∨ ShortTurn ([5,4,3,2,1]++[4,4,1]) [8,6,5,4,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x81 : ([8,6,5,4,1]++[5,3,1]).Perm [8,6,6,5,4,2,1,1] ∨ ShortTurn ([8,6,5,4,1]++[5,3,1]) [8,6,6,5,4,2,1,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x82 : ([8,6,6,5,4,2,1,1]++[4,3,2]).Perm [11,9,7,6,4,3,1,1] ∨ ShortTurn ([8,6,6,5,4,2,1,1]++[4,3,2]) [11,9,7,6,4,3,1,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x83 : ([11,9,7,6,4,3,1,1]++[4,2,2]).Perm [11,9,7,6,4,4,3,2,2,1,1] ∨ ShortTurn ([11,9,7,6,4,3,1,1]++[4,2,2]) [11,9,7,6,4,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route50x109 : Reach 40 [5,5,5,5,4,4,4,3] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,4,4]) H0
    routeAtom531x54 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[5,5,5,4,4,4]) H1
    routeAtom432x54 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[5,5,5,5,4,4,4,3]) H2
    routeAtom422x53 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x110 : Reach 40 [6,5,5,5,4,4,3,3] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,4,4]) H0
    routeAtom531x54 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[6,5,5,4,4,3]) H1
    routeAtom432x63 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,5,5,5,4,4,3,3]) H2
    routeAtom422x53 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x111 : Reach 40 [6,5,5,5,4,4,4,2] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,4,4]) H0
    routeAtom531x54 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[5,5,5,4,4,4]) H1
    routeAtom432x54 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,5,5,5,4,4,4,2]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x84 : ([5,4,3,2,1]++[4,2,2,1]).Perm [9,7,4,3,1] ∨ ShortTurn ([5,4,3,2,1]++[4,2,2,1]) [9,7,4,3,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x85 : ([9,7,4,3,1]++[4,4,1]).Perm [9,7,4,4,4,3,1,1] ∨ ShortTurn ([9,7,4,3,1]++[4,4,1]) [9,7,4,4,4,3,1,1] :=
  Or.inl (by decide +kernel)

theorem routeMove50x86 : ([9,7,4,4,4,3,1,1]++[5,2,2]).Perm [11,9,7,6,3,2,2,1,1] ∨ ShortTurn ([9,7,4,4,4,3,1,1]++[5,2,2]) [11,9,7,6,3,2,2,1,1] :=
  Or.inr (by decide +kernel)

theorem route50x112 : Reach 40 [6,6,5,4,4,4,3,3] := by
  have H0 := Route.step (v:=[9,7,4,3,1]) (y:=[5,4]) (Route.start 5)
    routeAtom4221x54 routeMove50x84 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,4,4,4,3,1,1]) (y:=[6,5,4,3]) H0
    routeAtom441x63 routeMove50x85 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,3,2,2,1,1]) (y:=[6,6,5,4,3,3]) H1
    routeAtom522x63 routeMove50x86 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,6,5,4,4,4,3,3]) H2
    routeAtom44x44 routeMove50x3 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x113 : Reach 40 [6,6,5,5,4,3,3,3] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,4,3]) H0
    routeAtom531x63 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[6,6,5,4,3,3]) H1
    routeAtom432x63 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,6,5,5,4,3,3,3]) H2
    routeAtom422x53 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x114 : Reach 40 [6,6,5,5,4,4,3,2] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,4,4]) H0
    routeAtom531x54 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[6,5,5,4,4,3]) H1
    routeAtom432x63 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,6,5,5,4,4,3,2]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x115 : Reach 40 [6,6,6,4,4,3,3,3] := by
  have H0 := Route.step (v:=[9,7,4,3,1]) (y:=[6,3]) (Route.start 5)
    routeAtom4221x63 routeMove50x84 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,4,4,4,3,1,1]) (y:=[6,6,3,3]) H0
    routeAtom441x63 routeMove50x85 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,3,2,2,1,1]) (y:=[6,6,6,3,3,3]) H1
    routeAtom522x63 routeMove50x86 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,6,6,4,4,3,3,3]) H2
    routeAtom44x44 routeMove50x3 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x116 : Reach 40 [6,6,6,5,4,3,3,2] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,4,3]) H0
    routeAtom531x63 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[6,6,5,4,3,3]) H1
    routeAtom432x63 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,6,6,5,4,3,3,2]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x117 : Reach 40 [6,6,6,6,3,3,3,2] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,6,3,3]) H0
    routeAtom531x63 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[6,6,6,3,3,3]) H1
    routeAtom432x63 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,6,6,6,3,3,3,2]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x118 : Reach 40 [7,5,5,5,4,4,3,2] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,4,4]) H0
    routeAtom531x54 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[7,5,5,4,4,2]) H1
    routeAtom432x72 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,5,5,5,4,4,3,2]) H2
    routeAtom422x53 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x119 : Reach 40 [7,5,5,5,4,4,4,1] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[7,1]) (Route.start 5)
    routeAtom332x71 routeMove50x32 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,5,3,2,2,1]) (y:=[7,5,4,1]) H0
    routeAtom441x54 routeMove50x33 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[7,5,5,4,4,1]) H1
    routeAtom441x54 routeMove50x34 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,5,5,5,4,4,4,1]) H2
    routeAtom432x54 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x120 : Reach 40 [7,6,5,5,4,3,3,2] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,4,3]) H0
    routeAtom531x63 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[7,6,5,4,3,2]) H1
    routeAtom432x72 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,6,5,5,4,3,3,2]) H2
    routeAtom422x53 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x121 : Reach 40 [7,6,5,5,4,4,2,2] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,4,4]) H0
    routeAtom531x54 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[7,5,5,4,4,2]) H1
    routeAtom432x72 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,6,5,5,4,4,2,2]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x122 : Reach 40 [7,6,5,5,4,4,3,1] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[7,1]) (Route.start 5)
    routeAtom332x71 routeMove50x32 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,5,3,2,2,1]) (y:=[7,5,4,1]) H0
    routeAtom441x54 routeMove50x33 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[7,5,5,4,4,1]) H1
    routeAtom441x54 routeMove50x34 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,6,5,5,4,4,3,1]) H2
    routeAtom432x63 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x123 : Reach 40 [7,6,6,5,3,3,3,2] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,6,3,3]) H0
    routeAtom531x63 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[7,6,6,3,3,2]) H1
    routeAtom432x72 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,6,6,5,3,3,3,2]) H2
    routeAtom422x53 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x124 : Reach 40 [7,6,6,5,4,3,2,2] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,4,3]) H0
    routeAtom531x63 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[7,6,5,4,3,2]) H1
    routeAtom432x72 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,6,6,5,4,3,2,2]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x125 : Reach 40 [7,6,6,5,4,3,3,1] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[7,1]) (Route.start 5)
    routeAtom332x71 routeMove50x32 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,5,3,2,2,1]) (y:=[7,5,4,1]) H0
    routeAtom441x54 routeMove50x33 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[7,6,5,4,3,1]) H1
    routeAtom441x63 routeMove50x34 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,6,6,5,4,3,3,1]) H2
    routeAtom432x63 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x126 : Reach 40 [7,6,6,6,3,3,2,2] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,6,3,3]) H0
    routeAtom531x63 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[7,6,6,3,3,2]) H1
    routeAtom432x72 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,6,6,6,3,3,2,2]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x127 : Reach 40 [7,6,6,6,3,3,3,1] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[7,1]) (Route.start 5)
    routeAtom332x71 routeMove50x32 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,5,3,2,2,1]) (y:=[7,6,3,1]) H0
    routeAtom441x63 routeMove50x33 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[7,6,6,3,3,1]) H1
    routeAtom441x63 routeMove50x34 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,6,6,6,3,3,3,1]) H2
    routeAtom432x63 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x87 : ([8,6,5,4,1]++[4,3,2]).Perm [8,6,5,4,4,3,2,1] ∨ ShortTurn ([8,6,5,4,1]++[4,3,2]) [8,6,5,4,4,3,2,1] :=
  Or.inl (by decide +kernel)

theorem route50x128 : Reach 40 [7,7,5,5,4,3,2,2] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[7,5,4,2]) H0
    routeAtom432x72 routeMove50x87 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[7,5,5,4,3,2]) H1
    routeAtom521x53 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,7,5,5,4,3,2,2]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x129 : Reach 40 [7,7,5,5,4,4,2,1] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[7,1]) (Route.start 5)
    routeAtom332x71 routeMove50x32 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,5,3,2,2,1]) (y:=[7,5,4,1]) H0
    routeAtom441x54 routeMove50x33 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[7,5,5,4,4,1]) H1
    routeAtom441x54 routeMove50x34 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,7,5,5,4,4,2,1]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x88 : ([5,4,3,2,1]++[3,3,2,1]).Perm [9,7,5,2,1] ∨ ShortTurn ([5,4,3,2,1]++[3,3,2,1]) [9,7,5,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x89 : ([9,7,5,2,1]++[4,4,1]).Perm [9,7,5,4,4,2,1,1] ∨ ShortTurn ([9,7,5,2,1]++[4,4,1]) [9,7,5,4,4,2,1,1] :=
  Or.inl (by decide +kernel)

theorem routeMove50x90 : ([9,7,5,4,4,2,1,1]++[4,3,2]).Perm [11,9,7,6,3,2,2,1,1] ∨ ShortTurn ([9,7,5,4,4,2,1,1]++[4,3,2]) [11,9,7,6,3,2,2,1,1] :=
  Or.inr (by decide +kernel)

theorem route50x130 : Reach 40 [7,7,6,4,4,3,2,2] := by
  have H0 := Route.step (v:=[9,7,5,2,1]) (y:=[7,2]) (Route.start 5)
    routeAtom3321x72 routeMove50x88 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,4,2,1,1]) (y:=[7,6,3,2]) H0
    routeAtom441x63 routeMove50x89 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,3,2,2,1,1]) (y:=[7,7,6,3,2,2]) H1
    routeAtom432x72 routeMove50x90 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,7,6,4,4,3,2,2]) H2
    routeAtom44x44 routeMove50x3 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x131 : Reach 40 [7,7,6,5,3,3,2,2] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[7,6,3,2]) H0
    routeAtom432x72 routeMove50x87 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[7,6,5,3,3,2]) H1
    routeAtom521x53 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,7,6,5,3,3,2,2]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x132 : Reach 40 [7,7,6,5,4,3,2,1] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[7,1]) (Route.start 5)
    routeAtom332x71 routeMove50x32 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,5,3,2,2,1]) (y:=[7,5,4,1]) H0
    routeAtom441x54 routeMove50x33 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[7,6,5,4,3,1]) H1
    routeAtom441x63 routeMove50x34 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,7,6,5,4,3,2,1]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x133 : Reach 40 [7,7,6,6,3,3,2,1] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[7,1]) (Route.start 5)
    routeAtom332x71 routeMove50x32 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,5,3,2,2,1]) (y:=[7,6,3,1]) H0
    routeAtom441x63 routeMove50x33 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[7,6,6,3,3,1]) H1
    routeAtom441x63 routeMove50x34 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,7,6,6,3,3,2,1]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x91 : ([5,4,3,2,1]++[5,3,1]).Perm [5,5,4,3,3,2,1,1] ∨ ShortTurn ([5,4,3,2,1]++[5,3,1]) [5,5,4,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

theorem routeMove50x92 : ([5,5,4,3,3,2,1,1]++[4,3,2]).Perm [11,9,7,4,2] ∨ ShortTurn ([5,5,4,3,3,2,1,1]++[4,3,2]) [11,9,7,4,2] :=
  Or.inr (by decide +kernel)

theorem routeMove50x93 : ([11,9,7,4,2]++[6,3]).Perm [11,9,7,6,4,3,2] ∨ ShortTurn ([11,9,7,4,2]++[6,3]) [11,9,7,6,4,3,2] :=
  Or.inl (by decide +kernel)

theorem routeMove50x94 : ([11,9,7,6,4,3,2]++[4,2,1,1]).Perm [11,9,7,6,4,4,3,2,2,1,1] ∨ ShortTurn ([11,9,7,6,4,3,2]++[4,2,1,1]) [11,9,7,6,4,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route50x134 : Reach 40 [8,5,5,4,4,3,3,3] := by
  have H0 := Route.step (v:=[5,5,4,3,3,2,1,1]) (y:=[5,4]) (Route.start 5)
    routeAtom531x54 routeMove50x91 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,2]) (y:=[5,5,4,4]) H0
    routeAtom432x54 routeMove50x92 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,2]) (y:=[5,5,4,4,3,3,3]) H1
    routeAtom63x333 routeMove50x93 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,5,5,4,4,3,3,3]) H2
    routeAtom4211x8 routeMove50x94 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x135 : Reach 40 [8,5,5,5,4,4,2,2] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[8]) (Route.start 5)
    routeAtom332x8 routeMove50x32 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,5,3,2,2,1]) (y:=[8,5,4]) H0
    routeAtom441x54 routeMove50x33 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,5,5,4,4]) H1
    routeAtom441x54 routeMove50x34 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,5,5,5,4,4,2,2]) H2
    routeAtom432x522 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x136 : Reach 40 [8,5,5,5,4,4,3,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,4,4]) H0
    routeAtom531x54 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[8,5,5,4,4,1]) H1
    routeAtom432x81 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,5,5,5,4,4,3,1]) H2
    routeAtom422x53 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x95 : ([8,7,5,2,1]++[4,4]).Perm [7,6,5,5,3,2,2,1] ∨ ShortTurn ([8,7,5,2,1]++[4,4]) [7,6,5,5,3,2,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x96 : ([7,6,5,5,3,2,2,1]++[4,4,1]).Perm [11,9,7,6,4,2,1] ∨ ShortTurn ([7,6,5,5,3,2,2,1]++[4,4,1]) [11,9,7,6,4,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x97 : ([11,9,7,6,4,2,1]++[4,3]).Perm [11,9,7,6,4,4,3,2,1] ∨ ShortTurn ([11,9,7,6,4,2,1]++[4,3]) [11,9,7,6,4,4,3,2,1] :=
  Or.inl (by decide +kernel)

theorem route50x137 : Reach 40 [8,6,4,4,4,3,3,3] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[8]) (Route.start 5)
    routeAtom332x8 routeMove50x32 (by decide +kernel)
  have H1 := Route.step (v:=[7,6,5,5,3,2,2,1]) (y:=[8,4,4]) H0
    routeAtom44x44 routeMove50x95 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1]) (y:=[8,6,4,4,3]) H1
    routeAtom441x63 routeMove50x96 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,1]) (y:=[8,6,4,4,4,3,3]) H2
    routeAtom43x43 routeMove50x97 (by decide +kernel)
  have H4 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,4,4,4,3,3,3]) H3
    routeAtom21x3 routeMove50x31 (by decide +kernel)
  exact Route.reach H4 (by decide)

theorem route50x138 : Reach 40 [8,6,5,5,4,3,2,2] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[8]) (Route.start 5)
    routeAtom332x8 routeMove50x32 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,5,3,2,2,1]) (y:=[8,5,4]) H0
    routeAtom441x54 routeMove50x33 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,6,5,4,3]) H1
    routeAtom441x63 routeMove50x34 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,5,5,4,3,2,2]) H2
    routeAtom432x522 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x139 : Reach 40 [8,6,5,5,4,3,3,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,4,3]) H0
    routeAtom531x63 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[8,6,5,4,3,1]) H1
    routeAtom432x81 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,5,5,4,3,3,1]) H2
    routeAtom422x53 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x140 : Reach 40 [8,6,5,5,4,4,2,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,4,4]) H0
    routeAtom531x54 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[8,5,5,4,4,1]) H1
    routeAtom432x81 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,5,5,4,4,2,1]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x141 : Reach 40 [8,6,6,4,4,3,3,1] := by
  have H0 := Route.step (v:=[9,7,4,3,1]) (y:=[8,1]) (Route.start 5)
    routeAtom4221x81 routeMove50x84 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,4,4,4,3,1,1]) (y:=[8,6,3,1]) H0
    routeAtom441x63 routeMove50x85 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,3,2,2,1,1]) (y:=[8,6,6,3,3,1]) H1
    routeAtom522x63 routeMove50x86 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,6,4,4,3,3,1]) H2
    routeAtom44x44 routeMove50x3 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x142 : Reach 40 [8,6,6,5,3,3,2,2] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[8]) (Route.start 5)
    routeAtom332x8 routeMove50x32 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,5,3,2,2,1]) (y:=[8,6,3]) H0
    routeAtom441x63 routeMove50x33 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,6,6,3,3]) H1
    routeAtom441x63 routeMove50x34 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,6,5,3,3,2,2]) H2
    routeAtom432x522 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x143 : Reach 40 [8,6,6,5,3,3,3,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,6,3,3]) H0
    routeAtom531x63 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[8,6,6,3,3,1]) H1
    routeAtom432x81 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,6,5,3,3,3,1]) H2
    routeAtom422x53 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x144 : Reach 40 [8,6,6,5,4,3,2,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,4,3]) H0
    routeAtom531x63 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[8,6,5,4,3,1]) H1
    routeAtom432x81 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,6,5,4,3,2,1]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x145 : Reach 40 [8,6,6,6,3,3,2,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,6,3,3]) H0
    routeAtom531x63 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[8,6,6,3,3,1]) H1
    routeAtom432x81 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,6,6,3,3,2,1]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x146 : Reach 40 [8,7,5,4,3,3,3,2] := by
  have H0 := Route.step (v:=[5,5,4,3,3,2,1,1]) (y:=[5,4]) (Route.start 5)
    routeAtom531x54 routeMove50x91 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,2]) (y:=[7,5,4,2]) H0
    routeAtom432x72 routeMove50x92 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,2]) (y:=[7,5,4,3,3,3,2]) H1
    routeAtom63x333 routeMove50x93 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,7,5,4,3,3,3,2]) H2
    routeAtom4211x8 routeMove50x94 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x98 : ([5,4,3,2,1]++[5,3,1]).Perm [8,6,5,3,2] ∨ ShortTurn ([5,4,3,2,1]++[5,3,1]) [8,6,5,3,2] :=
  Or.inr (by decide +kernel)

theorem routeMove50x99 : ([8,6,5,3,2]++[5,4]).Perm [7,7,6,5,4,2,1,1] ∨ ShortTurn ([8,6,5,3,2]++[5,4]) [7,7,6,5,4,2,1,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x100 : ([7,7,6,5,4,2,1,1]++[4,3,2]).Perm [11,9,7,6,4,3,2] ∨ ShortTurn ([7,7,6,5,4,2,1,1]++[4,3,2]) [11,9,7,6,4,3,2] :=
  Or.inr (by decide +kernel)

theorem route50x147 : Reach 40 [8,7,5,4,4,3,2,2] := by
  have H0 := Route.step (v:=[8,6,5,3,2]) (y:=[5,4]) (Route.start 5)
    routeAtom531x54 routeMove50x98 (by decide +kernel)
  have H1 := Route.step (v:=[7,7,6,5,4,2,1,1]) (y:=[5,4,4,3,2]) H0
    routeAtom54x432 routeMove50x99 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,2]) (y:=[7,5,4,4,3,2,2]) H1
    routeAtom432x72 routeMove50x100 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,7,5,4,4,3,2,2]) H2
    routeAtom4211x8 routeMove50x94 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x148 : Reach 40 [8,7,5,4,4,4,2,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1]) (y:=[7,2]) (Route.start 5)
    routeAtom3321x72 routeMove50x88 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,4,2,1,1]) (y:=[7,5,4,2]) H0
    routeAtom441x54 routeMove50x89 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,3,2,2,1,1]) (y:=[8,7,5,4,2,1]) H1
    routeAtom432x81 routeMove50x90 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,7,5,4,4,4,2,1]) H2
    routeAtom44x44 routeMove50x3 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x101 : ([5,4,3,2,1]++[4,4,1]).Perm [5,4,4,4,3,2,1,1] ∨ ShortTurn ([5,4,3,2,1]++[4,4,1]) [5,4,4,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

theorem routeMove50x102 : ([5,4,4,4,3,2,1,1]++[3,3,2]).Perm [11,9,7,4,1] ∨ ShortTurn ([5,4,4,4,3,2,1,1]++[3,3,2]) [11,9,7,4,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x103 : ([11,9,7,4,1]++[6,2,1]).Perm [11,9,7,6,4,2,1,1] ∨ ShortTurn ([11,9,7,4,1]++[6,2,1]) [11,9,7,6,4,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route50x149 : Reach 40 [8,7,5,5,4,2,2,2] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x101 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[8,5,4]) H0
    routeAtom332x8 routeMove50x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,5,5,4,2,2]) H1
    routeAtom621x522 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,7,5,5,4,2,2,2]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x150 : Reach 40 [8,7,5,5,4,3,2,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[7,5,4,2]) H0
    routeAtom432x72 routeMove50x87 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[7,5,5,4,3,2]) H1
    routeAtom521x53 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,7,5,5,4,3,2,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x151 : Reach 40 [8,7,5,5,4,4,1,1] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[8]) (Route.start 5)
    routeAtom332x8 routeMove50x32 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,5,3,2,2,1]) (y:=[8,5,4]) H0
    routeAtom441x54 routeMove50x33 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,5,5,4,4]) H1
    routeAtom441x54 routeMove50x34 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,7,5,5,4,4,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x152 : Reach 40 [8,7,6,4,3,3,2,2] := by
  have H0 := Route.step (v:=[8,6,5,3,2]) (y:=[6,3]) (Route.start 5)
    routeAtom531x63 routeMove50x98 (by decide +kernel)
  have H1 := Route.step (v:=[7,7,6,5,4,2,1,1]) (y:=[6,4,3,3,2]) H0
    routeAtom54x432 routeMove50x99 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,2]) (y:=[7,6,4,3,3,2,2]) H1
    routeAtom432x72 routeMove50x100 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,7,6,4,3,3,2,2]) H2
    routeAtom4211x8 routeMove50x94 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x153 : Reach 40 [8,7,6,4,4,3,2,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1]) (y:=[7,2]) (Route.start 5)
    routeAtom3321x72 routeMove50x88 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,4,2,1,1]) (y:=[7,6,3,2]) H0
    routeAtom441x63 routeMove50x89 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,3,2,2,1,1]) (y:=[8,7,6,3,2,1]) H1
    routeAtom432x81 routeMove50x90 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,7,6,4,4,3,2,1]) H2
    routeAtom44x44 routeMove50x3 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x154 : Reach 40 [8,7,6,5,3,2,2,2] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x101 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[8,6,3]) H0
    routeAtom332x8 routeMove50x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,6,5,3,2,2]) H1
    routeAtom621x522 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,7,6,5,3,2,2,2]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x155 : Reach 40 [8,7,6,5,3,3,2,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[7,6,3,2]) H0
    routeAtom432x72 routeMove50x87 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[7,6,5,3,3,2]) H1
    routeAtom521x53 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,7,6,5,3,3,2,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x156 : Reach 40 [8,7,6,5,4,2,2,1] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[8]) (Route.start 5)
    routeAtom332x8 routeMove50x32 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,5,3,2,2,1]) (y:=[8,5,4]) H0
    routeAtom441x54 routeMove50x33 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,6,5,4,2,1]) H1
    routeAtom441x621 routeMove50x34 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,7,6,5,4,2,2,1]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x157 : Reach 40 [8,7,6,5,4,3,1,1] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[8]) (Route.start 5)
    routeAtom332x8 routeMove50x32 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,5,3,2,2,1]) (y:=[8,5,4]) H0
    routeAtom441x54 routeMove50x33 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,6,5,4,3]) H1
    routeAtom441x63 routeMove50x34 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,7,6,5,4,3,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x158 : Reach 40 [8,7,6,6,3,2,2,1] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[8]) (Route.start 5)
    routeAtom332x8 routeMove50x32 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,5,3,2,2,1]) (y:=[8,6,3]) H0
    routeAtom441x63 routeMove50x33 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,6,6,3,2,1]) H1
    routeAtom441x621 routeMove50x34 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,7,6,6,3,2,2,1]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x159 : Reach 40 [8,7,6,6,3,3,1,1] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[8]) (Route.start 5)
    routeAtom332x8 routeMove50x32 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,5,3,2,2,1]) (y:=[8,6,3]) H0
    routeAtom441x63 routeMove50x33 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,6,6,3,3]) H1
    routeAtom441x63 routeMove50x34 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,7,6,6,3,3,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x160 : Reach 40 [8,8,5,4,3,3,3,1] := by
  have H0 := Route.step (v:=[5,5,4,3,3,2,1,1]) (y:=[5,4]) (Route.start 5)
    routeAtom531x54 routeMove50x91 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,2]) (y:=[8,5,4,1]) H0
    routeAtom432x81 routeMove50x92 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,2]) (y:=[8,5,4,3,3,3,1]) H1
    routeAtom63x333 routeMove50x93 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,8,5,4,3,3,3,1]) H2
    routeAtom4211x8 routeMove50x94 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x161 : Reach 40 [8,8,5,4,4,3,2,1] := by
  have H0 := Route.step (v:=[8,6,5,3,2]) (y:=[5,4]) (Route.start 5)
    routeAtom531x54 routeMove50x98 (by decide +kernel)
  have H1 := Route.step (v:=[7,7,6,5,4,2,1,1]) (y:=[5,4,4,3,2]) H0
    routeAtom54x432 routeMove50x99 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,2]) (y:=[8,5,4,4,3,2,1]) H1
    routeAtom432x81 routeMove50x100 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,8,5,4,4,3,2,1]) H2
    routeAtom4211x8 routeMove50x94 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x104 : ([8,6,5,3,2]++[5,2,1,1]).Perm [9,7,5,4,4,2,1,1] ∨ ShortTurn ([8,6,5,3,2]++[5,2,1,1]) [9,7,5,4,4,2,1,1] :=
  Or.inr (by decide +kernel)

theorem route50x162 : Reach 40 [8,8,5,4,4,4,1,1] := by
  have H0 := Route.step (v:=[8,6,5,3,2]) (y:=[5,4]) (Route.start 5)
    routeAtom531x54 routeMove50x98 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,4,2,1,1]) (y:=[8,5,4,1]) H0
    routeAtom5211x81 routeMove50x104 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,3,2,2,1,1]) (y:=[8,8,5,4,1,1]) H1
    routeAtom432x81 routeMove50x90 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,8,5,4,4,4,1,1]) H2
    routeAtom44x44 routeMove50x3 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x163 : Reach 40 [8,8,5,5,4,2,2,1] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x101 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[8,5,4]) H0
    routeAtom332x8 routeMove50x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,5,5,4,2,2]) H1
    routeAtom621x522 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,8,5,5,4,2,2,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x164 : Reach 40 [8,8,5,5,4,3,1,1] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x101 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[8,5,4]) H0
    routeAtom332x8 routeMove50x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,5,5,4,3,1]) H1
    routeAtom621x531 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,8,5,5,4,3,1,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x165 : Reach 40 [8,8,6,4,3,3,2,1] := by
  have H0 := Route.step (v:=[8,6,5,3,2]) (y:=[6,3]) (Route.start 5)
    routeAtom531x63 routeMove50x98 (by decide +kernel)
  have H1 := Route.step (v:=[7,7,6,5,4,2,1,1]) (y:=[6,4,3,3,2]) H0
    routeAtom54x432 routeMove50x99 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,2]) (y:=[8,6,4,3,3,2,1]) H1
    routeAtom432x81 routeMove50x100 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,8,6,4,3,3,2,1]) H2
    routeAtom4211x8 routeMove50x94 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x166 : Reach 40 [8,8,6,4,4,3,1,1] := by
  have H0 := Route.step (v:=[8,6,5,3,2]) (y:=[6,3]) (Route.start 5)
    routeAtom531x63 routeMove50x98 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,4,2,1,1]) (y:=[8,6,3,1]) H0
    routeAtom5211x81 routeMove50x104 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,3,2,2,1,1]) (y:=[8,8,6,3,1,1]) H1
    routeAtom432x81 routeMove50x90 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,8,6,4,4,3,1,1]) H2
    routeAtom44x44 routeMove50x3 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x167 : Reach 40 [8,8,6,5,3,2,2,1] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x101 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[8,6,3]) H0
    routeAtom332x8 routeMove50x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,6,5,3,2,2]) H1
    routeAtom621x522 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,8,6,5,3,2,2,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x168 : Reach 40 [8,8,6,5,3,3,1,1] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x101 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[8,6,3]) H0
    routeAtom332x8 routeMove50x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,6,5,3,3,1]) H1
    routeAtom621x531 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,8,6,5,3,3,1,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x169 : Reach 40 [8,8,6,5,4,2,1,1] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[8]) (Route.start 5)
    routeAtom332x8 routeMove50x32 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,5,3,2,2,1]) (y:=[8,5,4]) H0
    routeAtom441x54 routeMove50x33 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,6,5,4,2,1]) H1
    routeAtom441x621 routeMove50x34 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,8,6,5,4,2,1,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x170 : Reach 40 [8,8,6,6,3,2,1,1] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[8]) (Route.start 5)
    routeAtom332x8 routeMove50x32 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,5,3,2,2,1]) (y:=[8,6,3]) H0
    routeAtom441x63 routeMove50x33 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,6,6,3,2,1]) H1
    routeAtom441x621 routeMove50x34 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,8,6,6,3,2,1,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x105 : ([8,6,5,4,4,3,2,1]++[6,2,1]).Perm [11,9,7,6,4,3,1,1] ∨ ShortTurn ([8,6,5,4,4,3,2,1]++[6,2,1]) [11,9,7,6,4,3,1,1] :=
  Or.inr (by decide +kernel)

theorem route50x171 : Reach 40 [9,5,5,5,4,3,2,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,5,5,4,2,2]) H1
    routeAtom621x522 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,5,5,5,4,3,2,2]) H2
    routeAtom422x53 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x172 : Reach 40 [9,5,5,5,4,3,3,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,5,5,4,3,1]) H1
    routeAtom621x531 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,5,5,5,4,3,3,1]) H2
    routeAtom422x53 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x173 : Reach 40 [9,5,5,5,4,4,2,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,5,5,4,2,1]) H1
    routeAtom521x521 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,5,5,5,4,4,2,1]) H2
    routeAtom432x54 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x174 : Reach 40 [9,6,5,4,4,3,2,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,5,4,4,3,2]) H1
    routeAtom621x432 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,5,4,4,3,2,2]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x175 : Reach 40 [9,6,5,4,4,4,2,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,5,4,4,4,1]) H1
    routeAtom621x441 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,5,4,4,4,2,1]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x176 : Reach 40 [9,6,5,5,3,3,2,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,6,5,3,2,2]) H1
    routeAtom621x522 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,5,5,3,3,2,2]) H2
    routeAtom422x53 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x177 : Reach 40 [9,6,5,5,3,3,3,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,6,5,3,3,1]) H1
    routeAtom621x531 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,5,5,3,3,3,1]) H2
    routeAtom422x53 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x178 : Reach 40 [9,6,5,5,4,2,2,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,5,5,4,2,2]) H1
    routeAtom621x522 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,5,5,4,2,2,2]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x179 : Reach 40 [9,6,5,5,4,3,2,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,5,5,4,3,1]) H1
    routeAtom621x531 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,5,5,4,3,2,1]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x180 : Reach 40 [9,6,5,5,4,4,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,5,4,1,1]) H1
    routeAtom521x611 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,5,5,4,4,1,1]) H2
    routeAtom432x54 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x181 : Reach 40 [9,6,6,4,3,3,2,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,6,4,3,3,2]) H1
    routeAtom621x432 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,6,4,3,3,2,2]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x182 : Reach 40 [9,6,6,4,3,3,3,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,4,3,3,1]) H1
    routeAtom521x431 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,6,4,3,3,3,1]) H2
    routeAtom432x63 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x183 : Reach 40 [9,6,6,4,4,3,2,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,6,4,4,3,1]) H1
    routeAtom621x441 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,6,4,4,3,2,1]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x184 : Reach 40 [9,6,6,5,3,2,2,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,6,5,3,2,2]) H1
    routeAtom621x522 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,6,5,3,2,2,2]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x185 : Reach 40 [9,6,6,5,3,3,2,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,6,5,3,3,1]) H1
    routeAtom621x531 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,6,5,3,3,2,1]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x186 : Reach 40 [9,6,6,5,4,3,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,5,4,1,1]) H1
    routeAtom521x611 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,6,5,4,3,1,1]) H2
    routeAtom432x63 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x187 : Reach 40 [9,6,6,6,3,3,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,6,3,1,1]) H1
    routeAtom521x611 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,6,6,3,3,1,1]) H2
    routeAtom432x63 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x188 : Reach 40 [9,7,5,4,4,2,2,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,5,4,4,2,2]) H1
    routeAtom521x422 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,7,5,4,4,2,2,2]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x189 : Reach 40 [9,7,5,4,4,4,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,5,4,4,4]) H1
    routeAtom521x44 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,7,5,4,4,4,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x190 : Reach 40 [9,7,5,5,3,2,2,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,2,2]) H0
    routeAtom531x522 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,5,5,3,2,2]) H1
    routeAtom521x53 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,7,5,5,3,2,2,2]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x191 : Reach 40 [9,7,5,5,3,3,2,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,3,1]) H0
    routeAtom531x531 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,5,5,3,3,1]) H1
    routeAtom521x53 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,7,5,5,3,3,2,1]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x192 : Reach 40 [9,7,5,5,4,2,2,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,5,5,4,2,1]) H1
    routeAtom521x521 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,7,5,5,4,2,2,1]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x193 : Reach 40 [9,7,5,5,4,3,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,5,5,4,3]) H1
    routeAtom521x53 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,7,5,5,4,3,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x194 : Reach 40 [9,7,6,3,3,3,2,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,3,3,3,2]) H1
    routeAtom521x332 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,7,6,3,3,3,2,2]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x195 : Reach 40 [9,7,6,4,3,2,2,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,4,3,2,2]) H1
    routeAtom521x422 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,7,6,4,3,2,2,2]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x196 : Reach 40 [9,7,6,4,3,3,2,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,4,3,3,1]) H1
    routeAtom521x431 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,7,6,4,3,3,2,1]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x197 : Reach 40 [9,7,6,4,4,2,2,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,2,1]) H0
    routeAtom531x621 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,4,4,2,1]) H1
    routeAtom521x44 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,7,6,4,4,2,2,1]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x198 : Reach 40 [9,7,6,4,4,3,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,4,4,3]) H1
    routeAtom521x44 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,7,6,4,4,3,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x199 : Reach 40 [9,7,6,5,3,2,2,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,5,3,2,1]) H1
    routeAtom521x521 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,7,6,5,3,2,2,1]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

def routeTable50Part1 : List (List ℕ) := [
  [9,5,3,3,2,2,2,2],
  [9,5,4,3,2,2,2,1],
  [9,6,3,2,2,2,2,2],
  [9,6,3,3,2,2,2,1],
  [9,6,4,3,2,2,1,1],
  [6,6,4,4,4,3,3,3],
  [9,6,4,4,3,3,3,1],
  [8,5,4,4,4,3,3,3],
  [8,8,4,4,3,3,3,1],
  [5,5,5,5,4,4,4,3],
  [6,5,5,5,4,4,3,3],
  [6,5,5,5,4,4,4,2],
  [6,6,5,4,4,4,3,3],
  [6,6,5,5,4,3,3,3],
  [6,6,5,5,4,4,3,2],
  [6,6,6,4,4,3,3,3],
  [6,6,6,5,4,3,3,2],
  [6,6,6,6,3,3,3,2],
  [7,5,5,5,4,4,3,2],
  [7,5,5,5,4,4,4,1],
  [7,6,5,5,4,3,3,2],
  [7,6,5,5,4,4,2,2],
  [7,6,5,5,4,4,3,1],
  [7,6,6,5,3,3,3,2],
  [7,6,6,5,4,3,2,2],
  [7,6,6,5,4,3,3,1],
  [7,6,6,6,3,3,2,2],
  [7,6,6,6,3,3,3,1],
  [7,7,5,5,4,3,2,2],
  [7,7,5,5,4,4,2,1],
  [7,7,6,4,4,3,2,2],
  [7,7,6,5,3,3,2,2],
  [7,7,6,5,4,3,2,1],
  [7,7,6,6,3,3,2,1],
  [8,5,5,4,4,3,3,3],
  [8,5,5,5,4,4,2,2],
  [8,5,5,5,4,4,3,1],
  [8,6,4,4,4,3,3,3],
  [8,6,5,5,4,3,2,2],
  [8,6,5,5,4,3,3,1],
  [8,6,5,5,4,4,2,1],
  [8,6,6,4,4,3,3,1],
  [8,6,6,5,3,3,2,2],
  [8,6,6,5,3,3,3,1],
  [8,6,6,5,4,3,2,1],
  [8,6,6,6,3,3,2,1],
  [8,7,5,4,3,3,3,2],
  [8,7,5,4,4,3,2,2],
  [8,7,5,4,4,4,2,1],
  [8,7,5,5,4,2,2,2],
  [8,7,5,5,4,3,2,1],
  [8,7,5,5,4,4,1,1],
  [8,7,6,4,3,3,2,2],
  [8,7,6,4,4,3,2,1],
  [8,7,6,5,3,2,2,2],
  [8,7,6,5,3,3,2,1],
  [8,7,6,5,4,2,2,1],
  [8,7,6,5,4,3,1,1],
  [8,7,6,6,3,2,2,1],
  [8,7,6,6,3,3,1,1],
  [8,8,5,4,3,3,3,1],
  [8,8,5,4,4,3,2,1],
  [8,8,5,4,4,4,1,1],
  [8,8,5,5,4,2,2,1],
  [8,8,5,5,4,3,1,1],
  [8,8,6,4,3,3,2,1],
  [8,8,6,4,4,3,1,1],
  [8,8,6,5,3,2,2,1],
  [8,8,6,5,3,3,1,1],
  [8,8,6,5,4,2,1,1],
  [8,8,6,6,3,2,1,1],
  [9,5,5,5,4,3,2,2],
  [9,5,5,5,4,3,3,1],
  [9,5,5,5,4,4,2,1],
  [9,6,5,4,4,3,2,2],
  [9,6,5,4,4,4,2,1],
  [9,6,5,5,3,3,2,2],
  [9,6,5,5,3,3,3,1],
  [9,6,5,5,4,2,2,2],
  [9,6,5,5,4,3,2,1],
  [9,6,5,5,4,4,1,1],
  [9,6,6,4,3,3,2,2],
  [9,6,6,4,3,3,3,1],
  [9,6,6,4,4,3,2,1],
  [9,6,6,5,3,2,2,2],
  [9,6,6,5,3,3,2,1],
  [9,6,6,5,4,3,1,1],
  [9,6,6,6,3,3,1,1],
  [9,7,5,4,4,2,2,2],
  [9,7,5,4,4,4,1,1],
  [9,7,5,5,3,2,2,2],
  [9,7,5,5,3,3,2,1],
  [9,7,5,5,4,2,2,1],
  [9,7,5,5,4,3,1,1],
  [9,7,6,3,3,3,2,2],
  [9,7,6,4,3,2,2,2],
  [9,7,6,4,3,3,2,1],
  [9,7,6,4,4,2,2,1],
  [9,7,6,4,4,3,1,1],
  [9,7,6,5,3,2,2,1]]

theorem routeTable50Part1_valid : ∀ w ∈ routeTable50Part1, Reach 40 w := by
  simp only [routeTable50Part1,List.forall_mem_cons]
  exact ⟨route50x100,
    route50x101,
    route50x102,
    route50x103,
    route50x104,
    route50x105,
    route50x106,
    route50x107,
    route50x108,
    route50x109,
    route50x110,
    route50x111,
    route50x112,
    route50x113,
    route50x114,
    route50x115,
    route50x116,
    route50x117,
    route50x118,
    route50x119,
    route50x120,
    route50x121,
    route50x122,
    route50x123,
    route50x124,
    route50x125,
    route50x126,
    route50x127,
    route50x128,
    route50x129,
    route50x130,
    route50x131,
    route50x132,
    route50x133,
    route50x134,
    route50x135,
    route50x136,
    route50x137,
    route50x138,
    route50x139,
    route50x140,
    route50x141,
    route50x142,
    route50x143,
    route50x144,
    route50x145,
    route50x146,
    route50x147,
    route50x148,
    route50x149,
    route50x150,
    route50x151,
    route50x152,
    route50x153,
    route50x154,
    route50x155,
    route50x156,
    route50x157,
    route50x158,
    route50x159,
    route50x160,
    route50x161,
    route50x162,
    route50x163,
    route50x164,
    route50x165,
    route50x166,
    route50x167,
    route50x168,
    route50x169,
    route50x170,
    route50x171,
    route50x172,
    route50x173,
    route50x174,
    route50x175,
    route50x176,
    route50x177,
    route50x178,
    route50x179,
    route50x180,
    route50x181,
    route50x182,
    route50x183,
    route50x184,
    route50x185,
    route50x186,
    route50x187,
    route50x188,
    route50x189,
    route50x190,
    route50x191,
    route50x192,
    route50x193,
    route50x194,
    route50x195,
    route50x196,
    route50x197,
    route50x198,
    route50x199,by simp⟩

#print axioms routeTable50Part1_valid
end
end KiwiLean.S0047.FiniteCore
