import KiwiLean.S0047.FiniteRoutes50Part3

namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem route50x400 : Reach 40 [9,9,6,6,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove50x42 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,9,6,1,1]) H1
    routeAtom521x611 routeMove50x43 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,9,6,6,1,1,1,1,1]) H2
    routeAtom621x6111 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x401 : Reach 40 [5,2,2,2,2,2,2,1,1,1] := by
  have H0 := Route.step (v:=[10,8,7,6,4,2,1,1]) (y:=[2,2,2,2,1]) (Route.start 20)
    routeAtom54x22221 routeMove50x10 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,1,1]) (y:=[5,2,2,2,2,2,2,1]) H0
    routeAtom432x522 routeMove50x11 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[5,2,2,2,2,2,2,1,1,1]) H1
    routeAtom2x11 routeMove50x12 (by decide +kernel)
  exact Route.reach H2 (by decide)

theorem route50x402 : Reach 40 [6,5,2,2,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,4,3,1]) (y:=[5,2,2]) (Route.start 18)
    routeAtom621x522 routeMove50x113 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,3,2,2,1,1]) (y:=[6,5,2,2,2,1]) H0
    routeAtom4221x621 routeMove50x114 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,5,2,2,2,1,1,1,1,1]) H1
    routeAtom4x1111 routeMove50x108 (by decide +kernel)
  exact Route.reach H2 (by decide)

theorem routeMove50x129 : ([7,6,5,4,3,2,1]++[5,2,1]).Perm [7,6,5,5,4,3,2,2,1,1] ∨ ShortTurn ([7,6,5,4,3,2,1]++[5,2,1]) [7,6,5,5,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem routeMove50x130 : ([7,6,5,5,4,3,2,2,1,1]++[4]).Perm [11,9,7,6,4,2,1] ∨ ShortTurn ([7,6,5,5,4,3,2,2,1,1]++[4]) [11,9,7,6,4,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x131 : ([11,9,7,6,4,2,1]++[4,3,1]).Perm [11,9,7,6,4,4,3,2,1,1] ∨ ShortTurn ([11,9,7,6,4,2,1]++[4,3,1]) [11,9,7,6,4,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route50x403 : Reach 40 [6,5,3,2,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[7,6,5,5,4,3,2,2,1,1]) (y:=[5,3]) (Route.start 18)
    routeAtom521x53 routeMove50x129 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,2,1]) (y:=[5,3,1,1,1,1]) H0
    routeAtom4x1111 routeMove50x130 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,1,1]) (y:=[6,5,3,2,1,1,1,1]) H1
    routeAtom431x62 routeMove50x131 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,5,3,2,1,1,1,1,1,1]) H2
    routeAtom2x11 routeMove50x12 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x404 : Reach 40 [6,5,4,1,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,4,3,2,1]) (y:=[5,4]) (Route.start 18)
    routeAtom3321x54 routeMove50x106 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,3,2,2,1,1]) (y:=[6,5,4,1,1,1]) H0
    routeAtom621x6111 routeMove50x107 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,5,4,1,1,1,1,1,1,1]) H1
    routeAtom4x1111 routeMove50x108 (by decide +kernel)
  exact Route.reach H2 (by decide)

theorem route50x405 : Reach 40 [6,6,2,2,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[7,6,5,4,4,4,3,2,1,1]) (y:=[6,2,1]) (Route.start 18)
    routeAtom441x621 routeMove50x44 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,3,2,1]) (y:=[6,2,1,1,1]) H0
    routeAtom2x11 routeMove50x45 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,1,1]) (y:=[6,6,2,2,1,1,1,1]) H1
    routeAtom441x621 routeMove50x46 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,6,2,2,1,1,1,1,1,1]) H2
    routeAtom2x11 routeMove50x12 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x406 : Reach 40 [6,6,3,1,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,4,3,2,1]) (y:=[6,3]) (Route.start 18)
    routeAtom3321x63 routeMove50x106 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,3,2,2,1,1]) (y:=[6,6,3,1,1,1]) H0
    routeAtom621x6111 routeMove50x107 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,6,3,1,1,1,1,1,1,1]) H1
    routeAtom4x1111 routeMove50x108 (by decide +kernel)
  exact Route.reach H2 (by decide)

theorem route50x407 : Reach 40 [7,5,2,2,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,4,3,2,1]) (y:=[7,2]) (Route.start 18)
    routeAtom3321x72 routeMove50x106 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,3,2,2,1,1]) (y:=[7,5,2,2,1,1]) H0
    routeAtom621x5211 routeMove50x107 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,5,2,2,1,1,1,1,1,1]) H1
    routeAtom4x1111 routeMove50x108 (by decide +kernel)
  exact Route.reach H2 (by decide)

theorem route50x408 : Reach 40 [7,5,3,1,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,4,3,1]) (y:=[5,3,1]) (Route.start 18)
    routeAtom621x531 routeMove50x113 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,3,2,2,1,1]) (y:=[7,5,3,1,1,1]) H0
    routeAtom4221x711 routeMove50x114 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,5,3,1,1,1,1,1,1,1]) H1
    routeAtom4x1111 routeMove50x108 (by decide +kernel)
  exact Route.reach H2 (by decide)

theorem route50x409 : Reach 40 [7,6,2,1,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,4,3,2,1]) (y:=[7,2]) (Route.start 18)
    routeAtom3321x72 routeMove50x106 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,3,2,2,1,1]) (y:=[7,6,2,1,1,1]) H0
    routeAtom621x6111 routeMove50x107 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,6,2,1,1,1,1,1,1,1]) H1
    routeAtom4x1111 routeMove50x108 (by decide +kernel)
  exact Route.reach H2 (by decide)

theorem routeMove50x132 : ([7,6,5,4,3,2,1]++[7]).Perm [8,7,6,5,4,3,2] ∨ ShortTurn ([7,6,5,4,3,2,1]++[7]) [8,7,6,5,4,3,2] :=
  Or.inr (by decide +kernel)

theorem routeMove50x133 : ([8,7,6,5,4,3,2]++[4,2,1,1]).Perm [11,9,7,6,4,3,2,1] ∨ ShortTurn ([8,7,6,5,4,3,2]++[4,2,1,1]) [11,9,7,6,4,3,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x134 : ([11,9,7,6,4,3,2,1]++[4,2,1]).Perm [11,9,7,6,4,4,3,2,2,1,1] ∨ ShortTurn ([11,9,7,6,4,3,2,1]++[4,2,1]) [11,9,7,6,4,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route50x410 : Reach 40 [8,5,2,1,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,5,4,3,2]) (y:=[1,1,1,1,1,1,1]) (Route.start 18)
    routeAtom7x1111111 routeMove50x132 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,3,2,1]) (y:=[8,1,1,1,1,1,1,1]) H0
    routeAtom4211x8 routeMove50x133 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,5,2,1,1,1,1,1,1,1]) H1
    routeAtom421x52 routeMove50x134 (by decide +kernel)
  exact Route.reach H2 (by decide)

theorem routeMove50x135 : ([6,5,4,4,2,1]++[4,3,2]).Perm [6,5,4,4,4,3,2,2,1] ∨ ShortTurn ([6,5,4,4,2,1]++[4,3,2]) [6,5,4,4,4,3,2,2,1] :=
  Or.inl (by decide +kernel)

theorem routeMove50x136 : ([6,5,4,4,4,3,2,2,1]++[4,1]).Perm [11,9,7,6,2,1] ∨ ShortTurn ([6,5,4,4,4,3,2,2,1]++[4,1]) [11,9,7,6,2,1] :=
  Or.inr (by decide +kernel)

theorem route50x411 : Reach 40 [7,7,2,2,2,2,2,2,1,1] := by
  have H0 := Route.step (v:=[6,5,4,4,4,3,2,2,1]) (y:=[7,2]) (Route.start 12)
    routeAtom432x72 routeMove50x135 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,2,1]) (y:=[7,2,2,2,1]) H0
    routeAtom41x221 routeMove50x136 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,2,2,1]) (y:=[7,7,2,2,2,2,1]) H1
    routeAtom432x72 routeMove50x55 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,7,2,2,2,2,2,2,1,1]) H2
    routeAtom41x221 routeMove50x56 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x412 : Reach 40 [8,5,2,2,2,2,2,2,2,1] := by
  have H0 := Route.step (v:=[9,8,6,4,2,1]) (y:=[8]) (Route.start 12)
    routeAtom332x8 routeMove50x63 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,6,4,4,3,2,1,1]) (y:=[8,5,2,1]) H0
    routeAtom431x521 routeMove50x115 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,2,2,1]) (y:=[8,5,2,2,2,2,2,1]) H1
    routeAtom62x2222 routeMove50x116 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,5,2,2,2,2,2,2,2,1]) H2
    routeAtom31x22 routeMove50x117 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x413 : Reach 40 [9,5,2,2,2,2,2,2,1,1] := by
  have H0 := Route.step (v:=[9,8,7,4,2,1]) (y:=[9]) (Route.start 12)
    routeAtom333x9 routeMove50x28 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,7,6,4,2,2,1,1]) (y:=[9,5,2,2]) H0
    routeAtom621x522 routeMove50x29 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,1]) (y:=[9,5,2,2,2,2,2,1]) H1
    routeAtom43x2221 routeMove50x30 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,5,2,2,2,2,2,2,1,1]) H2
    routeAtom21x21 routeMove50x31 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x414 : Reach 40 [9,6,2,2,2,2,2,1,1,1] := by
  have H0 := Route.step (v:=[9,8,7,4,2,1]) (y:=[9]) (Route.start 12)
    routeAtom333x9 routeMove50x28 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,7,4,4,3,2,1,1]) (y:=[9,6,2]) H0
    routeAtom431x62 routeMove50x68 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,1]) (y:=[9,6,2,2,2,2,2]) H1
    routeAtom62x2222 routeMove50x62 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,2,2,2,2,2,1,1,1]) H2
    routeAtom21x111 routeMove50x31 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x415 : Reach 40 [9,8,2,2,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[9,8,7,4,2,1]) (y:=[9]) (Route.start 12)
    routeAtom333x9 routeMove50x28 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,7,4,4,3,2,2,1]) (y:=[9,8,1]) H0
    routeAtom432x81 routeMove50x120 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,1]) (y:=[9,8,2,2,1,1,1,1]) H1
    routeAtom61x22111 routeMove50x121 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,2,2,2,1,1,1,1,1]) H2
    routeAtom21x21 routeMove50x31 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x416 : Reach 40 [9,8,3,2,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[9,8,7,4,2,1]) (y:=[9]) (Route.start 12)
    routeAtom333x9 routeMove50x28 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,7,4,4,3,2,2,1]) (y:=[9,8,1]) H0
    routeAtom432x81 routeMove50x120 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,1]) (y:=[9,8,3,1,1,1,1,1]) H1
    routeAtom61x31111 routeMove50x121 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,3,2,1,1,1,1,1,1]) H2
    routeAtom21x21 routeMove50x31 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x417 : Reach 40 [9,9,2,2,2,2,2,2,2,1] := by
  have H0 := Route.step (v:=[9,7,6,2,1,1]) (y:=[9]) (Route.start 7)
    routeAtom333x9 routeMove50x74 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,3,3,3,2,1,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove50x122 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1,1]) (y:=[9,9,2,2,2,1]) H1
    routeAtom52x2221 routeMove50x123 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,9,2,2,2,2,2,2,2,1]) H2
    routeAtom62x2222 routeMove50x9 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x418 : Reach 40 [5,5,5,5,4,3,2,2,2,2] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,4,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[5,5,5,4,2,2,2,2]) H1
    routeAtom432x522 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[5,5,5,5,4,3,2,2,2,2]) H2
    routeAtom422x53 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x419 : Reach 40 [5,5,5,5,4,3,3,2,2,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,4,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[5,5,5,4,3,2,2,1]) H1
    routeAtom432x531 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[5,5,5,5,4,3,3,2,2,1]) H2
    routeAtom422x53 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x420 : Reach 40 [5,5,5,5,4,4,2,2,2,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,4,4]) H0
    routeAtom531x54 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[5,5,5,4,4,2,2]) H1
    routeAtom432x522 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[5,5,5,5,4,4,2,2,2,1]) H2
    routeAtom422x521 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x421 : Reach 40 [6,5,5,5,3,3,2,2,2,2] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,3,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[6,5,5,3,2,2,2,2]) H1
    routeAtom432x522 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,5,5,5,3,3,2,2,2,2]) H2
    routeAtom422x53 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x422 : Reach 40 [6,5,5,5,4,2,2,2,2,2] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,4,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[5,5,5,4,2,2,2,2]) H1
    routeAtom432x522 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,5,5,5,4,2,2,2,2,2]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x423 : Reach 40 [6,5,5,5,4,3,2,2,2,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,4,3]) H0
    routeAtom531x63 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[6,5,5,4,3,2,2]) H1
    routeAtom432x522 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,5,5,5,4,3,2,2,2,1]) H2
    routeAtom422x521 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x424 : Reach 40 [6,5,5,5,4,4,2,2,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,4,4]) H0
    routeAtom531x54 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[5,5,5,4,4,2,2]) H1
    routeAtom432x522 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,5,5,5,4,4,2,2,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x425 : Reach 40 [6,6,5,5,3,2,2,2,2,2] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,3,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[6,5,5,3,2,2,2,2]) H1
    routeAtom432x522 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,6,5,5,3,2,2,2,2,2]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x426 : Reach 40 [6,6,5,5,3,3,2,2,2,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,6,3,3]) H0
    routeAtom531x63 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[6,6,5,3,3,2,2]) H1
    routeAtom432x522 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,6,5,5,3,3,2,2,2,1]) H2
    routeAtom422x521 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x427 : Reach 40 [6,6,5,5,4,2,2,2,2,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,4,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[6,5,5,4,2,2,2,1]) H1
    routeAtom432x621 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,6,5,5,4,2,2,2,2,1]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x428 : Reach 40 [6,6,5,5,4,3,2,2,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,4,3]) H0
    routeAtom531x63 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[6,5,5,4,3,2,2]) H1
    routeAtom432x522 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,6,5,5,4,3,2,2,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x429 : Reach 40 [6,6,5,5,4,4,2,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,4,4]) H0
    routeAtom531x54 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[6,5,5,4,4,2,1]) H1
    routeAtom432x621 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,6,5,5,4,4,2,1,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x430 : Reach 40 [6,6,6,5,3,2,2,2,2,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,3,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[6,6,5,3,2,2,2,1]) H1
    routeAtom432x621 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,6,6,5,3,2,2,2,2,1]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x431 : Reach 40 [6,6,6,5,4,2,2,2,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,4,2,1]) H0
    routeAtom531x621 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[6,6,5,4,2,2,1,1]) H1
    routeAtom432x621 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,6,6,5,4,2,2,2,1,1]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x432 : Reach 40 [6,6,6,6,3,2,2,2,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,6,3,2,1]) H0
    routeAtom531x621 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[6,6,6,3,2,2,1,1]) H1
    routeAtom432x621 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,6,6,6,3,2,2,2,1,1]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x433 : Reach 40 [6,6,6,6,3,3,2,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,6,3,3]) H0
    routeAtom531x63 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[6,6,6,3,3,2,1]) H1
    routeAtom432x621 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,6,6,6,3,3,2,1,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x434 : Reach 40 [7,5,5,5,3,2,2,2,2,2] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,2,2]) (Route.start 5)
    routeAtom441x522 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,2,2,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[7,5,5,2,2,2,2,2]) H1
    routeAtom432x72 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,5,5,5,3,2,2,2,2,2]) H2
    routeAtom422x53 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x435 : Reach 40 [7,5,5,5,3,3,2,2,2,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,2,2]) (Route.start 5)
    routeAtom441x522 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,3,2,2,1]) H0
    routeAtom621x531 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[7,5,5,3,2,2,2,1]) H1
    routeAtom432x72 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,5,5,5,3,3,2,2,2,1]) H2
    routeAtom422x53 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x436 : Reach 40 [7,5,5,5,4,2,2,2,2,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,4,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[7,5,5,4,2,2,2]) H1
    routeAtom432x72 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,5,5,5,4,2,2,2,2,1]) H2
    routeAtom422x521 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x437 : Reach 40 [7,6,5,5,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,2,2]) (Route.start 5)
    routeAtom441x522 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,2,2,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[7,5,5,2,2,2,2,2]) H1
    routeAtom432x72 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,6,5,5,2,2,2,2,2,2]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x438 : Reach 40 [7,6,5,5,3,2,2,2,2,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,3,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[7,6,5,3,2,2,2]) H1
    routeAtom432x72 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,6,5,5,3,2,2,2,2,1]) H2
    routeAtom422x521 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x439 : Reach 40 [7,6,5,5,4,2,2,2,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,4,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[7,5,5,4,2,2,2]) H1
    routeAtom432x72 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,6,5,5,4,2,2,2,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x440 : Reach 40 [7,6,6,5,2,2,2,2,2,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,2,1]) (Route.start 5)
    routeAtom441x621 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,2,2,2,1]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[7,6,5,2,2,2,2,1]) H1
    routeAtom432x72 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,6,6,5,2,2,2,2,2,1]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x441 : Reach 40 [7,6,6,5,3,2,2,2,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,3,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[7,6,5,3,2,2,2]) H1
    routeAtom432x72 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,6,6,5,3,2,2,2,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x442 : Reach 40 [7,6,6,5,3,3,2,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,6,3,3]) H0
    routeAtom531x63 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[7,6,6,3,3,2]) H1
    routeAtom432x72 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,6,6,5,3,3,2,1,1,1]) H2
    routeAtom422x5111 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x443 : Reach 40 [7,6,6,5,4,2,2,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,4,2,1]) H0
    routeAtom531x621 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[7,6,5,4,2,2,1]) H1
    routeAtom432x72 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,6,6,5,4,2,2,1,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x444 : Reach 40 [7,6,6,6,2,2,2,2,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,2,1]) (Route.start 5)
    routeAtom441x621 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,6,2,2,1,1]) H0
    routeAtom531x621 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[7,6,6,2,2,2,1,1]) H1
    routeAtom432x72 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,6,6,6,2,2,2,2,1,1]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x445 : Reach 40 [7,6,6,6,3,2,2,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,6,3,2,1]) H0
    routeAtom531x621 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[7,6,6,3,2,2,1]) H1
    routeAtom432x72 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,6,6,6,3,2,2,1,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x446 : Reach 40 [7,7,5,5,2,2,2,2,2,1] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[5,2,2]) (Route.start 5)
    routeAtom441x522 routeMove50x101 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[7,5,2,2,1]) H0
    routeAtom332x71 routeMove50x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[7,5,5,2,2,2,2,1]) H1
    routeAtom621x522 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,7,5,5,2,2,2,2,2,1]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x447 : Reach 40 [7,7,5,5,3,2,2,2,1,1] := by
  have H0 := Route.step (v:=[5,4,4,3,3,2,2,1]) (y:=[7,2]) (Route.start 5)
    routeAtom432x72 routeMove50x125 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[7,5,3,2]) H0
    routeAtom431x53 routeMove50x126 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[7,5,5,3,2,2,2]) H1
    routeAtom621x522 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,7,5,5,3,2,2,2,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x448 : Reach 40 [7,7,5,5,3,3,2,1,1,1] := by
  have H0 := Route.step (v:=[5,4,4,3,3,2,2,1]) (y:=[7,2]) (Route.start 5)
    routeAtom432x72 routeMove50x125 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[7,5,3,2]) H0
    routeAtom431x53 routeMove50x126 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[7,5,5,3,3,2,1]) H1
    routeAtom621x531 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,7,5,5,3,3,2,1,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x137 : ([11,9,7,4,2]++[4,3,2]).Perm [11,9,7,4,4,3,2,2] ∨ ShortTurn ([11,9,7,4,2]++[4,3,2]) [11,9,7,4,4,3,2,2] :=
  Or.inl (by decide +kernel)

theorem routeMove50x138 : ([11,9,7,4,4,3,2,2]++[6,1,1]).Perm [11,9,7,6,4,4,3,2,2,1,1] ∨ ShortTurn ([11,9,7,4,4,3,2,2]++[6,1,1]) [11,9,7,6,4,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route50x449 : Reach 40 [7,7,5,5,4,2,2,1,1,1] := by
  have H0 := Route.step (v:=[5,5,4,3,3,2,1,1]) (y:=[5,4]) (Route.start 5)
    routeAtom531x54 routeMove50x91 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,2]) (y:=[7,5,4,2]) H0
    routeAtom432x72 routeMove50x92 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,2]) (y:=[7,7,5,4,2,2]) H1
    routeAtom432x72 routeMove50x137 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,7,5,5,4,2,2,1,1,1]) H2
    routeAtom611x5111 routeMove50x138 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x450 : Reach 40 [7,7,5,5,4,3,1,1,1,1] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x101 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[7,5,4,1]) H0
    routeAtom332x71 routeMove50x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[7,5,5,4,3,1,1]) H1
    routeAtom621x531 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,7,5,5,4,3,1,1,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x451 : Reach 40 [7,7,6,5,2,2,2,2,1,1] := by
  have H0 := Route.step (v:=[5,4,4,3,3,2,2,1]) (y:=[7,2]) (Route.start 5)
    routeAtom432x72 routeMove50x125 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[7,6,2,2]) H0
    routeAtom431x62 routeMove50x126 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[7,6,5,2,2,2,2]) H1
    routeAtom621x522 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,7,6,5,2,2,2,2,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x452 : Reach 40 [7,7,6,5,3,2,2,1,1,1] := by
  have H0 := Route.step (v:=[5,5,4,3,3,2,1,1]) (y:=[6,3]) (Route.start 5)
    routeAtom531x63 routeMove50x91 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,2]) (y:=[7,6,3,2]) H0
    routeAtom432x72 routeMove50x92 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,2]) (y:=[7,7,6,3,2,2]) H1
    routeAtom432x72 routeMove50x137 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,7,6,5,3,2,2,1,1,1]) H2
    routeAtom611x5111 routeMove50x138 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x453 : Reach 40 [7,7,6,5,3,3,1,1,1,1] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x101 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[7,6,3,1]) H0
    routeAtom332x71 routeMove50x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[7,6,5,3,3,1,1]) H1
    routeAtom621x531 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,7,6,5,3,3,1,1,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x454 : Reach 40 [7,7,6,5,4,2,1,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[7,5,4,2]) H0
    routeAtom432x72 routeMove50x87 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[7,6,5,4,2,1,1]) H1
    routeAtom521x611 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,7,6,5,4,2,1,1,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x455 : Reach 40 [7,7,6,6,2,2,2,1,1,1] := by
  have H0 := Route.step (v:=[5,4,4,3,3,2,2,1]) (y:=[7,2]) (Route.start 5)
    routeAtom432x72 routeMove50x125 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[7,6,2,2]) H0
    routeAtom431x62 routeMove50x126 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[7,6,6,2,2,1,1,1]) H1
    routeAtom621x6111 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,7,6,6,2,2,2,1,1,1]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x456 : Reach 40 [7,7,6,6,3,2,1,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[7,6,3,2]) H0
    routeAtom432x72 routeMove50x87 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[7,6,6,3,2,1,1]) H1
    routeAtom521x611 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,7,6,6,3,2,1,1,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x457 : Reach 40 [8,5,5,5,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[5,2,2]) (Route.start 5)
    routeAtom441x522 routeMove50x101 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[8,5,2,2]) H0
    routeAtom332x8 routeMove50x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,5,5,2,2,2,2]) H1
    routeAtom621x522 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,5,5,5,2,2,2,2,2,2]) H2
    routeAtom432x522 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x458 : Reach 40 [8,5,5,5,3,2,2,2,2,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,2,2]) (Route.start 5)
    routeAtom441x522 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,2,2,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[8,5,5,2,2,2,2,1]) H1
    routeAtom432x81 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,5,5,5,3,2,2,2,2,1]) H2
    routeAtom422x53 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x459 : Reach 40 [8,5,5,5,4,2,2,2,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,4,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[8,5,5,4,2,2,1]) H1
    routeAtom432x81 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,5,5,5,4,2,2,2,1,1]) H2
    routeAtom422x521 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x460 : Reach 40 [8,6,5,5,2,2,2,2,2,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,2,2]) (Route.start 5)
    routeAtom441x522 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,2,2,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[8,5,5,2,2,2,2,1]) H1
    routeAtom432x81 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,5,5,2,2,2,2,2,1]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x461 : Reach 40 [8,6,5,5,3,2,2,2,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,3,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[8,6,5,3,2,2,1]) H1
    routeAtom432x81 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,5,5,3,2,2,2,1,1]) H2
    routeAtom422x521 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x462 : Reach 40 [8,6,5,5,3,3,2,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,3,3,1]) H0
    routeAtom621x531 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[8,6,5,3,3,1,1]) H1
    routeAtom432x81 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,5,5,3,3,2,1,1,1]) H2
    routeAtom422x521 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x463 : Reach 40 [8,6,5,5,4,2,2,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,4,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[8,5,5,4,2,2,1]) H1
    routeAtom432x81 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,5,5,4,2,2,1,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x464 : Reach 40 [8,6,6,5,2,2,2,2,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,2,1]) (Route.start 5)
    routeAtom441x621 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,2,2,2,1]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[8,6,5,2,2,2,1,1]) H1
    routeAtom432x81 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,6,5,2,2,2,2,1,1]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x465 : Reach 40 [8,6,6,5,3,2,2,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,3,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[8,6,5,3,2,2,1]) H1
    routeAtom432x81 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,6,5,3,2,2,1,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x466 : Reach 40 [8,6,6,5,4,2,1,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,4,2,1]) H0
    routeAtom531x621 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[8,6,5,4,2,1,1]) H1
    routeAtom432x81 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,6,5,4,2,1,1,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x467 : Reach 40 [8,6,6,6,2,2,2,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,2,1]) (Route.start 5)
    routeAtom441x621 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,6,2,2,1,1]) H0
    routeAtom531x621 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[8,6,6,2,2,1,1,1]) H1
    routeAtom432x81 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,6,6,2,2,2,1,1,1]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x468 : Reach 40 [8,6,6,6,3,2,1,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,6,3,2,1]) H0
    routeAtom531x621 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[8,6,6,3,2,1,1]) H1
    routeAtom432x81 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,6,6,3,2,1,1,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x469 : Reach 40 [8,7,5,5,2,2,2,2,1,1] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[5,2,2]) (Route.start 5)
    routeAtom441x522 routeMove50x101 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[8,5,2,2]) H0
    routeAtom332x8 routeMove50x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,5,5,2,2,2,2]) H1
    routeAtom621x522 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,7,5,5,2,2,2,2,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x470 : Reach 40 [8,7,5,5,3,2,2,1,1,1] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[5,2,2]) (Route.start 5)
    routeAtom441x522 routeMove50x101 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[8,5,2,2]) H0
    routeAtom332x8 routeMove50x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,5,5,3,2,2,1]) H1
    routeAtom621x531 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,7,5,5,3,2,2,1,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x471 : Reach 40 [8,7,5,5,3,3,1,1,1,1] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[5,3,1]) (Route.start 5)
    routeAtom441x531 routeMove50x101 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[8,5,3,1]) H0
    routeAtom332x8 routeMove50x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,5,5,3,3,1,1]) H1
    routeAtom621x531 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,7,5,5,3,3,1,1,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x472 : Reach 40 [8,7,5,5,4,2,1,1,1,1] := by
  have H0 := Route.step (v:=[5,5,4,3,3,2,1,1]) (y:=[5,4]) (Route.start 5)
    routeAtom531x54 routeMove50x91 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,2]) (y:=[7,5,4,2]) H0
    routeAtom432x72 routeMove50x92 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,2]) (y:=[8,7,5,4,2,1]) H1
    routeAtom432x81 routeMove50x137 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,7,5,5,4,2,1,1,1,1]) H2
    routeAtom611x5111 routeMove50x138 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x473 : Reach 40 [8,7,6,5,2,2,2,1,1,1] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[6,2,1]) (Route.start 5)
    routeAtom441x621 routeMove50x101 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[8,6,2,1]) H0
    routeAtom332x8 routeMove50x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,6,5,2,2,2,1]) H1
    routeAtom621x522 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,7,6,5,2,2,2,1,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x474 : Reach 40 [8,7,6,5,3,2,1,1,1,1] := by
  have H0 := Route.step (v:=[5,5,4,3,3,2,1,1]) (y:=[6,3]) (Route.start 5)
    routeAtom531x63 routeMove50x91 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,2]) (y:=[7,6,3,2]) H0
    routeAtom432x72 routeMove50x92 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,2]) (y:=[8,7,6,3,2,1]) H1
    routeAtom432x81 routeMove50x137 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,7,6,5,3,2,1,1,1,1]) H2
    routeAtom611x5111 routeMove50x138 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x475 : Reach 40 [8,7,6,5,4,1,1,1,1,1] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x101 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[8,5,4]) H0
    routeAtom332x8 routeMove50x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,6,5,4,1,1,1]) H1
    routeAtom621x6111 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,7,6,5,4,1,1,1,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x476 : Reach 40 [8,7,6,6,2,2,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[8]) (Route.start 5)
    routeAtom332x8 routeMove50x32 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,5,3,2,2,1]) (y:=[8,6,2,1]) H0
    routeAtom441x621 routeMove50x33 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,6,6,2,2,1,1]) H1
    routeAtom441x621 routeMove50x34 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,7,6,6,2,2,1,1,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x477 : Reach 40 [8,7,6,6,3,1,1,1,1,1] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x101 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[8,6,3]) H0
    routeAtom332x8 routeMove50x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,6,6,3,1,1,1]) H1
    routeAtom621x6111 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,7,6,6,3,1,1,1,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x478 : Reach 40 [8,8,5,3,2,2,2,2,2,1] := by
  have H0 := Route.step (v:=[5,5,4,3,3,2,1,1]) (y:=[5,2,2]) (Route.start 5)
    routeAtom531x522 routeMove50x91 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,2]) (y:=[8,5,2,2,1]) H0
    routeAtom432x81 routeMove50x92 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,2]) (y:=[8,5,3,2,2,2,2,2,1]) H1
    routeAtom63x3222 routeMove50x93 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,8,5,3,2,2,2,2,2,1]) H2
    routeAtom4211x8 routeMove50x94 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x479 : Reach 40 [8,8,5,4,2,2,2,2,1,1] := by
  have H0 := Route.step (v:=[8,6,5,3,2]) (y:=[5,4]) (Route.start 5)
    routeAtom531x54 routeMove50x98 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,4,2,1,1]) (y:=[8,5,4,1]) H0
    routeAtom5211x81 routeMove50x104 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,3,2,2,1,1]) (y:=[8,8,5,4,1,1]) H1
    routeAtom432x81 routeMove50x90 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,8,5,4,2,2,2,2,1,1]) H2
    routeAtom44x2222 routeMove50x3 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x480 : Reach 40 [8,8,5,5,2,2,2,1,1,1] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[5,2,2]) (Route.start 5)
    routeAtom441x522 routeMove50x101 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[8,5,2,2]) H0
    routeAtom332x8 routeMove50x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,5,5,2,2,2,1,1]) H1
    routeAtom621x5211 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,8,5,5,2,2,2,1,1,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x481 : Reach 40 [8,8,5,5,3,2,1,1,1,1] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[5,3,1]) (Route.start 5)
    routeAtom441x531 routeMove50x101 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[8,5,3,1]) H0
    routeAtom332x8 routeMove50x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,5,5,3,2,1,1,1]) H1
    routeAtom621x5211 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,8,5,5,3,2,1,1,1,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x482 : Reach 40 [8,8,5,5,4,1,1,1,1,1] := by
  have H0 := Route.step (v:=[5,5,4,3,3,2,1,1]) (y:=[5,4]) (Route.start 5)
    routeAtom531x54 routeMove50x91 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,2]) (y:=[8,5,4,1]) H0
    routeAtom432x81 routeMove50x92 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,2]) (y:=[8,8,5,4,1,1]) H1
    routeAtom432x81 routeMove50x137 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,8,5,5,4,1,1,1,1,1]) H2
    routeAtom611x5111 routeMove50x138 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x483 : Reach 40 [8,8,6,5,2,2,1,1,1,1] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[5,2,2]) (Route.start 5)
    routeAtom441x522 routeMove50x101 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[8,5,2,2]) H0
    routeAtom332x8 routeMove50x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,6,5,2,2,1,1,1]) H1
    routeAtom621x6111 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,8,6,5,2,2,1,1,1,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x484 : Reach 40 [8,8,6,5,3,1,1,1,1,1] := by
  have H0 := Route.step (v:=[5,5,4,3,3,2,1,1]) (y:=[6,3]) (Route.start 5)
    routeAtom531x63 routeMove50x91 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,2]) (y:=[8,6,3,1]) H0
    routeAtom432x81 routeMove50x92 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,2]) (y:=[8,8,6,3,1,1]) H1
    routeAtom432x81 routeMove50x137 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,8,6,5,3,1,1,1,1,1]) H2
    routeAtom611x5111 routeMove50x138 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x485 : Reach 40 [8,8,6,6,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[6,2,1]) (Route.start 5)
    routeAtom441x621 routeMove50x101 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[8,6,2,1]) H0
    routeAtom332x8 routeMove50x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,6,6,2,1,1,1,1]) H1
    routeAtom621x6111 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,8,6,6,2,1,1,1,1,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x486 : Reach 40 [9,5,5,5,2,2,2,2,2,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,2,2]) H0
    routeAtom531x522 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,5,5,2,2,2,2]) H1
    routeAtom621x522 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,5,5,5,2,2,2,2,2,1]) H2
    routeAtom422x521 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x487 : Reach 40 [9,5,5,5,3,2,2,2,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,2,2]) H0
    routeAtom531x522 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,5,5,3,2,2,1]) H1
    routeAtom621x531 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,5,5,5,3,2,2,2,1,1]) H2
    routeAtom422x521 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x488 : Reach 40 [9,5,5,5,3,3,2,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,3,1]) H0
    routeAtom531x531 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,5,5,3,3,1,1]) H1
    routeAtom621x531 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,5,5,5,3,3,2,1,1,1]) H2
    routeAtom422x521 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x489 : Reach 40 [9,5,5,5,4,2,2,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,5,5,4,2,2]) H1
    routeAtom621x522 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,5,5,5,4,2,2,1,1,1]) H2
    routeAtom422x5111 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x490 : Reach 40 [9,5,5,5,4,3,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,5,5,4,3,1]) H1
    routeAtom621x531 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,5,5,5,4,3,1,1,1,1]) H2
    routeAtom422x5111 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x491 : Reach 40 [9,6,5,5,2,2,2,2,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,2,2]) H0
    routeAtom531x522 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,5,5,2,2,2,2]) H1
    routeAtom621x522 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,5,5,2,2,2,2,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x492 : Reach 40 [9,6,5,5,3,2,2,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,6,5,3,2,2]) H1
    routeAtom621x522 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,5,5,3,2,2,1,1,1]) H2
    routeAtom422x5111 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x493 : Reach 40 [9,6,5,5,3,3,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,6,5,3,3,1]) H1
    routeAtom621x531 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,5,5,3,3,1,1,1,1]) H2
    routeAtom422x5111 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x494 : Reach 40 [9,6,5,5,4,2,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,5,5,4,2,1,1]) H1
    routeAtom621x5211 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,5,5,4,2,1,1,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x495 : Reach 40 [9,6,6,4,2,2,2,2,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,2,1]) H0
    routeAtom531x621 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,6,4,2,2,2,1,1]) H1
    routeAtom621x4221 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,6,4,2,2,2,2,1,1]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x496 : Reach 40 [9,6,6,5,2,2,2,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,2,1]) H0
    routeAtom531x621 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,6,5,2,2,2,1]) H1
    routeAtom621x522 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,6,5,2,2,2,1,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x497 : Reach 40 [9,6,6,5,3,2,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,6,5,3,2,1,1]) H1
    routeAtom621x5211 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,6,5,3,2,1,1,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x498 : Reach 40 [9,6,6,5,4,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,6,5,4,1,1,1]) H1
    routeAtom621x6111 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,6,5,4,1,1,1,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x499 : Reach 40 [9,6,6,6,2,2,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,2,1]) H0
    routeAtom531x621 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,6,6,2,1,1,1,1]) H1
    routeAtom621x6111 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,6,6,2,2,1,1,1,1]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

def routeTable50Part4 : List (List ℕ) := [
  [9,9,6,6,1,1,1,1,1],
  [5,2,2,2,2,2,2,1,1,1],
  [6,5,2,2,2,1,1,1,1,1],
  [6,5,3,2,1,1,1,1,1,1],
  [6,5,4,1,1,1,1,1,1,1],
  [6,6,2,2,1,1,1,1,1,1],
  [6,6,3,1,1,1,1,1,1,1],
  [7,5,2,2,1,1,1,1,1,1],
  [7,5,3,1,1,1,1,1,1,1],
  [7,6,2,1,1,1,1,1,1,1],
  [8,5,2,1,1,1,1,1,1,1],
  [7,7,2,2,2,2,2,2,1,1],
  [8,5,2,2,2,2,2,2,2,1],
  [9,5,2,2,2,2,2,2,1,1],
  [9,6,2,2,2,2,2,1,1,1],
  [9,8,2,2,2,1,1,1,1,1],
  [9,8,3,2,1,1,1,1,1,1],
  [9,9,2,2,2,2,2,2,2,1],
  [5,5,5,5,4,3,2,2,2,2],
  [5,5,5,5,4,3,3,2,2,1],
  [5,5,5,5,4,4,2,2,2,1],
  [6,5,5,5,3,3,2,2,2,2],
  [6,5,5,5,4,2,2,2,2,2],
  [6,5,5,5,4,3,2,2,2,1],
  [6,5,5,5,4,4,2,2,1,1],
  [6,6,5,5,3,2,2,2,2,2],
  [6,6,5,5,3,3,2,2,2,1],
  [6,6,5,5,4,2,2,2,2,1],
  [6,6,5,5,4,3,2,2,1,1],
  [6,6,5,5,4,4,2,1,1,1],
  [6,6,6,5,3,2,2,2,2,1],
  [6,6,6,5,4,2,2,2,1,1],
  [6,6,6,6,3,2,2,2,1,1],
  [6,6,6,6,3,3,2,1,1,1],
  [7,5,5,5,3,2,2,2,2,2],
  [7,5,5,5,3,3,2,2,2,1],
  [7,5,5,5,4,2,2,2,2,1],
  [7,6,5,5,2,2,2,2,2,2],
  [7,6,5,5,3,2,2,2,2,1],
  [7,6,5,5,4,2,2,2,1,1],
  [7,6,6,5,2,2,2,2,2,1],
  [7,6,6,5,3,2,2,2,1,1],
  [7,6,6,5,3,3,2,1,1,1],
  [7,6,6,5,4,2,2,1,1,1],
  [7,6,6,6,2,2,2,2,1,1],
  [7,6,6,6,3,2,2,1,1,1],
  [7,7,5,5,2,2,2,2,2,1],
  [7,7,5,5,3,2,2,2,1,1],
  [7,7,5,5,3,3,2,1,1,1],
  [7,7,5,5,4,2,2,1,1,1],
  [7,7,5,5,4,3,1,1,1,1],
  [7,7,6,5,2,2,2,2,1,1],
  [7,7,6,5,3,2,2,1,1,1],
  [7,7,6,5,3,3,1,1,1,1],
  [7,7,6,5,4,2,1,1,1,1],
  [7,7,6,6,2,2,2,1,1,1],
  [7,7,6,6,3,2,1,1,1,1],
  [8,5,5,5,2,2,2,2,2,2],
  [8,5,5,5,3,2,2,2,2,1],
  [8,5,5,5,4,2,2,2,1,1],
  [8,6,5,5,2,2,2,2,2,1],
  [8,6,5,5,3,2,2,2,1,1],
  [8,6,5,5,3,3,2,1,1,1],
  [8,6,5,5,4,2,2,1,1,1],
  [8,6,6,5,2,2,2,2,1,1],
  [8,6,6,5,3,2,2,1,1,1],
  [8,6,6,5,4,2,1,1,1,1],
  [8,6,6,6,2,2,2,1,1,1],
  [8,6,6,6,3,2,1,1,1,1],
  [8,7,5,5,2,2,2,2,1,1],
  [8,7,5,5,3,2,2,1,1,1],
  [8,7,5,5,3,3,1,1,1,1],
  [8,7,5,5,4,2,1,1,1,1],
  [8,7,6,5,2,2,2,1,1,1],
  [8,7,6,5,3,2,1,1,1,1],
  [8,7,6,5,4,1,1,1,1,1],
  [8,7,6,6,2,2,1,1,1,1],
  [8,7,6,6,3,1,1,1,1,1],
  [8,8,5,3,2,2,2,2,2,1],
  [8,8,5,4,2,2,2,2,1,1],
  [8,8,5,5,2,2,2,1,1,1],
  [8,8,5,5,3,2,1,1,1,1],
  [8,8,5,5,4,1,1,1,1,1],
  [8,8,6,5,2,2,1,1,1,1],
  [8,8,6,5,3,1,1,1,1,1],
  [8,8,6,6,2,1,1,1,1,1],
  [9,5,5,5,2,2,2,2,2,1],
  [9,5,5,5,3,2,2,2,1,1],
  [9,5,5,5,3,3,2,1,1,1],
  [9,5,5,5,4,2,2,1,1,1],
  [9,5,5,5,4,3,1,1,1,1],
  [9,6,5,5,2,2,2,2,1,1],
  [9,6,5,5,3,2,2,1,1,1],
  [9,6,5,5,3,3,1,1,1,1],
  [9,6,5,5,4,2,1,1,1,1],
  [9,6,6,4,2,2,2,2,1,1],
  [9,6,6,5,2,2,2,1,1,1],
  [9,6,6,5,3,2,1,1,1,1],
  [9,6,6,5,4,1,1,1,1,1],
  [9,6,6,6,2,2,1,1,1,1]]

theorem routeTable50Part4_valid : ∀ w ∈ routeTable50Part4, Reach 40 w := by
  simp only [routeTable50Part4,List.forall_mem_cons]
  exact ⟨route50x400,
    route50x401,
    route50x402,
    route50x403,
    route50x404,
    route50x405,
    route50x406,
    route50x407,
    route50x408,
    route50x409,
    route50x410,
    route50x411,
    route50x412,
    route50x413,
    route50x414,
    route50x415,
    route50x416,
    route50x417,
    route50x418,
    route50x419,
    route50x420,
    route50x421,
    route50x422,
    route50x423,
    route50x424,
    route50x425,
    route50x426,
    route50x427,
    route50x428,
    route50x429,
    route50x430,
    route50x431,
    route50x432,
    route50x433,
    route50x434,
    route50x435,
    route50x436,
    route50x437,
    route50x438,
    route50x439,
    route50x440,
    route50x441,
    route50x442,
    route50x443,
    route50x444,
    route50x445,
    route50x446,
    route50x447,
    route50x448,
    route50x449,
    route50x450,
    route50x451,
    route50x452,
    route50x453,
    route50x454,
    route50x455,
    route50x456,
    route50x457,
    route50x458,
    route50x459,
    route50x460,
    route50x461,
    route50x462,
    route50x463,
    route50x464,
    route50x465,
    route50x466,
    route50x467,
    route50x468,
    route50x469,
    route50x470,
    route50x471,
    route50x472,
    route50x473,
    route50x474,
    route50x475,
    route50x476,
    route50x477,
    route50x478,
    route50x479,
    route50x480,
    route50x481,
    route50x482,
    route50x483,
    route50x484,
    route50x485,
    route50x486,
    route50x487,
    route50x488,
    route50x489,
    route50x490,
    route50x491,
    route50x492,
    route50x493,
    route50x494,
    route50x495,
    route50x496,
    route50x497,
    route50x498,
    route50x499,by simp⟩

#print axioms routeTable50Part4_valid
end
end KiwiLean.S0047.FiniteCore
