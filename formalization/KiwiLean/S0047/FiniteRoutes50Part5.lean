import KiwiLean.S0047.FiniteRoutes50Part4

namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem route50x500 : Reach 40 [9,6,6,6,3,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,6,6,3,1,1,1]) H1
    routeAtom621x6111 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,6,6,3,1,1,1,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x139 : ([9,7,5,2,1]++[6,2,1]).Perm [9,7,6,5,2,2,1,1] ∨ ShortTurn ([9,7,5,2,1]++[6,2,1]) [9,7,6,5,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem routeMove50x140 : ([9,7,6,5,2,2,1,1]++[3,3,3]).Perm [11,9,7,4,4,3,2,1,1] ∨ ShortTurn ([9,7,6,5,2,2,1,1]++[3,3,3]) [11,9,7,4,4,3,2,1,1] :=
  Or.inr (by decide +kernel)

theorem route50x501 : Reach 40 [9,7,5,2,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[9,7,5,2,1]) (y:=[7,2]) (Route.start 5)
    routeAtom3321x72 routeMove50x88 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,5,2,2,1,1]) (y:=[7,5,2,2,2]) H0
    routeAtom621x522 routeMove50x139 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1,1]) (y:=[9,7,5,2,2,2]) H1
    routeAtom333x9 routeMove50x140 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,7,5,2,2,2,2,2,2,2]) H2
    routeAtom62x2222 routeMove50x9 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x502 : Reach 40 [9,7,5,5,2,2,2,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,2,2]) H0
    routeAtom531x522 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,5,5,2,2,2,1]) H1
    routeAtom521x521 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,7,5,5,2,2,2,1,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x503 : Reach 40 [9,7,5,5,3,2,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,3,1]) H0
    routeAtom531x531 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,5,5,3,2,1,1]) H1
    routeAtom521x521 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,7,5,5,3,2,1,1,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x504 : Reach 40 [9,7,5,5,4,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,5,5,4,1,1,1]) H1
    routeAtom521x5111 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,7,5,5,4,1,1,1,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x505 : Reach 40 [9,7,6,5,2,2,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,2,2]) H0
    routeAtom531x522 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,5,2,2,1,1]) H1
    routeAtom521x611 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,7,6,5,2,2,1,1,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x506 : Reach 40 [9,7,6,5,3,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,5,3,1,1,1]) H1
    routeAtom521x5111 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,7,6,5,3,1,1,1,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x507 : Reach 40 [9,7,6,6,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,2,1]) H0
    routeAtom531x621 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,6,2,1,1,1]) H1
    routeAtom521x611 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,7,6,6,2,1,1,1,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x141 : ([9,7,5,3,3,3,2,1]++[6,2,1]).Perm [11,9,7,4,4,3,2,1,1] ∨ ShortTurn ([9,7,5,3,3,3,2,1]++[6,2,1]) [11,9,7,4,4,3,2,1,1] :=
  Or.inr (by decide +kernel)

theorem route50x508 : Reach 40 [9,8,5,2,2,2,2,2,2,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,3,2,1]) (y:=[9,8,1]) H0
    routeAtom3321x81 routeMove50x127 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1,1]) (y:=[9,8,5,2,2,1]) H1
    routeAtom621x522 routeMove50x141 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,5,2,2,2,2,2,2,1]) H2
    routeAtom62x2222 routeMove50x9 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x509 : Reach 40 [9,8,5,5,2,2,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,2,2]) H0
    routeAtom531x522 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,5,5,2,2,1,1,1]) H1
    routeAtom521x5111 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,5,5,2,2,1,1,1,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x510 : Reach 40 [9,8,5,5,3,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,3,1]) H0
    routeAtom531x531 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,5,5,3,1,1,1,1]) H1
    routeAtom521x5111 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,5,5,3,1,1,1,1,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x511 : Reach 40 [9,8,6,2,2,2,2,2,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,2,1]) H0
    routeAtom531x621 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,2,2,2,2,2,1]) H1
    routeAtom521x2222 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,6,2,2,2,2,2,1,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x512 : Reach 40 [9,8,6,5,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,2,1]) H0
    routeAtom531x621 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,5,2,1,1,1,1]) H1
    routeAtom521x5111 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,6,5,2,1,1,1,1,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x513 : Reach 40 [9,8,6,6,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,1,1,1]) H0
    routeAtom531x6111 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,6,1,1,1,1,1]) H1
    routeAtom521x611 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,6,6,1,1,1,1,1,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x514 : Reach 40 [9,9,5,2,2,2,2,2,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove50x42 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,9,5,2,1]) H1
    routeAtom521x521 routeMove50x43 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,9,5,2,2,2,2,2,1,1]) H2
    routeAtom621x22221 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x515 : Reach 40 [9,9,5,5,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove50x42 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,9,5,2,1]) H1
    routeAtom521x521 routeMove50x43 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,9,5,5,2,1,1,1,1,1]) H2
    routeAtom621x51111 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x516 : Reach 40 [9,9,6,2,2,2,2,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove50x42 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,9,6,1,1]) H1
    routeAtom521x611 routeMove50x43 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,9,6,2,2,2,2,1,1,1]) H2
    routeAtom621x22221 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x517 : Reach 40 [9,9,6,3,2,2,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove50x42 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,9,6,1,1]) H1
    routeAtom521x611 routeMove50x43 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,9,6,3,2,2,1,1,1,1]) H2
    routeAtom621x32211 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x518 : Reach 40 [9,9,6,4,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove50x42 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,9,6,1,1]) H1
    routeAtom521x611 routeMove50x43 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,9,6,4,2,1,1,1,1,1]) H2
    routeAtom621x42111 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x519 : Reach 40 [9,9,6,5,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove50x42 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,9,6,1,1]) H1
    routeAtom521x611 routeMove50x43 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,9,6,5,1,1,1,1,1,1]) H2
    routeAtom621x51111 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x142 : ([7,6,5,4,3,2,1]++[3,2,2,1]).Perm [11,9,6,4,3,2,1] ∨ ShortTurn ([7,6,5,4,3,2,1]++[3,2,2,1]) [11,9,6,4,3,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x143 : ([11,9,6,4,3,2,1]++[4,2,1]).Perm [11,9,6,4,4,3,2,2,1,1] ∨ ShortTurn ([11,9,6,4,3,2,1]++[4,2,1]) [11,9,6,4,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem routeMove50x144 : ([11,9,6,4,4,3,2,2,1,1]++[7]).Perm [11,9,7,6,4,4,3,2,2,1,1] ∨ ShortTurn ([11,9,6,4,4,3,2,2,1,1]++[7]) [11,9,7,6,4,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route50x520 : Reach 40 [6,5,2,2,1,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[11,9,6,4,3,2,1]) (y:=[6,2]) (Route.start 18)
    routeAtom3221x62 routeMove50x142 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,6,4,4,3,2,2,1,1]) (y:=[6,5,2,2]) H0
    routeAtom421x52 routeMove50x143 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,5,2,2,1,1,1,1,1,1,1]) H1
    routeAtom7x1111111 routeMove50x144 (by decide +kernel)
  exact Route.reach H2 (by decide)

theorem route50x521 : Reach 40 [9,8,2,2,1,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[9,8,7,4,2,1]) (y:=[9]) (Route.start 12)
    routeAtom333x9 routeMove50x28 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,7,4,4,3,2,2,1]) (y:=[9,8,1]) H0
    routeAtom432x81 routeMove50x120 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,1]) (y:=[9,8,2,2,1,1,1,1]) H1
    routeAtom61x22111 routeMove50x121 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,2,2,1,1,1,1,1,1,1]) H2
    routeAtom21x111 routeMove50x31 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x522 : Reach 40 [5,5,5,5,3,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,2,2]) (Route.start 5)
    routeAtom441x522 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,2,2,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[5,5,5,2,2,2,2,2,2]) H1
    routeAtom432x522 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[5,5,5,5,3,2,2,2,2,2,2]) H2
    routeAtom422x53 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x523 : Reach 40 [5,5,5,5,3,3,2,2,2,2,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,2,2]) (Route.start 5)
    routeAtom441x522 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,2,2,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[5,5,5,3,2,2,2,2,1]) H1
    routeAtom432x531 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[5,5,5,5,3,3,2,2,2,2,1]) H2
    routeAtom422x53 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x524 : Reach 40 [5,5,5,5,4,2,2,2,2,2,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,4,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[5,5,5,4,2,2,2,2]) H1
    routeAtom432x522 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[5,5,5,5,4,2,2,2,2,2,1]) H2
    routeAtom422x521 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x525 : Reach 40 [6,5,5,5,2,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,2,2]) (Route.start 5)
    routeAtom441x522 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,2,2,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[5,5,5,2,2,2,2,2,2]) H1
    routeAtom432x522 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,5,5,5,2,2,2,2,2,2,2]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x526 : Reach 40 [6,5,5,5,3,2,2,2,2,2,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,3,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[6,5,5,3,2,2,2,2]) H1
    routeAtom432x522 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,5,5,5,3,2,2,2,2,2,1]) H2
    routeAtom422x521 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x527 : Reach 40 [6,5,5,5,4,2,2,2,2,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,4,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[5,5,5,4,2,2,2,2]) H1
    routeAtom432x522 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,5,5,5,4,2,2,2,2,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x528 : Reach 40 [6,6,5,5,2,2,2,2,2,2,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,2,2]) (Route.start 5)
    routeAtom441x522 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,2,2,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[6,5,5,2,2,2,2,2,1]) H1
    routeAtom432x621 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,6,5,5,2,2,2,2,2,2,1]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x529 : Reach 40 [6,6,5,5,3,2,2,2,2,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,3,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[6,5,5,3,2,2,2,2]) H1
    routeAtom432x522 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,6,5,5,3,2,2,2,2,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x530 : Reach 40 [6,6,5,5,4,2,2,2,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,4,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[6,5,5,4,2,2,2,1]) H1
    routeAtom432x621 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,6,5,5,4,2,2,2,1,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x531 : Reach 40 [6,6,6,5,2,2,2,2,2,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,2,1]) (Route.start 5)
    routeAtom441x621 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,2,2,2,1]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[6,6,5,2,2,2,2,1,1]) H1
    routeAtom432x621 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,6,6,5,2,2,2,2,2,1,1]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x532 : Reach 40 [6,6,6,6,2,2,2,2,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,2,1]) (Route.start 5)
    routeAtom441x621 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,6,2,2,1,1]) H0
    routeAtom531x621 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[6,6,6,2,2,2,1,1,1]) H1
    routeAtom432x621 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,6,6,6,2,2,2,2,1,1,1]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x533 : Reach 40 [6,6,6,6,3,2,2,1,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,6,3,2,1]) H0
    routeAtom531x621 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[6,6,6,3,2,2,1,1]) H1
    routeAtom432x621 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,6,6,6,3,2,2,1,1,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x534 : Reach 40 [7,5,5,5,2,2,2,2,2,2,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,2,2]) (Route.start 5)
    routeAtom441x522 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,2,2,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[7,5,5,2,2,2,2,2]) H1
    routeAtom432x72 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,5,5,5,2,2,2,2,2,2,1]) H2
    routeAtom422x521 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x535 : Reach 40 [7,6,5,5,2,2,2,2,2,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,2,2]) (Route.start 5)
    routeAtom441x522 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,2,2,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[7,5,5,2,2,2,2,2]) H1
    routeAtom432x72 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,6,5,5,2,2,2,2,2,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x536 : Reach 40 [7,6,6,5,2,2,2,2,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,2,1]) (Route.start 5)
    routeAtom441x621 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,2,2,2,1]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[7,6,5,2,2,2,2,1]) H1
    routeAtom432x72 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,6,6,5,2,2,2,2,1,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x537 : Reach 40 [7,6,6,6,2,2,2,1,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,2,1]) (Route.start 5)
    routeAtom441x621 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,6,2,2,1,1]) H0
    routeAtom531x621 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[7,6,6,2,2,2,1,1]) H1
    routeAtom432x72 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,6,6,6,2,2,2,1,1,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x538 : Reach 40 [7,7,5,5,2,2,2,2,1,1,1] := by
  have H0 := Route.step (v:=[5,5,4,3,3,2,1,1]) (y:=[5,2,2]) (Route.start 5)
    routeAtom531x522 routeMove50x91 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,2]) (y:=[7,5,2,2,2]) H0
    routeAtom432x72 routeMove50x92 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,2]) (y:=[7,7,5,2,2,2,2]) H1
    routeAtom432x72 routeMove50x137 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,7,5,5,2,2,2,2,1,1,1]) H2
    routeAtom611x5111 routeMove50x138 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x539 : Reach 40 [7,7,5,5,3,2,2,1,1,1,1] := by
  have H0 := Route.step (v:=[5,5,4,3,3,2,1,1]) (y:=[5,3,1]) (Route.start 5)
    routeAtom531x531 routeMove50x91 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,2]) (y:=[7,5,3,2,1]) H0
    routeAtom432x72 routeMove50x92 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,2]) (y:=[7,7,5,3,2,2,1]) H1
    routeAtom432x72 routeMove50x137 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,7,5,5,3,2,2,1,1,1,1]) H2
    routeAtom611x5111 routeMove50x138 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x540 : Reach 40 [7,7,5,5,3,3,1,1,1,1,1] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[5,3,1]) (Route.start 5)
    routeAtom441x531 routeMove50x101 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[7,5,3,1,1]) H0
    routeAtom332x71 routeMove50x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[7,5,5,3,3,1,1,1]) H1
    routeAtom621x531 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,7,5,5,3,3,1,1,1,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x541 : Reach 40 [7,7,5,5,4,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[5,5,4,3,3,2,1,1]) (y:=[5,4]) (Route.start 5)
    routeAtom531x54 routeMove50x91 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,2]) (y:=[7,5,4,2]) H0
    routeAtom432x72 routeMove50x92 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,2]) (y:=[7,7,5,4,2,1,1]) H1
    routeAtom432x711 routeMove50x137 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,7,5,5,4,2,1,1,1,1,1]) H2
    routeAtom611x5111 routeMove50x138 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x542 : Reach 40 [7,7,6,5,4,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x101 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[7,5,4,1]) H0
    routeAtom332x71 routeMove50x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[7,6,5,4,1,1,1,1]) H1
    routeAtom621x6111 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,7,6,5,4,1,1,1,1,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x543 : Reach 40 [7,7,6,6,2,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[5,4,4,3,3,2,2,1]) (y:=[7,2]) (Route.start 5)
    routeAtom432x72 routeMove50x125 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[7,6,2,2]) H0
    routeAtom431x62 routeMove50x126 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[7,6,6,2,2,1,1,1]) H1
    routeAtom621x6111 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,7,6,6,2,2,1,1,1,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x544 : Reach 40 [7,7,6,6,3,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x101 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[7,6,3,1]) H0
    routeAtom332x71 routeMove50x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[7,6,6,3,1,1,1,1]) H1
    routeAtom621x6111 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,7,6,6,3,1,1,1,1,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x545 : Reach 40 [8,5,5,5,2,2,2,2,2,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,2,2]) (Route.start 5)
    routeAtom441x522 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,2,2,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[8,5,5,2,2,2,2,1]) H1
    routeAtom432x81 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,5,5,5,2,2,2,2,2,1,1]) H2
    routeAtom422x521 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x546 : Reach 40 [8,6,5,5,2,2,2,2,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,2,2]) (Route.start 5)
    routeAtom441x522 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,2,2,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[8,5,5,2,2,2,2,1]) H1
    routeAtom432x81 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,5,5,2,2,2,2,1,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x547 : Reach 40 [8,6,6,5,2,2,2,1,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,2,1]) (Route.start 5)
    routeAtom441x621 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,2,2,2,1]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[8,6,5,2,2,2,1,1]) H1
    routeAtom432x81 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,6,5,2,2,2,1,1,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x548 : Reach 40 [8,6,6,5,4,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,4,1,1,1]) H0
    routeAtom621x6111 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[8,6,5,4,1,1,1,1]) H1
    routeAtom432x81 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,6,5,4,1,1,1,1,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x549 : Reach 40 [8,6,6,6,2,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,2,1]) (Route.start 5)
    routeAtom441x621 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,6,2,2,1,1]) H0
    routeAtom531x621 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[8,6,6,2,2,1,1,1]) H1
    routeAtom432x81 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,6,6,2,2,1,1,1,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x550 : Reach 40 [8,6,6,6,3,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,6,3,1,1,1]) H0
    routeAtom621x6111 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[8,6,6,3,1,1,1,1]) H1
    routeAtom432x81 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,6,6,3,1,1,1,1,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x551 : Reach 40 [8,7,5,5,4,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[5,5,4,3,3,2,1,1]) (y:=[5,4]) (Route.start 5)
    routeAtom531x54 routeMove50x91 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,2]) (y:=[8,5,4,1]) H0
    routeAtom432x81 routeMove50x92 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,2]) (y:=[8,7,5,4,1,1,1]) H1
    routeAtom432x711 routeMove50x137 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,7,5,5,4,1,1,1,1,1,1]) H2
    routeAtom611x5111 routeMove50x138 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x552 : Reach 40 [8,7,6,6,2,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[6,2,1]) (Route.start 5)
    routeAtom441x621 routeMove50x101 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[8,6,2,1]) H0
    routeAtom332x8 routeMove50x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,6,6,2,1,1,1,1]) H1
    routeAtom621x6111 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,7,6,6,2,1,1,1,1,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x553 : Reach 40 [8,8,6,5,2,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[5,5,4,3,3,2,1,1]) (y:=[6,2,1]) (Route.start 5)
    routeAtom531x621 routeMove50x91 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,2]) (y:=[8,6,2,1,1]) H0
    routeAtom432x81 routeMove50x92 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,2]) (y:=[8,8,6,2,1,1,1]) H1
    routeAtom432x81 routeMove50x137 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,8,6,5,2,1,1,1,1,1,1]) H2
    routeAtom611x5111 routeMove50x138 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x554 : Reach 40 [8,8,6,6,1,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[6,1,1,1]) (Route.start 5)
    routeAtom441x6111 routeMove50x101 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[8,6,1,1,1]) H0
    routeAtom332x8 routeMove50x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,6,6,1,1,1,1,1,1]) H1
    routeAtom621x6111 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,8,6,6,1,1,1,1,1,1,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x555 : Reach 40 [9,5,5,5,2,2,2,2,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,2,2]) H0
    routeAtom531x522 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,5,5,2,2,2,2]) H1
    routeAtom621x522 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,5,5,5,2,2,2,2,1,1,1]) H2
    routeAtom422x5111 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x556 : Reach 40 [9,5,5,5,3,2,2,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,2,2]) H0
    routeAtom531x522 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,5,5,3,2,2,1]) H1
    routeAtom621x531 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,5,5,5,3,2,2,1,1,1,1]) H2
    routeAtom422x5111 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x557 : Reach 40 [9,5,5,5,3,3,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,3,1]) H0
    routeAtom531x531 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,5,5,3,3,1,1]) H1
    routeAtom621x531 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,5,5,5,3,3,1,1,1,1,1]) H2
    routeAtom422x5111 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x558 : Reach 40 [9,5,5,5,4,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,5,5,4,2,1,1]) H1
    routeAtom621x5211 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,5,5,5,4,2,1,1,1,1,1]) H2
    routeAtom422x5111 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x559 : Reach 40 [9,6,5,5,2,2,2,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,2,1]) H0
    routeAtom531x621 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,6,5,2,2,2,1]) H1
    routeAtom621x522 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,5,5,2,2,2,1,1,1,1]) H2
    routeAtom422x5111 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x560 : Reach 40 [9,6,5,5,3,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,6,5,3,2,1,1]) H1
    routeAtom621x5211 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,5,5,3,2,1,1,1,1,1]) H2
    routeAtom422x5111 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x561 : Reach 40 [9,6,5,5,4,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,6,5,4,1,1,1]) H1
    routeAtom621x6111 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,5,5,4,1,1,1,1,1,1]) H2
    routeAtom422x5111 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x562 : Reach 40 [9,6,6,5,2,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,2,2]) H0
    routeAtom531x522 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,6,5,2,2,1,1,1]) H1
    routeAtom621x6111 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,6,5,2,2,1,1,1,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x563 : Reach 40 [9,6,6,5,3,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,6,6,3,1,1,1]) H1
    routeAtom621x6111 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,6,5,3,1,1,1,1,1,1]) H2
    routeAtom422x5111 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x564 : Reach 40 [9,6,6,6,2,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,2,1]) H0
    routeAtom531x621 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,6,6,2,1,1,1,1]) H1
    routeAtom621x6111 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,6,6,2,1,1,1,1,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x565 : Reach 40 [9,7,5,5,2,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,2,2]) H0
    routeAtom531x522 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,5,5,2,2,1,1,1]) H1
    routeAtom521x5111 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,7,5,5,2,2,1,1,1,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x566 : Reach 40 [9,7,5,5,3,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,3,1]) H0
    routeAtom531x531 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,5,5,3,1,1,1,1]) H1
    routeAtom521x5111 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,7,5,5,3,1,1,1,1,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x567 : Reach 40 [9,7,6,5,2,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,2,1]) H0
    routeAtom531x621 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,5,2,1,1,1,1]) H1
    routeAtom521x5111 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,7,6,5,2,1,1,1,1,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x568 : Reach 40 [9,7,6,6,1,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,1,1,1]) H0
    routeAtom531x6111 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,6,1,1,1,1,1]) H1
    routeAtom521x611 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,7,6,6,1,1,1,1,1,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x569 : Reach 40 [9,8,5,5,2,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,2,1,1]) H0
    routeAtom531x5211 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,5,5,2,1,1,1,1,1]) H1
    routeAtom521x5111 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,5,5,2,1,1,1,1,1,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x570 : Reach 40 [9,8,6,5,1,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,1,1,1]) H0
    routeAtom531x6111 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,5,1,1,1,1,1,1]) H1
    routeAtom521x5111 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,6,5,1,1,1,1,1,1,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x571 : Reach 40 [9,9,5,5,1,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove50x42 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,9,5,1,1,1]) H1
    routeAtom521x5111 routeMove50x43 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,9,5,5,1,1,1,1,1,1,1]) H2
    routeAtom621x51111 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x572 : Reach 40 [9,9,6,4,1,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove50x42 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,9,6,1,1]) H1
    routeAtom521x611 routeMove50x43 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,9,6,4,1,1,1,1,1,1,1]) H2
    routeAtom621x411111 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x573 : Reach 40 [5,5,5,5,2,2,2,2,2,2,2,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,2,2]) (Route.start 5)
    routeAtom441x522 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,2,2,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[5,5,5,2,2,2,2,2,2]) H1
    routeAtom432x522 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[5,5,5,5,2,2,2,2,2,2,2,1]) H2
    routeAtom422x521 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x574 : Reach 40 [6,5,5,5,2,2,2,2,2,2,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,2,2]) (Route.start 5)
    routeAtom441x522 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,2,2,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[5,5,5,2,2,2,2,2,2]) H1
    routeAtom432x522 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,5,5,5,2,2,2,2,2,2,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x575 : Reach 40 [6,6,5,5,2,2,2,2,2,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,2,2]) (Route.start 5)
    routeAtom441x522 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,2,2,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[6,5,5,2,2,2,2,2,1]) H1
    routeAtom432x621 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,6,5,5,2,2,2,2,2,1,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x576 : Reach 40 [6,6,6,6,2,2,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,2,1]) (Route.start 5)
    routeAtom441x621 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,6,2,2,1,1]) H0
    routeAtom531x621 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[6,6,6,2,2,2,1,1,1]) H1
    routeAtom432x621 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,6,6,6,2,2,2,1,1,1,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x577 : Reach 40 [7,7,5,5,4,1,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[5,5,4,3,3,2,1,1]) (y:=[5,4]) (Route.start 5)
    routeAtom531x54 routeMove50x91 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,2]) (y:=[7,5,4,1,1]) H0
    routeAtom432x711 routeMove50x92 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,2]) (y:=[7,7,5,4,1,1,1,1]) H1
    routeAtom432x711 routeMove50x137 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,7,5,5,4,1,1,1,1,1,1,1]) H2
    routeAtom611x5111 routeMove50x138 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x578 : Reach 40 [8,6,6,6,2,1,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,2,1]) (Route.start 5)
    routeAtom441x621 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,6,2,1,1,1,1]) H0
    routeAtom621x6111 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[8,6,6,2,1,1,1,1,1]) H1
    routeAtom432x81 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,6,6,2,1,1,1,1,1,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x579 : Reach 40 [9,5,5,5,2,2,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,2,2]) H0
    routeAtom531x522 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,5,5,2,2,2,1,1]) H1
    routeAtom621x5211 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,5,5,5,2,2,2,1,1,1,1,1]) H2
    routeAtom422x5111 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x580 : Reach 40 [9,5,5,5,3,2,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,3,1]) H0
    routeAtom531x531 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,5,5,3,2,1,1,1]) H1
    routeAtom621x5211 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,5,5,5,3,2,1,1,1,1,1,1]) H2
    routeAtom422x5111 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x581 : Reach 40 [9,5,5,5,4,1,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,5,5,4,1,1,1,1]) H1
    routeAtom621x51111 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,5,5,5,4,1,1,1,1,1,1,1]) H2
    routeAtom422x5111 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x582 : Reach 40 [9,6,5,5,2,2,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,2,2]) H0
    routeAtom531x522 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,6,5,2,2,1,1,1]) H1
    routeAtom621x6111 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,5,5,2,2,1,1,1,1,1,1]) H2
    routeAtom422x5111 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x583 : Reach 40 [9,7,5,5,2,1,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,2,1,1]) H0
    routeAtom531x5211 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,5,5,2,1,1,1,1,1]) H1
    routeAtom521x5111 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,7,5,5,2,1,1,1,1,1,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x584 : Reach 40 [9,5,5,5,2,2,1,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,2,2]) H0
    routeAtom531x522 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,5,5,2,2,1,1,1,1]) H1
    routeAtom621x51111 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,5,5,5,2,2,1,1,1,1,1,1,1]) H2
    routeAtom422x5111 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

def routeTable50Part5 : List (List ℕ) := [
  [9,6,6,6,3,1,1,1,1,1],
  [9,7,5,2,2,2,2,2,2,2],
  [9,7,5,5,2,2,2,1,1,1],
  [9,7,5,5,3,2,1,1,1,1],
  [9,7,5,5,4,1,1,1,1,1],
  [9,7,6,5,2,2,1,1,1,1],
  [9,7,6,5,3,1,1,1,1,1],
  [9,7,6,6,2,1,1,1,1,1],
  [9,8,5,2,2,2,2,2,2,1],
  [9,8,5,5,2,2,1,1,1,1],
  [9,8,5,5,3,1,1,1,1,1],
  [9,8,6,2,2,2,2,2,1,1],
  [9,8,6,5,2,1,1,1,1,1],
  [9,8,6,6,1,1,1,1,1,1],
  [9,9,5,2,2,2,2,2,1,1],
  [9,9,5,5,2,1,1,1,1,1],
  [9,9,6,2,2,2,2,1,1,1],
  [9,9,6,3,2,2,1,1,1,1],
  [9,9,6,4,2,1,1,1,1,1],
  [9,9,6,5,1,1,1,1,1,1],
  [6,5,2,2,1,1,1,1,1,1,1],
  [9,8,2,2,1,1,1,1,1,1,1],
  [5,5,5,5,3,2,2,2,2,2,2],
  [5,5,5,5,3,3,2,2,2,2,1],
  [5,5,5,5,4,2,2,2,2,2,1],
  [6,5,5,5,2,2,2,2,2,2,2],
  [6,5,5,5,3,2,2,2,2,2,1],
  [6,5,5,5,4,2,2,2,2,1,1],
  [6,6,5,5,2,2,2,2,2,2,1],
  [6,6,5,5,3,2,2,2,2,1,1],
  [6,6,5,5,4,2,2,2,1,1,1],
  [6,6,6,5,2,2,2,2,2,1,1],
  [6,6,6,6,2,2,2,2,1,1,1],
  [6,6,6,6,3,2,2,1,1,1,1],
  [7,5,5,5,2,2,2,2,2,2,1],
  [7,6,5,5,2,2,2,2,2,1,1],
  [7,6,6,5,2,2,2,2,1,1,1],
  [7,6,6,6,2,2,2,1,1,1,1],
  [7,7,5,5,2,2,2,2,1,1,1],
  [7,7,5,5,3,2,2,1,1,1,1],
  [7,7,5,5,3,3,1,1,1,1,1],
  [7,7,5,5,4,2,1,1,1,1,1],
  [7,7,6,5,4,1,1,1,1,1,1],
  [7,7,6,6,2,2,1,1,1,1,1],
  [7,7,6,6,3,1,1,1,1,1,1],
  [8,5,5,5,2,2,2,2,2,1,1],
  [8,6,5,5,2,2,2,2,1,1,1],
  [8,6,6,5,2,2,2,1,1,1,1],
  [8,6,6,5,4,1,1,1,1,1,1],
  [8,6,6,6,2,2,1,1,1,1,1],
  [8,6,6,6,3,1,1,1,1,1,1],
  [8,7,5,5,4,1,1,1,1,1,1],
  [8,7,6,6,2,1,1,1,1,1,1],
  [8,8,6,5,2,1,1,1,1,1,1],
  [8,8,6,6,1,1,1,1,1,1,1],
  [9,5,5,5,2,2,2,2,1,1,1],
  [9,5,5,5,3,2,2,1,1,1,1],
  [9,5,5,5,3,3,1,1,1,1,1],
  [9,5,5,5,4,2,1,1,1,1,1],
  [9,6,5,5,2,2,2,1,1,1,1],
  [9,6,5,5,3,2,1,1,1,1,1],
  [9,6,5,5,4,1,1,1,1,1,1],
  [9,6,6,5,2,2,1,1,1,1,1],
  [9,6,6,5,3,1,1,1,1,1,1],
  [9,6,6,6,2,1,1,1,1,1,1],
  [9,7,5,5,2,2,1,1,1,1,1],
  [9,7,5,5,3,1,1,1,1,1,1],
  [9,7,6,5,2,1,1,1,1,1,1],
  [9,7,6,6,1,1,1,1,1,1,1],
  [9,8,5,5,2,1,1,1,1,1,1],
  [9,8,6,5,1,1,1,1,1,1,1],
  [9,9,5,5,1,1,1,1,1,1,1],
  [9,9,6,4,1,1,1,1,1,1,1],
  [5,5,5,5,2,2,2,2,2,2,2,1],
  [6,5,5,5,2,2,2,2,2,2,1,1],
  [6,6,5,5,2,2,2,2,2,1,1,1],
  [6,6,6,6,2,2,2,1,1,1,1,1],
  [7,7,5,5,4,1,1,1,1,1,1,1],
  [8,6,6,6,2,1,1,1,1,1,1,1],
  [9,5,5,5,2,2,2,1,1,1,1,1],
  [9,5,5,5,3,2,1,1,1,1,1,1],
  [9,5,5,5,4,1,1,1,1,1,1,1],
  [9,6,5,5,2,2,1,1,1,1,1,1],
  [9,7,5,5,2,1,1,1,1,1,1,1],
  [9,5,5,5,2,2,1,1,1,1,1,1,1]]

theorem routeTable50Part5_valid : ∀ w ∈ routeTable50Part5, Reach 40 w := by
  simp only [routeTable50Part5,List.forall_mem_cons]
  exact ⟨route50x500,
    route50x501,
    route50x502,
    route50x503,
    route50x504,
    route50x505,
    route50x506,
    route50x507,
    route50x508,
    route50x509,
    route50x510,
    route50x511,
    route50x512,
    route50x513,
    route50x514,
    route50x515,
    route50x516,
    route50x517,
    route50x518,
    route50x519,
    route50x520,
    route50x521,
    route50x522,
    route50x523,
    route50x524,
    route50x525,
    route50x526,
    route50x527,
    route50x528,
    route50x529,
    route50x530,
    route50x531,
    route50x532,
    route50x533,
    route50x534,
    route50x535,
    route50x536,
    route50x537,
    route50x538,
    route50x539,
    route50x540,
    route50x541,
    route50x542,
    route50x543,
    route50x544,
    route50x545,
    route50x546,
    route50x547,
    route50x548,
    route50x549,
    route50x550,
    route50x551,
    route50x552,
    route50x553,
    route50x554,
    route50x555,
    route50x556,
    route50x557,
    route50x558,
    route50x559,
    route50x560,
    route50x561,
    route50x562,
    route50x563,
    route50x564,
    route50x565,
    route50x566,
    route50x567,
    route50x568,
    route50x569,
    route50x570,
    route50x571,
    route50x572,
    route50x573,
    route50x574,
    route50x575,
    route50x576,
    route50x577,
    route50x578,
    route50x579,
    route50x580,
    route50x581,
    route50x582,
    route50x583,
    route50x584,by simp⟩

#print axioms routeTable50Part5_valid
end
end KiwiLean.S0047.FiniteCore
