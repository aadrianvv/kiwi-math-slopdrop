import KiwiLean.S0047.FiniteRoutes50Part2

namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem route50x300 : Reach 40 [7,7,5,5,4,4,1,1,1] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[7,1]) (Route.start 5)
    routeAtom332x71 routeMove50x32 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,5,3,2,2,1]) (y:=[7,5,4,1]) H0
    routeAtom441x54 routeMove50x33 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[7,5,5,4,4,1]) H1
    routeAtom441x54 routeMove50x34 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,7,5,5,4,4,1,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x301 : Reach 40 [7,7,6,5,2,2,2,2,2] := by
  have H0 := Route.step (v:=[5,4,4,3,3,2,2,1]) (y:=[7,2]) (Route.start 5)
    routeAtom432x72 routeMove50x125 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[7,6,2,2]) H0
    routeAtom431x62 routeMove50x126 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[7,6,5,2,2,2,2]) H1
    routeAtom621x522 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,7,6,5,2,2,2,2,2]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x302 : Reach 40 [7,7,6,5,3,2,2,2,1] := by
  have H0 := Route.step (v:=[5,4,4,3,3,2,2,1]) (y:=[7,2]) (Route.start 5)
    routeAtom432x72 routeMove50x125 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[7,6,2,2]) H0
    routeAtom431x62 routeMove50x126 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[7,6,5,3,2,2,1]) H1
    routeAtom621x531 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,7,6,5,3,2,2,2,1]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x303 : Reach 40 [7,7,6,5,3,3,2,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[7,6,3,2]) H0
    routeAtom432x72 routeMove50x87 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[7,6,5,3,3,2]) H1
    routeAtom521x53 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,7,6,5,3,3,2,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x304 : Reach 40 [7,7,6,5,4,2,2,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[7,5,4,2]) H0
    routeAtom432x72 routeMove50x87 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[7,6,5,4,2,1,1]) H1
    routeAtom521x611 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,7,6,5,4,2,2,1,1]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x305 : Reach 40 [7,7,6,5,4,3,1,1,1] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[7,1]) (Route.start 5)
    routeAtom332x71 routeMove50x32 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,5,3,2,2,1]) (y:=[7,5,4,1]) H0
    routeAtom441x54 routeMove50x33 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[7,6,5,4,3,1]) H1
    routeAtom441x63 routeMove50x34 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,7,6,5,4,3,1,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x306 : Reach 40 [7,7,6,6,3,2,2,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[7,6,3,2]) H0
    routeAtom432x72 routeMove50x87 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[7,6,6,3,2,1,1]) H1
    routeAtom521x611 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,7,6,6,3,2,2,1,1]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x307 : Reach 40 [7,7,6,6,3,3,1,1,1] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[7,1]) (Route.start 5)
    routeAtom332x71 routeMove50x32 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,5,3,2,2,1]) (y:=[7,6,3,1]) H0
    routeAtom441x63 routeMove50x33 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[7,6,6,3,3,1]) H1
    routeAtom441x63 routeMove50x34 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,7,6,6,3,3,1,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x308 : Reach 40 [8,5,5,5,4,2,2,2,2] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x101 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[8,5,4]) H0
    routeAtom332x8 routeMove50x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,5,5,4,2,2]) H1
    routeAtom621x522 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,5,5,5,4,2,2,2,2]) H2
    routeAtom432x522 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x309 : Reach 40 [8,5,5,5,4,3,2,2,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,4,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[8,5,5,4,2,2,1]) H1
    routeAtom432x81 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,5,5,5,4,3,2,2,1]) H2
    routeAtom422x53 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x310 : Reach 40 [8,5,5,5,4,4,2,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,4,4]) H0
    routeAtom531x54 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[8,5,5,4,4,1]) H1
    routeAtom432x81 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,5,5,5,4,4,2,1,1]) H2
    routeAtom422x521 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x311 : Reach 40 [8,6,5,5,3,2,2,2,2] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x101 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[8,6,3]) H0
    routeAtom332x8 routeMove50x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,6,5,3,2,2]) H1
    routeAtom621x522 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,5,5,3,2,2,2,2]) H2
    routeAtom432x522 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x312 : Reach 40 [8,6,5,5,3,3,2,2,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,3,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[8,6,5,3,2,2,1]) H1
    routeAtom432x81 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,5,5,3,3,2,2,1]) H2
    routeAtom422x53 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x313 : Reach 40 [8,6,5,5,3,3,3,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,3,3,1]) H0
    routeAtom621x531 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[8,6,5,3,3,1,1]) H1
    routeAtom432x81 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,5,5,3,3,3,1,1]) H2
    routeAtom422x53 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x314 : Reach 40 [8,6,5,5,4,2,2,2,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,4,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[8,5,5,4,2,2,1]) H1
    routeAtom432x81 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,5,5,4,2,2,2,1]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x315 : Reach 40 [8,6,5,5,4,3,2,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,4,3]) H0
    routeAtom531x63 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[8,6,5,4,3,1]) H1
    routeAtom432x81 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,5,5,4,3,2,1,1]) H2
    routeAtom422x521 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x316 : Reach 40 [8,6,5,5,4,4,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,4,4]) H0
    routeAtom531x54 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[8,5,5,4,4,1]) H1
    routeAtom432x81 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,5,5,4,4,1,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x317 : Reach 40 [8,6,6,4,4,3,2,1,1] := by
  have H0 := Route.step (v:=[9,7,4,3,1]) (y:=[8,1]) (Route.start 5)
    routeAtom4221x81 routeMove50x84 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,4,4,4,3,1,1]) (y:=[8,6,3,1]) H0
    routeAtom441x63 routeMove50x85 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,3,2,2,1,1]) (y:=[8,6,6,3,2,1,1]) H1
    routeAtom522x621 routeMove50x86 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,6,4,4,3,2,1,1]) H2
    routeAtom44x44 routeMove50x3 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x318 : Reach 40 [8,6,6,5,3,2,2,2,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,3,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[8,6,5,3,2,2,1]) H1
    routeAtom432x81 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,6,5,3,2,2,2,1]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x319 : Reach 40 [8,6,6,5,3,3,2,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,6,3,3]) H0
    routeAtom531x63 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[8,6,6,3,3,1]) H1
    routeAtom432x81 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,6,5,3,3,2,1,1]) H2
    routeAtom422x521 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x320 : Reach 40 [8,6,6,5,4,2,2,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,4,2,1]) H0
    routeAtom531x621 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[8,6,5,4,2,1,1]) H1
    routeAtom432x81 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,6,5,4,2,2,1,1]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x321 : Reach 40 [8,6,6,5,4,3,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,4,3]) H0
    routeAtom531x63 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[8,6,5,4,3,1]) H1
    routeAtom432x81 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,6,5,4,3,1,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x322 : Reach 40 [8,6,6,6,3,2,2,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,6,3,2,1]) H0
    routeAtom531x621 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[8,6,6,3,2,1,1]) H1
    routeAtom432x81 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,6,6,3,2,2,1,1]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x323 : Reach 40 [8,6,6,6,3,3,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,6,3,3]) H0
    routeAtom531x63 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[8,6,6,3,3,1]) H1
    routeAtom432x81 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,6,6,3,3,1,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x324 : Reach 40 [8,7,5,4,4,2,2,2,1] := by
  have H0 := Route.step (v:=[9,7,5,2,1]) (y:=[7,2]) (Route.start 5)
    routeAtom3321x72 routeMove50x88 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,4,2,1,1]) (y:=[7,5,4,2]) H0
    routeAtom441x54 routeMove50x89 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,3,2,2,1,1]) (y:=[8,7,5,4,2,1]) H1
    routeAtom432x81 routeMove50x90 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,7,5,4,4,2,2,2,1]) H2
    routeAtom44x422 routeMove50x3 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x325 : Reach 40 [8,7,5,5,2,2,2,2,2] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[5,2,2]) (Route.start 5)
    routeAtom441x522 routeMove50x101 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[8,5,2,2]) H0
    routeAtom332x8 routeMove50x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,5,5,2,2,2,2]) H1
    routeAtom621x522 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,7,5,5,2,2,2,2,2]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x326 : Reach 40 [8,7,5,5,3,2,2,2,1] := by
  have H0 := Route.step (v:=[5,4,4,3,3,2,2,1]) (y:=[7,2]) (Route.start 5)
    routeAtom432x72 routeMove50x125 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[7,5,3,2]) H0
    routeAtom431x53 routeMove50x126 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[7,5,5,3,2,2,2]) H1
    routeAtom621x522 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,7,5,5,3,2,2,2,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x327 : Reach 40 [8,7,5,5,3,3,2,1,1] := by
  have H0 := Route.step (v:=[5,4,4,3,3,2,2,1]) (y:=[7,2]) (Route.start 5)
    routeAtom432x72 routeMove50x125 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[7,5,3,2]) H0
    routeAtom431x53 routeMove50x126 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[7,5,5,3,3,2,1]) H1
    routeAtom621x531 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,7,5,5,3,3,2,1,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x328 : Reach 40 [8,7,5,5,4,2,2,1,1] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x101 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[8,5,4]) H0
    routeAtom332x8 routeMove50x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,5,5,4,2,2]) H1
    routeAtom621x522 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,7,5,5,4,2,2,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x329 : Reach 40 [8,7,5,5,4,3,1,1,1] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x101 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[8,5,4]) H0
    routeAtom332x8 routeMove50x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,5,5,4,3,1]) H1
    routeAtom621x531 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,7,5,5,4,3,1,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x330 : Reach 40 [8,7,6,5,2,2,2,2,1] := by
  have H0 := Route.step (v:=[5,4,4,3,3,2,2,1]) (y:=[7,2]) (Route.start 5)
    routeAtom432x72 routeMove50x125 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[7,6,2,2]) H0
    routeAtom431x62 routeMove50x126 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[7,6,5,2,2,2,2]) H1
    routeAtom621x522 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,7,6,5,2,2,2,2,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x331 : Reach 40 [8,7,6,5,3,2,2,1,1] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x101 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[8,6,3]) H0
    routeAtom332x8 routeMove50x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,6,5,3,2,2]) H1
    routeAtom621x522 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,7,6,5,3,2,2,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x332 : Reach 40 [8,7,6,5,3,3,1,1,1] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x101 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[8,6,3]) H0
    routeAtom332x8 routeMove50x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,6,5,3,3,1]) H1
    routeAtom621x531 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,7,6,5,3,3,1,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x333 : Reach 40 [8,7,6,5,4,2,1,1,1] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[8]) (Route.start 5)
    routeAtom332x8 routeMove50x32 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,5,3,2,2,1]) (y:=[8,5,4]) H0
    routeAtom441x54 routeMove50x33 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,6,5,4,2,1]) H1
    routeAtom441x621 routeMove50x34 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,7,6,5,4,2,1,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x334 : Reach 40 [8,7,6,6,2,2,2,1,1] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[8]) (Route.start 5)
    routeAtom332x8 routeMove50x32 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,5,3,2,2,1]) (y:=[8,6,2,1]) H0
    routeAtom441x621 routeMove50x33 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,6,6,2,2,1,1]) H1
    routeAtom441x621 routeMove50x34 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,7,6,6,2,2,2,1,1]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x335 : Reach 40 [8,7,6,6,3,2,1,1,1] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[8]) (Route.start 5)
    routeAtom332x8 routeMove50x32 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,5,3,2,2,1]) (y:=[8,6,3]) H0
    routeAtom441x63 routeMove50x33 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,6,6,3,2,1]) H1
    routeAtom441x621 routeMove50x34 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,7,6,6,3,2,1,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x336 : Reach 40 [8,8,5,4,3,2,2,2,1] := by
  have H0 := Route.step (v:=[5,5,4,3,3,2,1,1]) (y:=[5,4]) (Route.start 5)
    routeAtom531x54 routeMove50x91 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,2]) (y:=[8,5,4,1]) H0
    routeAtom432x81 routeMove50x92 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,2]) (y:=[8,5,4,3,2,2,2,1]) H1
    routeAtom63x3222 routeMove50x93 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,8,5,4,3,2,2,2,1]) H2
    routeAtom4211x8 routeMove50x94 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x337 : Reach 40 [8,8,5,4,4,2,2,1,1] := by
  have H0 := Route.step (v:=[8,6,5,3,2]) (y:=[5,4]) (Route.start 5)
    routeAtom531x54 routeMove50x98 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,4,2,1,1]) (y:=[8,5,4,1]) H0
    routeAtom5211x81 routeMove50x104 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,3,2,2,1,1]) (y:=[8,8,5,4,1,1]) H1
    routeAtom432x81 routeMove50x90 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,8,5,4,4,2,2,1,1]) H2
    routeAtom44x422 routeMove50x3 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x338 : Reach 40 [8,8,5,5,2,2,2,2,1] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[5,2,2]) (Route.start 5)
    routeAtom441x522 routeMove50x101 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[8,5,2,2]) H0
    routeAtom332x8 routeMove50x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,5,5,2,2,2,2]) H1
    routeAtom621x522 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,8,5,5,2,2,2,2,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x339 : Reach 40 [8,8,5,5,3,2,2,1,1] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[5,2,2]) (Route.start 5)
    routeAtom441x522 routeMove50x101 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[8,5,2,2]) H0
    routeAtom332x8 routeMove50x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,5,5,3,2,2,1]) H1
    routeAtom621x531 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,8,5,5,3,2,2,1,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x340 : Reach 40 [8,8,5,5,3,3,1,1,1] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[5,3,1]) (Route.start 5)
    routeAtom441x531 routeMove50x101 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[8,5,3,1]) H0
    routeAtom332x8 routeMove50x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,5,5,3,3,1,1]) H1
    routeAtom621x531 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,8,5,5,3,3,1,1,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x341 : Reach 40 [8,8,5,5,4,2,1,1,1] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x101 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[8,5,4]) H0
    routeAtom332x8 routeMove50x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,5,5,4,2,1,1]) H1
    routeAtom621x5211 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,8,5,5,4,2,1,1,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x342 : Reach 40 [8,8,6,3,3,2,2,2,1] := by
  have H0 := Route.step (v:=[5,5,4,3,3,2,1,1]) (y:=[6,3]) (Route.start 5)
    routeAtom531x63 routeMove50x91 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,2]) (y:=[8,6,3,1]) H0
    routeAtom432x81 routeMove50x92 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,2]) (y:=[8,6,3,3,2,2,2,1]) H1
    routeAtom63x3222 routeMove50x93 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,8,6,3,3,2,2,2,1]) H2
    routeAtom4211x8 routeMove50x94 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x343 : Reach 40 [8,8,6,4,4,2,1,1,1] := by
  have H0 := Route.step (v:=[8,6,5,3,2]) (y:=[6,2,1]) (Route.start 5)
    routeAtom531x621 routeMove50x98 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,4,4,2,1,1]) (y:=[8,6,2,1,1]) H0
    routeAtom5211x81 routeMove50x104 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,3,2,2,1,1]) (y:=[8,8,6,2,1,1,1]) H1
    routeAtom432x81 routeMove50x90 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,8,6,4,4,2,1,1,1]) H2
    routeAtom44x44 routeMove50x3 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x344 : Reach 40 [8,8,6,5,2,2,2,1,1] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[6,2,1]) (Route.start 5)
    routeAtom441x621 routeMove50x101 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[8,6,2,1]) H0
    routeAtom332x8 routeMove50x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,6,5,2,2,2,1]) H1
    routeAtom621x522 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,8,6,5,2,2,2,1,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x345 : Reach 40 [8,8,6,5,3,2,1,1,1] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x101 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[8,6,3]) H0
    routeAtom332x8 routeMove50x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,6,5,3,2,1,1]) H1
    routeAtom621x5211 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,8,6,5,3,2,1,1,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x346 : Reach 40 [8,8,6,5,4,1,1,1,1] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x101 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[8,5,4]) H0
    routeAtom332x8 routeMove50x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,6,5,4,1,1,1]) H1
    routeAtom621x6111 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,8,6,5,4,1,1,1,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x347 : Reach 40 [8,8,6,6,2,2,1,1,1] := by
  have H0 := Route.step (v:=[8,7,5,2,1]) (y:=[8]) (Route.start 5)
    routeAtom332x8 routeMove50x32 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,5,3,2,2,1]) (y:=[8,6,2,1]) H0
    routeAtom441x621 routeMove50x33 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,6,6,2,2,1,1]) H1
    routeAtom441x621 routeMove50x34 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,8,6,6,2,2,1,1,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x348 : Reach 40 [8,8,6,6,3,1,1,1,1] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x101 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[8,6,3]) H0
    routeAtom332x8 routeMove50x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[8,6,6,3,1,1,1]) H1
    routeAtom621x6111 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,8,6,6,3,1,1,1,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x349 : Reach 40 [9,5,5,5,3,2,2,2,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,2,2]) H0
    routeAtom531x522 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,5,5,2,2,2,2]) H1
    routeAtom621x522 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,5,5,5,3,2,2,2,2]) H2
    routeAtom422x53 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x350 : Reach 40 [9,5,5,5,3,3,2,2,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,2,2]) H0
    routeAtom531x522 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,5,5,3,2,2,1]) H1
    routeAtom621x531 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,5,5,5,3,3,2,2,1]) H2
    routeAtom422x53 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x351 : Reach 40 [9,5,5,5,3,3,3,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,3,1]) H0
    routeAtom531x531 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,5,5,3,3,1,1]) H1
    routeAtom621x531 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,5,5,5,3,3,3,1,1]) H2
    routeAtom422x53 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x352 : Reach 40 [9,5,5,5,4,2,2,2,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,5,5,4,2,2]) H1
    routeAtom621x522 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,5,5,5,4,2,2,2,1]) H2
    routeAtom422x521 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x353 : Reach 40 [9,5,5,5,4,3,2,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,5,5,4,3,1]) H1
    routeAtom621x531 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,5,5,5,4,3,2,1,1]) H2
    routeAtom422x521 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x354 : Reach 40 [9,5,5,5,4,4,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,5,5,4,1,1,1]) H1
    routeAtom521x5111 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,5,5,5,4,4,1,1,1]) H2
    routeAtom432x54 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x355 : Reach 40 [9,6,5,5,2,2,2,2,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,2,2]) H0
    routeAtom531x522 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,5,5,2,2,2,2]) H1
    routeAtom621x522 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,5,5,2,2,2,2,2]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x356 : Reach 40 [9,6,5,5,3,2,2,2,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,6,5,3,2,2]) H1
    routeAtom621x522 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,5,5,3,2,2,2,1]) H2
    routeAtom422x521 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x357 : Reach 40 [9,6,5,5,3,3,2,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,6,5,3,3,1]) H1
    routeAtom621x531 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,5,5,3,3,2,1,1]) H2
    routeAtom422x521 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x358 : Reach 40 [9,6,5,5,4,2,2,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,5,5,4,2,2]) H1
    routeAtom621x522 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,5,5,4,2,2,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x359 : Reach 40 [9,6,5,5,4,3,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,5,5,4,3,1]) H1
    routeAtom621x531 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,5,5,4,3,1,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x360 : Reach 40 [9,6,6,3,3,2,2,2,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,6,3,3,2,2,2]) H1
    routeAtom621x3222 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,6,3,3,2,2,2,2]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x361 : Reach 40 [9,6,6,4,3,2,2,2,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,6,4,3,2,2,1]) H1
    routeAtom621x4221 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,6,4,3,2,2,2,1]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x362 : Reach 40 [9,6,6,4,4,2,2,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,2,1]) H0
    routeAtom531x621 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,6,4,4,2,1,1]) H1
    routeAtom621x441 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,6,4,4,2,2,1,1]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x363 : Reach 40 [9,6,6,5,2,2,2,2,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,2,1]) H0
    routeAtom531x621 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,6,5,2,2,2,1]) H1
    routeAtom621x522 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,6,5,2,2,2,2,1]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x364 : Reach 40 [9,6,6,5,3,2,2,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,6,5,3,2,2]) H1
    routeAtom621x522 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,6,5,3,2,2,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x365 : Reach 40 [9,6,6,5,3,3,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,6,5,3,3,1]) H1
    routeAtom621x531 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,6,5,3,3,1,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x366 : Reach 40 [9,6,6,5,4,2,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,6,5,4,1,1,1]) H1
    routeAtom621x6111 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,6,5,4,2,1,1,1]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x367 : Reach 40 [9,6,6,6,3,2,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[9,6,6,3,1,1,1]) H1
    routeAtom621x6111 routeMove50x105 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,6,6,3,2,1,1,1]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x368 : Reach 40 [9,7,5,4,2,2,2,2,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,5,4,2,2,2,2]) H1
    routeAtom521x2222 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,7,5,4,2,2,2,2,2]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x369 : Reach 40 [9,7,5,5,2,2,2,2,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,2,2]) H0
    routeAtom531x522 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,5,5,2,2,2,1]) H1
    routeAtom521x521 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,7,5,5,2,2,2,2,1]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x370 : Reach 40 [9,7,5,5,3,2,2,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,2,2]) H0
    routeAtom531x522 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,5,5,3,2,2]) H1
    routeAtom521x53 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,7,5,5,3,2,2,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x371 : Reach 40 [9,7,5,5,3,3,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,3,1]) H0
    routeAtom531x531 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,5,5,3,3,1]) H1
    routeAtom521x53 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,7,5,5,3,3,1,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x372 : Reach 40 [9,7,5,5,4,2,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,5,5,4,2,1]) H1
    routeAtom521x521 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,7,5,5,4,2,1,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x373 : Reach 40 [9,7,6,4,2,2,2,2,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,2,1]) H0
    routeAtom531x621 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,4,2,2,2,1]) H1
    routeAtom521x422 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,7,6,4,2,2,2,2,1]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x374 : Reach 40 [9,7,6,5,2,2,2,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,2,2]) H0
    routeAtom531x522 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,5,2,2,1,1]) H1
    routeAtom521x611 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,7,6,5,2,2,2,1,1]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x375 : Reach 40 [9,7,6,5,3,2,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,5,3,2,1]) H1
    routeAtom521x521 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,7,6,5,3,2,1,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x376 : Reach 40 [9,7,6,5,4,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,5,4,1,1]) H1
    routeAtom521x611 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,7,6,5,4,1,1,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x377 : Reach 40 [9,7,6,6,2,2,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,2,1]) H0
    routeAtom531x621 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,6,2,1,1,1]) H1
    routeAtom521x611 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,7,6,6,2,2,1,1,1]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x378 : Reach 40 [9,7,6,6,3,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,6,3,1,1]) H1
    routeAtom521x611 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,7,6,6,3,1,1,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x379 : Reach 40 [9,8,5,3,2,2,2,2,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,5,3,2,1,1]) (y:=[9,5,2,2]) H0
    routeAtom531x522 routeMove50x39 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,8,5,2,2]) H1
    routeAtom332x8 routeMove50x40 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,5,3,2,2,2,2,2]) H2
    routeAtom621x3222 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x127 : ([8,7,6,2,1]++[3,3,2,1]).Perm [9,7,5,3,3,3,2,1] ∨ ShortTurn ([8,7,6,2,1]++[3,3,2,1]) [9,7,5,3,3,3,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x128 : ([9,7,5,3,3,3,2,1]++[5,2,1]).Perm [11,9,7,4,4,2,2,1,1] ∨ ShortTurn ([9,7,5,3,3,3,2,1]++[5,2,1]) [11,9,7,4,4,2,2,1,1] :=
  Or.inr (by decide +kernel)

theorem route50x380 : Reach 40 [9,8,5,3,3,2,2,2,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,5,3,3,3,2,1]) (y:=[9,8,1]) H0
    routeAtom3321x81 routeMove50x127 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,2,2,1,1]) (y:=[9,8,5,3,1]) H1
    routeAtom521x53 routeMove50x128 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,5,3,3,2,2,2,1]) H2
    routeAtom63x3222 routeMove50x7 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x381 : Reach 40 [9,8,5,4,2,2,2,2,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,5,4,2,2,2,2]) H1
    routeAtom521x2222 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,5,4,2,2,2,2,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x382 : Reach 40 [9,8,5,5,2,2,2,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,2,2]) H0
    routeAtom531x522 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,5,5,2,2,2,1]) H1
    routeAtom521x521 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,5,5,2,2,2,1,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x383 : Reach 40 [9,8,5,5,3,2,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,3,1]) H0
    routeAtom531x531 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,5,5,3,2,1,1]) H1
    routeAtom521x521 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,5,5,3,2,1,1,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x384 : Reach 40 [9,8,5,5,4,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,5,5,4,1,1,1]) H1
    routeAtom521x5111 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,5,5,4,1,1,1,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x385 : Reach 40 [9,8,6,3,2,2,2,2,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,3,2,2,2,2]) H1
    routeAtom521x2222 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,6,3,2,2,2,2,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x386 : Reach 40 [9,8,6,4,2,2,2,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,2,1]) H0
    routeAtom531x621 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,4,2,2,2,1]) H1
    routeAtom521x422 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,6,4,2,2,2,1,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x387 : Reach 40 [9,8,6,5,2,2,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,2,2]) H0
    routeAtom531x522 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,5,2,2,1,1]) H1
    routeAtom521x611 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,6,5,2,2,1,1,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x388 : Reach 40 [9,8,6,5,3,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,5,3,1,1,1]) H1
    routeAtom521x5111 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,6,5,3,1,1,1,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x389 : Reach 40 [9,8,6,6,2,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,2,1]) H0
    routeAtom531x621 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,6,2,1,1,1]) H1
    routeAtom521x611 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,6,6,2,1,1,1,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x390 : Reach 40 [9,9,5,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove50x42 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,9,2,2,2,2]) H1
    routeAtom521x2222 routeMove50x43 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,9,5,2,2,2,2,2,2]) H2
    routeAtom621x522 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x391 : Reach 40 [9,9,5,3,2,2,2,2,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove50x42 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,9,5,3]) H1
    routeAtom521x53 routeMove50x43 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,9,5,3,2,2,2,2,1]) H2
    routeAtom621x22221 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x392 : Reach 40 [9,9,5,4,2,2,2,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove50x42 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,9,4,2,2]) H1
    routeAtom521x422 routeMove50x43 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,9,5,4,2,2,2,1,1]) H2
    routeAtom621x5211 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x393 : Reach 40 [9,9,5,5,2,2,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove50x42 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,9,5,2,1]) H1
    routeAtom521x521 routeMove50x43 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,9,5,5,2,2,1,1,1]) H2
    routeAtom621x5211 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x394 : Reach 40 [9,9,5,5,3,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove50x42 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,9,5,3]) H1
    routeAtom521x53 routeMove50x43 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,9,5,5,3,1,1,1,1]) H2
    routeAtom621x51111 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x395 : Reach 40 [9,9,6,3,2,2,2,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove50x42 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,9,6,1,1]) H1
    routeAtom521x611 routeMove50x43 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,9,6,3,2,2,2,1,1]) H2
    routeAtom621x3222 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x396 : Reach 40 [9,9,6,3,3,2,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove50x42 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,9,3,3,2]) H1
    routeAtom521x332 routeMove50x43 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,9,6,3,3,2,1,1,1]) H2
    routeAtom621x6111 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x397 : Reach 40 [9,9,6,4,2,2,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove50x42 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,9,4,2,2]) H1
    routeAtom521x422 routeMove50x43 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,9,6,4,2,2,1,1,1]) H2
    routeAtom621x6111 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x398 : Reach 40 [9,9,6,4,3,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove50x42 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,9,4,3,1]) H1
    routeAtom521x431 routeMove50x43 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,9,6,4,3,1,1,1,1]) H2
    routeAtom621x6111 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x399 : Reach 40 [9,9,6,5,2,1,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove50x42 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,9,5,2,1]) H1
    routeAtom521x521 routeMove50x43 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,9,6,5,2,1,1,1,1]) H2
    routeAtom621x6111 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

def routeTable50Part3 : List (List ℕ) := [
  [7,7,5,5,4,4,1,1,1],
  [7,7,6,5,2,2,2,2,2],
  [7,7,6,5,3,2,2,2,1],
  [7,7,6,5,3,3,2,1,1],
  [7,7,6,5,4,2,2,1,1],
  [7,7,6,5,4,3,1,1,1],
  [7,7,6,6,3,2,2,1,1],
  [7,7,6,6,3,3,1,1,1],
  [8,5,5,5,4,2,2,2,2],
  [8,5,5,5,4,3,2,2,1],
  [8,5,5,5,4,4,2,1,1],
  [8,6,5,5,3,2,2,2,2],
  [8,6,5,5,3,3,2,2,1],
  [8,6,5,5,3,3,3,1,1],
  [8,6,5,5,4,2,2,2,1],
  [8,6,5,5,4,3,2,1,1],
  [8,6,5,5,4,4,1,1,1],
  [8,6,6,4,4,3,2,1,1],
  [8,6,6,5,3,2,2,2,1],
  [8,6,6,5,3,3,2,1,1],
  [8,6,6,5,4,2,2,1,1],
  [8,6,6,5,4,3,1,1,1],
  [8,6,6,6,3,2,2,1,1],
  [8,6,6,6,3,3,1,1,1],
  [8,7,5,4,4,2,2,2,1],
  [8,7,5,5,2,2,2,2,2],
  [8,7,5,5,3,2,2,2,1],
  [8,7,5,5,3,3,2,1,1],
  [8,7,5,5,4,2,2,1,1],
  [8,7,5,5,4,3,1,1,1],
  [8,7,6,5,2,2,2,2,1],
  [8,7,6,5,3,2,2,1,1],
  [8,7,6,5,3,3,1,1,1],
  [8,7,6,5,4,2,1,1,1],
  [8,7,6,6,2,2,2,1,1],
  [8,7,6,6,3,2,1,1,1],
  [8,8,5,4,3,2,2,2,1],
  [8,8,5,4,4,2,2,1,1],
  [8,8,5,5,2,2,2,2,1],
  [8,8,5,5,3,2,2,1,1],
  [8,8,5,5,3,3,1,1,1],
  [8,8,5,5,4,2,1,1,1],
  [8,8,6,3,3,2,2,2,1],
  [8,8,6,4,4,2,1,1,1],
  [8,8,6,5,2,2,2,1,1],
  [8,8,6,5,3,2,1,1,1],
  [8,8,6,5,4,1,1,1,1],
  [8,8,6,6,2,2,1,1,1],
  [8,8,6,6,3,1,1,1,1],
  [9,5,5,5,3,2,2,2,2],
  [9,5,5,5,3,3,2,2,1],
  [9,5,5,5,3,3,3,1,1],
  [9,5,5,5,4,2,2,2,1],
  [9,5,5,5,4,3,2,1,1],
  [9,5,5,5,4,4,1,1,1],
  [9,6,5,5,2,2,2,2,2],
  [9,6,5,5,3,2,2,2,1],
  [9,6,5,5,3,3,2,1,1],
  [9,6,5,5,4,2,2,1,1],
  [9,6,5,5,4,3,1,1,1],
  [9,6,6,3,3,2,2,2,2],
  [9,6,6,4,3,2,2,2,1],
  [9,6,6,4,4,2,2,1,1],
  [9,6,6,5,2,2,2,2,1],
  [9,6,6,5,3,2,2,1,1],
  [9,6,6,5,3,3,1,1,1],
  [9,6,6,5,4,2,1,1,1],
  [9,6,6,6,3,2,1,1,1],
  [9,7,5,4,2,2,2,2,2],
  [9,7,5,5,2,2,2,2,1],
  [9,7,5,5,3,2,2,1,1],
  [9,7,5,5,3,3,1,1,1],
  [9,7,5,5,4,2,1,1,1],
  [9,7,6,4,2,2,2,2,1],
  [9,7,6,5,2,2,2,1,1],
  [9,7,6,5,3,2,1,1,1],
  [9,7,6,5,4,1,1,1,1],
  [9,7,6,6,2,2,1,1,1],
  [9,7,6,6,3,1,1,1,1],
  [9,8,5,3,2,2,2,2,2],
  [9,8,5,3,3,2,2,2,1],
  [9,8,5,4,2,2,2,2,1],
  [9,8,5,5,2,2,2,1,1],
  [9,8,5,5,3,2,1,1,1],
  [9,8,5,5,4,1,1,1,1],
  [9,8,6,3,2,2,2,2,1],
  [9,8,6,4,2,2,2,1,1],
  [9,8,6,5,2,2,1,1,1],
  [9,8,6,5,3,1,1,1,1],
  [9,8,6,6,2,1,1,1,1],
  [9,9,5,2,2,2,2,2,2],
  [9,9,5,3,2,2,2,2,1],
  [9,9,5,4,2,2,2,1,1],
  [9,9,5,5,2,2,1,1,1],
  [9,9,5,5,3,1,1,1,1],
  [9,9,6,3,2,2,2,1,1],
  [9,9,6,3,3,2,1,1,1],
  [9,9,6,4,2,2,1,1,1],
  [9,9,6,4,3,1,1,1,1],
  [9,9,6,5,2,1,1,1,1]]

theorem routeTable50Part3_valid : ∀ w ∈ routeTable50Part3, Reach 40 w := by
  simp only [routeTable50Part3,List.forall_mem_cons]
  exact ⟨route50x300,
    route50x301,
    route50x302,
    route50x303,
    route50x304,
    route50x305,
    route50x306,
    route50x307,
    route50x308,
    route50x309,
    route50x310,
    route50x311,
    route50x312,
    route50x313,
    route50x314,
    route50x315,
    route50x316,
    route50x317,
    route50x318,
    route50x319,
    route50x320,
    route50x321,
    route50x322,
    route50x323,
    route50x324,
    route50x325,
    route50x326,
    route50x327,
    route50x328,
    route50x329,
    route50x330,
    route50x331,
    route50x332,
    route50x333,
    route50x334,
    route50x335,
    route50x336,
    route50x337,
    route50x338,
    route50x339,
    route50x340,
    route50x341,
    route50x342,
    route50x343,
    route50x344,
    route50x345,
    route50x346,
    route50x347,
    route50x348,
    route50x349,
    route50x350,
    route50x351,
    route50x352,
    route50x353,
    route50x354,
    route50x355,
    route50x356,
    route50x357,
    route50x358,
    route50x359,
    route50x360,
    route50x361,
    route50x362,
    route50x363,
    route50x364,
    route50x365,
    route50x366,
    route50x367,
    route50x368,
    route50x369,
    route50x370,
    route50x371,
    route50x372,
    route50x373,
    route50x374,
    route50x375,
    route50x376,
    route50x377,
    route50x378,
    route50x379,
    route50x380,
    route50x381,
    route50x382,
    route50x383,
    route50x384,
    route50x385,
    route50x386,
    route50x387,
    route50x388,
    route50x389,
    route50x390,
    route50x391,
    route50x392,
    route50x393,
    route50x394,
    route50x395,
    route50x396,
    route50x397,
    route50x398,
    route50x399,by simp⟩

#print axioms routeTable50Part3_valid
end
end KiwiLean.S0047.FiniteCore
