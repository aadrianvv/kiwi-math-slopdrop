import KiwiLean.S0047.FiniteRoutes50Part1

namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem route50x200 : Reach 40 [9,7,6,5,3,3,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,5,3,3]) H1
    routeAtom521x53 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,7,6,5,3,3,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x201 : Reach 40 [9,7,6,5,4,2,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,5,4,1,1]) H1
    routeAtom521x611 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,7,6,5,4,2,1,1]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x202 : Reach 40 [9,7,6,6,3,2,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,6,3,1,1]) H1
    routeAtom521x611 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,7,6,6,3,2,1,1]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x203 : Reach 40 [9,8,5,3,3,3,2,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,5,3,2,1,1]) (y:=[9,3,3,3]) H0
    routeAtom531x333 routeMove50x39 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,8,3,3,3]) H1
    routeAtom332x8 routeMove50x40 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,5,3,3,3,2,2]) H2
    routeAtom621x522 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x204 : Reach 40 [9,8,5,4,3,2,2,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,5,3,2,1,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x39 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,8,5,4]) H1
    routeAtom332x8 routeMove50x40 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,5,4,3,2,2,2]) H2
    routeAtom621x3222 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x205 : Reach 40 [9,8,5,4,3,3,2,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,5,4,3,3,2]) H1
    routeAtom521x332 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,5,4,3,3,2,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x206 : Reach 40 [9,8,5,4,4,2,2,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,5,4,4,2,2]) H1
    routeAtom521x422 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,5,4,4,2,2,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x207 : Reach 40 [9,8,5,4,4,3,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,5,4,4,3,1]) H1
    routeAtom521x431 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,5,4,4,3,1,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x208 : Reach 40 [9,8,5,5,2,2,2,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,5,3,2,1,1]) (y:=[9,5,2,2]) H0
    routeAtom531x522 routeMove50x39 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,8,5,2,2]) H1
    routeAtom332x8 routeMove50x40 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,5,5,2,2,2,2]) H2
    routeAtom621x522 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x209 : Reach 40 [9,8,5,5,3,2,2,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,2,2]) H0
    routeAtom531x522 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,5,5,3,2,2]) H1
    routeAtom521x53 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,5,5,3,2,2,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x210 : Reach 40 [9,8,5,5,3,3,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,3,1]) H0
    routeAtom531x531 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,5,5,3,3,1]) H1
    routeAtom521x53 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,5,5,3,3,1,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x211 : Reach 40 [9,8,5,5,4,2,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,5,5,4,2,1]) H1
    routeAtom521x521 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,5,5,4,2,1,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x212 : Reach 40 [9,8,6,3,3,2,2,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,5,3,2,1,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x39 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,8,6,3]) H1
    routeAtom332x8 routeMove50x40 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,6,3,3,2,2,2]) H2
    routeAtom621x3222 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x213 : Reach 40 [9,8,6,4,3,2,2,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,4,3,2,2]) H1
    routeAtom521x422 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,6,4,3,2,2,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x214 : Reach 40 [9,8,6,4,4,2,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,2,1]) H0
    routeAtom531x621 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,4,4,2,1]) H1
    routeAtom521x44 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,6,4,4,2,1,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x215 : Reach 40 [9,8,6,5,2,2,2,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,5,3,2,1,1]) (y:=[9,6,2,1]) H0
    routeAtom531x621 routeMove50x39 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,8,6,2,1]) H1
    routeAtom332x8 routeMove50x40 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,6,5,2,2,2,1]) H2
    routeAtom621x522 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x216 : Reach 40 [9,8,6,5,3,2,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,5,3,2,1]) H1
    routeAtom521x521 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,6,5,3,2,1,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x217 : Reach 40 [9,8,6,5,4,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,5,4]) H0
    routeAtom531x54 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,5,4,1,1]) H1
    routeAtom521x611 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,6,5,4,1,1,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x218 : Reach 40 [9,8,6,6,3,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[9,6,3]) H0
    routeAtom531x63 routeMove50x37 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[9,6,6,3,1,1]) H1
    routeAtom521x611 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,6,6,3,1,1,1]) H2
    routeAtom432x81 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x219 : Reach 40 [9,9,4,4,3,2,2,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove50x42 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,9,4,4]) H1
    routeAtom521x44 routeMove50x43 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,9,4,4,3,2,2,2]) H2
    routeAtom621x3222 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x220 : Reach 40 [9,9,5,3,3,2,2,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove50x42 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,9,5,3]) H1
    routeAtom521x53 routeMove50x43 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,9,5,3,3,2,2,2]) H2
    routeAtom621x3222 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x221 : Reach 40 [9,9,5,4,2,2,2,2] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove50x42 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,9,4,2,2]) H1
    routeAtom521x422 routeMove50x43 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,9,5,4,2,2,2,2]) H2
    routeAtom621x522 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x222 : Reach 40 [9,9,5,4,3,2,2,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove50x42 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,9,5,3]) H1
    routeAtom521x53 routeMove50x43 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,9,5,4,3,2,2,1]) H2
    routeAtom621x4221 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x223 : Reach 40 [9,9,5,4,4,2,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove50x42 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,9,4,4]) H1
    routeAtom521x44 routeMove50x43 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,9,5,4,4,2,1,1]) H2
    routeAtom621x5211 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x224 : Reach 40 [9,9,5,5,2,2,2,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove50x42 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,9,5,2,1]) H1
    routeAtom521x521 routeMove50x43 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,9,5,5,2,2,2,1]) H2
    routeAtom621x522 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x225 : Reach 40 [9,9,5,5,3,2,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove50x42 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,9,5,3]) H1
    routeAtom521x53 routeMove50x43 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,9,5,5,3,2,1,1]) H2
    routeAtom621x5211 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x226 : Reach 40 [9,9,6,3,3,3,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove50x42 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,9,6,1,1]) H1
    routeAtom521x611 routeMove50x43 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,9,6,3,3,3,1,1]) H2
    routeAtom621x333 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x227 : Reach 40 [9,9,6,4,3,2,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove50x42 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,9,6,1,1]) H1
    routeAtom521x611 routeMove50x43 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,9,6,4,3,2,1,1]) H2
    routeAtom621x432 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x228 : Reach 40 [9,9,6,4,4,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove50x42 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,9,4,4]) H1
    routeAtom521x44 routeMove50x43 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,9,6,4,4,1,1,1]) H2
    routeAtom621x6111 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x229 : Reach 40 [9,9,6,5,2,2,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove50x42 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,9,6,1,1]) H1
    routeAtom521x611 routeMove50x43 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,9,6,5,2,2,1,1]) H2
    routeAtom621x522 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x230 : Reach 40 [9,9,6,5,3,1,1,1] := by
  have H0 := Route.step (v:=[8,7,6,2,1]) (y:=[9]) (Route.start 5)
    routeAtom333x9 routeMove50x36 (by decide +kernel)
  have H1 := Route.step (v:=[8,7,6,3,3,3,2,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove50x42 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1]) (y:=[9,9,5,3]) H1
    routeAtom521x53 routeMove50x43 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,9,6,5,3,1,1,1]) H2
    routeAtom621x6111 routeMove50x41 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x231 : Reach 40 [2,2,2,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,6,4,3,2,1,1]) (y:=[2,2,1,1]) (Route.start 28)
    routeAtom42x2211 routeMove50x0 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[2,2,2,1,1,1,1,1,1]) H0
    routeAtom42x21111 routeMove50x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route50x232 : Reach 40 [3,2,1,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,6,4,3,2,1,1]) (y:=[3,2,1]) (Route.start 28)
    routeAtom42x321 routeMove50x0 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[3,2,1,1,1,1,1,1,1]) H0
    routeAtom42x111111 routeMove50x1 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route50x233 : Reach 40 [2,2,2,2,2,2,2,1,1] := by
  have H0 := Route.step (v:=[11,9,7,6,4,2,2,1,1]) (y:=[2,2,2,2,1]) (Route.start 24)
    routeAtom54x22221 routeMove50x4 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[2,2,2,2,2,2,2,1,1]) H0
    routeAtom43x2221 routeMove50x5 (by decide +kernel)
  exact Route.reach H1 (by decide)

theorem route50x234 : Reach 40 [5,3,2,2,2,2,2,1,1] := by
  have H0 := Route.step (v:=[10,8,7,6,4,2,1,1]) (y:=[3,2,2,2]) (Route.start 20)
    routeAtom54x3222 routeMove50x10 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,1,1]) (y:=[5,3,2,2,2,2,2]) H0
    routeAtom432x522 routeMove50x11 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[5,3,2,2,2,2,2,1,1]) H1
    routeAtom2x11 routeMove50x12 (by decide +kernel)
  exact Route.reach H2 (by decide)

theorem route50x235 : Reach 40 [5,4,2,2,2,2,1,1,1] := by
  have H0 := Route.step (v:=[10,8,7,6,4,2,1,1]) (y:=[4,2,2,1]) (Route.start 20)
    routeAtom54x4221 routeMove50x10 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,1,1]) (y:=[5,4,2,2,2,2,1]) H0
    routeAtom432x522 routeMove50x11 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[5,4,2,2,2,2,1,1,1]) H1
    routeAtom2x11 routeMove50x12 (by decide +kernel)
  exact Route.reach H2 (by decide)

theorem route50x236 : Reach 40 [7,2,2,2,2,2,1,1,1] := by
  have H0 := Route.step (v:=[10,8,7,6,4,2,1,1]) (y:=[2,2,2,2,1]) (Route.start 20)
    routeAtom54x22221 routeMove50x10 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,4,3,2,1,1]) (y:=[7,2,2,2,2,2,1]) H0
    routeAtom432x72 routeMove50x11 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,2,2,2,2,2,1,1,1]) H1
    routeAtom2x11 routeMove50x12 (by decide +kernel)
  exact Route.reach H2 (by decide)

theorem routeMove50x106 : ([7,6,5,4,3,2,1]++[3,3,2,1]).Perm [11,9,7,4,3,2,1] ∨ ShortTurn ([7,6,5,4,3,2,1]++[3,3,2,1]) [11,9,7,4,3,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x107 : ([11,9,7,4,3,2,1]++[6,2,1]).Perm [11,9,7,6,4,3,2,2,1,1] ∨ ShortTurn ([11,9,7,4,3,2,1]++[6,2,1]) [11,9,7,6,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem routeMove50x108 : ([11,9,7,6,4,3,2,2,1,1]++[4]).Perm [11,9,7,6,4,4,3,2,2,1,1] ∨ ShortTurn ([11,9,7,6,4,3,2,2,1,1]++[4]) [11,9,7,6,4,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route50x237 : Reach 40 [6,5,3,2,2,1,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,4,3,2,1]) (y:=[6,3]) (Route.start 18)
    routeAtom3321x63 routeMove50x106 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,3,2,2,1,1]) (y:=[6,5,3,2,2]) H0
    routeAtom621x522 routeMove50x107 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,5,3,2,2,1,1,1,1]) H1
    routeAtom4x1111 routeMove50x108 (by decide +kernel)
  exact Route.reach H2 (by decide)

theorem route50x238 : Reach 40 [6,5,3,3,1,1,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,4,3,2,1]) (y:=[6,3]) (Route.start 18)
    routeAtom3321x63 routeMove50x106 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,3,2,2,1,1]) (y:=[6,5,3,3,1]) H0
    routeAtom621x531 routeMove50x107 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,5,3,3,1,1,1,1,1]) H1
    routeAtom4x1111 routeMove50x108 (by decide +kernel)
  exact Route.reach H2 (by decide)

theorem route50x239 : Reach 40 [6,5,4,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[7,6,5,4,4,4,3,2,1,1]) (y:=[5,4]) (Route.start 18)
    routeAtom441x54 routeMove50x44 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,3,2,1]) (y:=[5,4,1,1]) H0
    routeAtom2x11 routeMove50x45 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,1,1]) (y:=[6,5,4,2,1,1,1]) H1
    routeAtom441x621 routeMove50x46 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,5,4,2,1,1,1,1,1]) H2
    routeAtom2x11 routeMove50x12 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x240 : Reach 40 [6,6,3,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[7,6,5,4,4,4,3,2,1,1]) (y:=[6,3]) (Route.start 18)
    routeAtom441x63 routeMove50x44 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,3,2,1]) (y:=[6,3,1,1]) H0
    routeAtom2x11 routeMove50x45 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,1,1]) (y:=[6,6,3,2,1,1,1]) H1
    routeAtom441x621 routeMove50x46 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,6,3,2,1,1,1,1,1]) H2
    routeAtom2x11 routeMove50x12 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x109 : ([11,9,7,4,3,2,1]++[6,2]).Perm [11,9,7,6,4,3,2,2,1] ∨ ShortTurn ([11,9,7,4,3,2,1]++[6,2]) [11,9,7,6,4,3,2,2,1] :=
  Or.inl (by decide +kernel)

theorem route50x241 : Reach 40 [7,2,2,2,2,2,2,2,1] := by
  have H0 := Route.step (v:=[11,9,7,4,3,2,1]) (y:=[7,2]) (Route.start 18)
    routeAtom3321x72 routeMove50x106 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,3,2,2,1]) (y:=[7,2,2,2,2,2]) H0
    routeAtom62x2222 routeMove50x109 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,2,2,2,2,2,2,2,1]) H1
    routeAtom41x221 routeMove50x56 (by decide +kernel)
  exact Route.reach H2 (by decide)

theorem route50x242 : Reach 40 [7,5,2,2,2,1,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,4,3,2,1]) (y:=[7,2]) (Route.start 18)
    routeAtom3321x72 routeMove50x106 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,3,2,2,1,1]) (y:=[7,5,2,2,2]) H0
    routeAtom621x522 routeMove50x107 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,5,2,2,2,1,1,1,1]) H1
    routeAtom4x1111 routeMove50x108 (by decide +kernel)
  exact Route.reach H2 (by decide)

theorem route50x243 : Reach 40 [7,5,3,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[11,9,7,4,3,2,1]) (y:=[7,2]) (Route.start 18)
    routeAtom3321x72 routeMove50x106 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,3,2,2,1,1]) (y:=[7,5,3,2,1]) H0
    routeAtom621x531 routeMove50x107 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,5,3,2,1,1,1,1,1]) H1
    routeAtom4x1111 routeMove50x108 (by decide +kernel)
  exact Route.reach H2 (by decide)

theorem routeMove50x110 : ([7,6,5,4,3,2,1]++[3,3,2]).Perm [10,9,7,4,3,2,1] ∨ ShortTurn ([7,6,5,4,3,2,1]++[3,3,2]) [10,9,7,4,3,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x111 : ([10,9,7,4,3,2,1]++[6,2]).Perm [10,9,7,6,4,3,2,2,1] ∨ ShortTurn ([10,9,7,4,3,2,1]++[6,2]) [10,9,7,6,4,3,2,2,1] :=
  Or.inl (by decide +kernel)

theorem routeMove50x112 : ([10,9,7,6,4,3,2,2,1]++[4,1]).Perm [11,9,7,6,4,4,3,2,2,1] ∨ ShortTurn ([10,9,7,6,4,3,2,2,1]++[4,1]) [11,9,7,6,4,4,3,2,2,1] :=
  Or.inr (by decide +kernel)

theorem route50x244 : Reach 40 [8,2,2,2,2,2,2,1,1] := by
  have H0 := Route.step (v:=[10,9,7,4,3,2,1]) (y:=[8]) (Route.start 18)
    routeAtom332x8 routeMove50x110 (by decide +kernel)
  have H1 := Route.step (v:=[10,9,7,6,4,3,2,2,1]) (y:=[8,2,2,2,2]) H0
    routeAtom62x2222 routeMove50x111 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1]) (y:=[8,2,2,2,2,2,2,1]) H1
    routeAtom41x221 routeMove50x112 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,2,2,2,2,2,2,1,1]) H2
    routeAtom1x1 routeMove50x16 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x113 : ([7,6,5,4,3,2,1]++[6,2,1]).Perm [10,8,6,5,4,3,1] ∨ ShortTurn ([7,6,5,4,3,2,1]++[6,2,1]) [10,8,6,5,4,3,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x114 : ([10,8,6,5,4,3,1]++[4,2,2,1]).Perm [11,9,7,6,4,3,2,2,1,1] ∨ ShortTurn ([10,8,6,5,4,3,1]++[4,2,2,1]) [11,9,7,6,4,3,2,2,1,1] :=
  Or.inr (by decide +kernel)

theorem route50x245 : Reach 40 [8,5,2,2,1,1,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,4,3,1]) (y:=[5,2,2]) (Route.start 18)
    routeAtom621x522 routeMove50x113 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,3,2,2,1,1]) (y:=[8,5,2,2,1]) H0
    routeAtom4221x81 routeMove50x114 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,5,2,2,1,1,1,1,1]) H1
    routeAtom4x1111 routeMove50x108 (by decide +kernel)
  exact Route.reach H2 (by decide)

theorem route50x246 : Reach 40 [8,5,3,1,1,1,1,1,1] := by
  have H0 := Route.step (v:=[10,8,6,5,4,3,1]) (y:=[5,3,1]) (Route.start 18)
    routeAtom621x531 routeMove50x113 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,4,3,2,2,1,1]) (y:=[8,5,3,1,1]) H0
    routeAtom4221x81 routeMove50x114 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,5,3,1,1,1,1,1,1]) H1
    routeAtom4x1111 routeMove50x108 (by decide +kernel)
  exact Route.reach H2 (by decide)

theorem route50x247 : Reach 40 [7,6,3,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[9,8,7,4,2,1]) (y:=[7,2]) (Route.start 12)
    routeAtom333x72 routeMove50x28 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,7,4,4,3,2,1,1]) (y:=[7,6,2,2]) H0
    routeAtom431x62 routeMove50x68 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,1]) (y:=[7,6,2,2,2,2,2,2]) H1
    routeAtom62x2222 routeMove50x62 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,6,3,2,2,2,2,2,2]) H2
    routeAtom21x3 routeMove50x31 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x248 : Reach 40 [7,6,4,2,2,2,2,2,1] := by
  have H0 := Route.step (v:=[6,5,4,4,4,4,2,1]) (y:=[4,2,2]) (Route.start 12)
    routeAtom44x422 routeMove50x21 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,6,2,1]) (y:=[6,4,2,2]) H0
    routeAtom321x6 routeMove50x22 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,2,2,1]) (y:=[7,6,4,2,2,2]) H1
    routeAtom432x72 routeMove50x55 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,6,4,2,2,2,2,2,1]) H2
    routeAtom41x221 routeMove50x56 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x115 : ([9,8,6,4,2,1]++[4,3,1]).Perm [9,8,6,4,4,3,2,1,1] ∨ ShortTurn ([9,8,6,4,2,1]++[4,3,1]) [9,8,6,4,4,3,2,1,1] :=
  Or.inl (by decide +kernel)

theorem routeMove50x116 : ([9,8,6,4,4,3,2,1,1]++[6,2]).Perm [11,9,7,6,4,4,2,2,1] ∨ ShortTurn ([9,8,6,4,4,3,2,1,1]++[6,2]) [11,9,7,6,4,4,2,2,1] :=
  Or.inr (by decide +kernel)

theorem routeMove50x117 : ([11,9,7,6,4,4,2,2,1]++[3,1]).Perm [11,9,7,6,4,4,3,2,2,1,1] ∨ ShortTurn ([11,9,7,6,4,4,2,2,1]++[3,1]) [11,9,7,6,4,4,3,2,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route50x249 : Reach 40 [8,5,3,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[9,8,6,4,2,1]) (y:=[8]) (Route.start 12)
    routeAtom332x8 routeMove50x63 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,6,4,4,3,2,1,1]) (y:=[8,5,3]) H0
    routeAtom431x53 routeMove50x115 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,2,2,1]) (y:=[8,5,3,2,2,2,2]) H1
    routeAtom62x2222 routeMove50x116 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,5,3,2,2,2,2,2,2]) H2
    routeAtom31x22 routeMove50x117 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x250 : Reach 40 [8,5,3,3,2,2,2,2,1] := by
  have H0 := Route.step (v:=[9,8,6,4,2,1]) (y:=[8]) (Route.start 12)
    routeAtom332x8 routeMove50x63 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,6,4,4,3,2,1,1]) (y:=[8,5,3]) H0
    routeAtom431x53 routeMove50x115 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,2,2,1]) (y:=[8,5,3,2,2,2,2]) H1
    routeAtom62x2222 routeMove50x116 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,5,3,3,2,2,2,2,1]) H2
    routeAtom31x31 routeMove50x117 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x118 : ([9,8,6,4,2,1]++[5,3]).Perm [9,8,6,5,4,3,2,1] ∨ ShortTurn ([9,8,6,4,2,1]++[5,3]) [9,8,6,5,4,3,2,1] :=
  Or.inl (by decide +kernel)

theorem routeMove50x119 : ([9,8,6,5,4,3,2,1]++[4,2,1]).Perm [11,9,7,6,4,3,2,2,1] ∨ ShortTurn ([9,8,6,5,4,3,2,1]++[4,2,1]) [11,9,7,6,4,3,2,2,1] :=
  Or.inr (by decide +kernel)

theorem route50x251 : Reach 40 [8,5,4,2,2,2,2,2,1] := by
  have H0 := Route.step (v:=[9,8,6,4,2,1]) (y:=[8]) (Route.start 12)
    routeAtom332x8 routeMove50x63 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,6,5,4,3,2,1]) (y:=[8,4,2,2]) H0
    routeAtom53x422 routeMove50x118 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,2,2,1]) (y:=[8,5,4,2,2,2]) H1
    routeAtom421x52 routeMove50x119 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,5,4,2,2,2,2,2,1]) H2
    routeAtom41x221 routeMove50x56 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x252 : Reach 40 [8,6,2,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[9,8,6,4,2,1]) (y:=[8]) (Route.start 12)
    routeAtom332x8 routeMove50x63 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,6,4,4,3,2,1,1]) (y:=[8,6,2]) H0
    routeAtom431x62 routeMove50x115 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,2,2,1]) (y:=[8,6,2,2,2,2,2]) H1
    routeAtom62x2222 routeMove50x116 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,2,2,2,2,2,2,2]) H2
    routeAtom31x22 routeMove50x117 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x253 : Reach 40 [8,6,3,2,2,2,2,2,1] := by
  have H0 := Route.step (v:=[9,8,6,4,2,1]) (y:=[8]) (Route.start 12)
    routeAtom332x8 routeMove50x63 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,6,4,4,3,2,1,1]) (y:=[8,6,2]) H0
    routeAtom431x62 routeMove50x115 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,2,2,1]) (y:=[8,6,2,2,2,2,2]) H1
    routeAtom62x2222 routeMove50x116 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,3,2,2,2,2,2,1]) H2
    routeAtom31x31 routeMove50x117 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x254 : Reach 40 [8,6,4,2,2,2,2,1,1] := by
  have H0 := Route.step (v:=[9,8,6,4,2,1]) (y:=[8]) (Route.start 12)
    routeAtom332x8 routeMove50x63 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,6,5,4,3,2,1]) (y:=[8,4,2,2]) H0
    routeAtom53x422 routeMove50x118 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,2,2,1]) (y:=[8,6,4,2,2,1]) H1
    routeAtom421x61 routeMove50x119 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[8,6,4,2,2,2,2,1,1]) H2
    routeAtom41x221 routeMove50x56 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x255 : Reach 40 [9,5,3,2,2,2,2,2,1] := by
  have H0 := Route.step (v:=[9,8,7,4,2,1]) (y:=[9]) (Route.start 12)
    routeAtom333x9 routeMove50x28 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,7,6,4,2,2,1,1]) (y:=[9,5,2,2]) H0
    routeAtom621x522 routeMove50x29 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,1]) (y:=[9,5,3,2,2,2,2]) H1
    routeAtom43x322 routeMove50x30 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,5,3,2,2,2,2,2,1]) H2
    routeAtom21x21 routeMove50x31 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x256 : Reach 40 [9,5,4,2,2,2,2,1,1] := by
  have H0 := Route.step (v:=[9,8,7,4,2,1]) (y:=[9]) (Route.start 12)
    routeAtom333x9 routeMove50x28 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,7,6,4,2,2,1,1]) (y:=[9,5,2,2]) H0
    routeAtom621x522 routeMove50x29 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,1]) (y:=[9,5,4,2,2,2,1]) H1
    routeAtom43x421 routeMove50x30 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,5,4,2,2,2,2,1,1]) H2
    routeAtom21x21 routeMove50x31 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x257 : Reach 40 [9,6,2,2,2,2,2,2,1] := by
  have H0 := Route.step (v:=[9,8,7,4,2,1]) (y:=[9]) (Route.start 12)
    routeAtom333x9 routeMove50x28 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,7,4,4,3,2,1,1]) (y:=[9,6,2]) H0
    routeAtom431x62 routeMove50x68 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,1]) (y:=[9,6,2,2,2,2,2]) H1
    routeAtom62x2222 routeMove50x62 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,2,2,2,2,2,2,1]) H2
    routeAtom21x21 routeMove50x31 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x258 : Reach 40 [9,6,3,2,2,2,2,1,1] := by
  have H0 := Route.step (v:=[9,8,7,4,2,1]) (y:=[9]) (Route.start 12)
    routeAtom333x9 routeMove50x28 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,7,6,4,3,2,1]) (y:=[9,3,2,2,2]) H0
    routeAtom63x3222 routeMove50x69 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,1]) (y:=[9,6,3,2,2,2,1]) H1
    routeAtom421x61 routeMove50x70 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,3,2,2,2,2,1,1]) H2
    routeAtom21x21 routeMove50x31 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x259 : Reach 40 [9,6,4,2,2,2,1,1,1] := by
  have H0 := Route.step (v:=[9,8,7,4,2,1]) (y:=[9]) (Route.start 12)
    routeAtom333x9 routeMove50x28 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,7,6,4,3,2,1]) (y:=[9,4,2,2,1]) H0
    routeAtom63x4221 routeMove50x69 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,1]) (y:=[9,6,4,2,2,1,1]) H1
    routeAtom421x61 routeMove50x70 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,6,4,2,2,2,1,1,1]) H2
    routeAtom21x21 routeMove50x31 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x120 : ([9,8,7,4,2,1]++[4,3,2]).Perm [9,8,7,4,4,3,2,2,1] ∨ ShortTurn ([9,8,7,4,2,1]++[4,3,2]) [9,8,7,4,4,3,2,2,1] :=
  Or.inl (by decide +kernel)

theorem routeMove50x121 : ([9,8,7,4,4,3,2,2,1]++[6,1]).Perm [11,9,7,6,4,4,3,2,1] ∨ ShortTurn ([9,8,7,4,4,3,2,2,1]++[6,1]) [11,9,7,6,4,4,3,2,1] :=
  Or.inr (by decide +kernel)

theorem route50x260 : Reach 40 [9,8,3,2,2,1,1,1,1] := by
  have H0 := Route.step (v:=[9,8,7,4,2,1]) (y:=[9]) (Route.start 12)
    routeAtom333x9 routeMove50x28 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,7,4,4,3,2,2,1]) (y:=[9,8,1]) H0
    routeAtom432x81 routeMove50x120 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,1]) (y:=[9,8,2,2,1,1,1,1]) H1
    routeAtom61x22111 routeMove50x121 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,3,2,2,1,1,1,1]) H2
    routeAtom21x3 routeMove50x31 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x261 : Reach 40 [9,8,3,3,1,1,1,1,1] := by
  have H0 := Route.step (v:=[9,8,7,4,2,1]) (y:=[9]) (Route.start 12)
    routeAtom333x9 routeMove50x28 (by decide +kernel)
  have H1 := Route.step (v:=[9,8,7,4,4,3,2,2,1]) (y:=[9,8,1]) H0
    routeAtom432x81 routeMove50x120 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,4,3,2,1]) (y:=[9,8,3,1,1,1,1,1]) H1
    routeAtom61x31111 routeMove50x121 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,8,3,3,1,1,1,1,1]) H2
    routeAtom21x3 routeMove50x31 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x122 : ([9,7,6,2,1,1]++[3,3,3]).Perm [9,7,6,3,3,3,2,1,1] ∨ ShortTurn ([9,7,6,2,1,1]++[3,3,3]) [9,7,6,3,3,3,2,1,1] :=
  Or.inl (by decide +kernel)

theorem routeMove50x123 : ([9,7,6,3,3,3,2,1,1]++[5,2]).Perm [11,9,7,4,4,3,2,1,1] ∨ ShortTurn ([9,7,6,3,3,3,2,1,1]++[5,2]) [11,9,7,4,4,3,2,1,1] :=
  Or.inr (by decide +kernel)

theorem route50x262 : Reach 40 [9,9,3,2,2,2,2,2,2] := by
  have H0 := Route.step (v:=[9,7,6,2,1,1]) (y:=[9]) (Route.start 7)
    routeAtom333x9 routeMove50x74 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,3,3,3,2,1,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove50x122 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1,1]) (y:=[9,9,3,2,2]) H1
    routeAtom52x322 routeMove50x123 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,9,3,2,2,2,2,2,2]) H2
    routeAtom62x2222 routeMove50x9 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x263 : Reach 40 [9,9,3,3,2,2,2,2,1] := by
  have H0 := Route.step (v:=[9,7,6,2,1,1]) (y:=[9]) (Route.start 7)
    routeAtom333x9 routeMove50x74 (by decide +kernel)
  have H1 := Route.step (v:=[9,7,6,3,3,3,2,1,1]) (y:=[9,9]) H0
    routeAtom333x9 routeMove50x122 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,4,4,3,2,1,1]) (y:=[9,9,3,2,2]) H1
    routeAtom52x322 routeMove50x123 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[9,9,3,3,2,2,2,2,1]) H2
    routeAtom62x3221 routeMove50x9 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x264 : Reach 40 [5,5,5,5,4,4,3,2,2] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,4,4]) H0
    routeAtom531x54 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[5,5,5,4,4,2,2]) H1
    routeAtom432x522 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[5,5,5,5,4,4,3,2,2]) H2
    routeAtom422x53 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x265 : Reach 40 [5,5,5,5,4,4,3,3,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,4,4]) H0
    routeAtom531x54 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[5,5,5,4,4,3,1]) H1
    routeAtom432x531 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[5,5,5,5,4,4,3,3,1]) H2
    routeAtom422x53 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x266 : Reach 40 [5,5,5,5,4,4,4,2,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,4,4]) H0
    routeAtom531x54 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[5,5,5,4,4,4]) H1
    routeAtom432x54 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[5,5,5,5,4,4,4,2,1]) H2
    routeAtom422x521 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x267 : Reach 40 [6,5,5,5,4,3,3,2,2] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,4,3]) H0
    routeAtom531x63 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[6,5,5,4,3,2,2]) H1
    routeAtom432x522 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,5,5,5,4,3,3,2,2]) H2
    routeAtom422x53 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x268 : Reach 40 [6,5,5,5,4,3,3,3,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,4,3]) H0
    routeAtom531x63 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[6,5,5,4,3,3,1]) H1
    routeAtom432x531 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,5,5,5,4,3,3,3,1]) H2
    routeAtom422x53 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x269 : Reach 40 [6,5,5,5,4,4,2,2,2] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,4,4]) H0
    routeAtom531x54 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[5,5,5,4,4,2,2]) H1
    routeAtom432x522 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,5,5,5,4,4,2,2,2]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x270 : Reach 40 [6,5,5,5,4,4,3,2,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,4,4]) H0
    routeAtom531x54 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[6,5,5,4,4,3]) H1
    routeAtom432x63 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,5,5,5,4,4,3,2,1]) H2
    routeAtom422x521 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x271 : Reach 40 [6,5,5,5,4,4,4,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,4,4]) H0
    routeAtom531x54 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[5,5,5,4,4,4]) H1
    routeAtom432x54 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,5,5,5,4,4,4,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x272 : Reach 40 [6,6,5,5,3,3,3,2,2] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,6,3,3]) H0
    routeAtom531x63 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[6,6,5,3,3,2,2]) H1
    routeAtom432x522 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,6,5,5,3,3,3,2,2]) H2
    routeAtom422x53 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x273 : Reach 40 [6,6,5,5,4,3,2,2,2] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,4,3]) H0
    routeAtom531x63 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[6,5,5,4,3,2,2]) H1
    routeAtom432x522 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,6,5,5,4,3,2,2,2]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x274 : Reach 40 [6,6,5,5,4,3,3,2,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,4,3]) H0
    routeAtom531x63 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[6,6,5,4,3,3]) H1
    routeAtom432x63 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,6,5,5,4,3,3,2,1]) H2
    routeAtom422x521 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x275 : Reach 40 [6,6,5,5,4,4,2,2,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,4,4]) H0
    routeAtom531x54 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[6,5,5,4,4,2,1]) H1
    routeAtom432x621 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,6,5,5,4,4,2,2,1]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x276 : Reach 40 [6,6,5,5,4,4,3,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,4,4]) H0
    routeAtom531x54 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[6,5,5,4,4,3]) H1
    routeAtom432x63 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,6,5,5,4,4,3,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x277 : Reach 40 [6,6,6,5,3,3,2,2,2] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,6,3,3]) H0
    routeAtom531x63 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[6,6,5,3,3,2,2]) H1
    routeAtom432x522 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,6,6,5,3,3,2,2,2]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x278 : Reach 40 [6,6,6,5,4,3,2,2,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,4,3]) H0
    routeAtom531x63 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[6,6,5,4,3,2,1]) H1
    routeAtom432x621 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,6,6,5,4,3,2,2,1]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x279 : Reach 40 [6,6,6,6,3,3,2,2,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,6,3,3]) H0
    routeAtom531x63 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[6,6,6,3,3,2,1]) H1
    routeAtom432x621 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,6,6,6,3,3,2,2,1]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x280 : Reach 40 [6,6,6,6,3,3,3,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,6,3,3]) H0
    routeAtom531x63 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[6,6,6,3,3,3]) H1
    routeAtom432x63 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[6,6,6,6,3,3,3,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x124 : ([8,6,5,4,1]++[6,2,1]).Perm [8,6,6,5,4,2,1,1] ∨ ShortTurn ([8,6,5,4,1]++[6,2,1]) [8,6,6,5,4,2,1,1] :=
  Or.inl (by decide +kernel)

theorem route50x281 : Reach 40 [7,5,5,5,4,3,2,2,2] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,4,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[7,5,5,4,2,2,2]) H1
    routeAtom432x72 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,5,5,5,4,3,2,2,2]) H2
    routeAtom422x53 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x282 : Reach 40 [7,5,5,5,4,3,3,2,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,4,3,1]) H0
    routeAtom621x531 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[7,5,5,4,3,2,1]) H1
    routeAtom432x72 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,5,5,5,4,3,3,2,1]) H2
    routeAtom422x53 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x283 : Reach 40 [7,5,5,5,4,4,2,2,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,4,4]) H0
    routeAtom531x54 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[7,5,5,4,4,2]) H1
    routeAtom432x72 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,5,5,5,4,4,2,2,1]) H2
    routeAtom422x521 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x284 : Reach 40 [7,5,5,5,4,4,3,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,4,4]) H0
    routeAtom531x54 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[7,5,5,4,4,1,1]) H1
    routeAtom432x711 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,5,5,5,4,4,3,1,1]) H2
    routeAtom422x53 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x285 : Reach 40 [7,6,5,5,3,3,2,2,2] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,3,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[7,6,5,3,2,2,2]) H1
    routeAtom432x72 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,6,5,5,3,3,2,2,2]) H2
    routeAtom422x53 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x286 : Reach 40 [7,6,5,5,4,2,2,2,2] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,4,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[7,5,5,4,2,2,2]) H1
    routeAtom432x72 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,6,5,5,4,2,2,2,2]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x287 : Reach 40 [7,6,5,5,4,3,2,2,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,4,3]) H0
    routeAtom531x63 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[7,6,5,4,3,2]) H1
    routeAtom432x72 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,6,5,5,4,3,2,2,1]) H2
    routeAtom422x521 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x288 : Reach 40 [7,6,5,5,4,4,2,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[5,5,4,4]) H0
    routeAtom531x54 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[7,5,5,4,4,2]) H1
    routeAtom432x72 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,6,5,5,4,4,2,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x289 : Reach 40 [7,6,6,5,3,2,2,2,2] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,3,2,2]) H0
    routeAtom621x522 routeMove50x124 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[7,6,5,3,2,2,2]) H1
    routeAtom432x72 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,6,6,5,3,2,2,2,2]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x290 : Reach 40 [7,6,6,5,3,3,2,2,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,6,3,3]) H0
    routeAtom531x63 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[7,6,6,3,3,2]) H1
    routeAtom432x72 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,6,6,5,3,3,2,2,1]) H2
    routeAtom422x521 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x291 : Reach 40 [7,6,6,5,3,3,3,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,6,3,3]) H0
    routeAtom531x63 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[7,6,6,3,3,1,1]) H1
    routeAtom432x711 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,6,6,5,3,3,3,1,1]) H2
    routeAtom422x53 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x292 : Reach 40 [7,6,6,5,4,2,2,2,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,4,2,1]) H0
    routeAtom531x621 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[7,6,5,4,2,2,1]) H1
    routeAtom432x72 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,6,6,5,4,2,2,2,1]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x293 : Reach 40 [7,6,6,5,4,3,2,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,5,4,3]) H0
    routeAtom531x63 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[7,6,5,4,3,2]) H1
    routeAtom432x72 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,6,6,5,4,3,2,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x294 : Reach 40 [7,6,6,6,3,2,2,2,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,6,3,2,1]) H0
    routeAtom531x621 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[7,6,6,3,2,2,1]) H1
    routeAtom432x72 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,6,6,6,3,2,2,2,1]) H2
    routeAtom422x62 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x295 : Reach 40 [7,6,6,6,3,3,2,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[6,3]) (Route.start 5)
    routeAtom441x63 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,6,5,4,2,1,1]) (y:=[6,6,3,3]) H0
    routeAtom531x63 routeMove50x81 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,3,1,1]) (y:=[7,6,6,3,3,2]) H1
    routeAtom432x72 routeMove50x82 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,6,6,6,3,3,2,1,1]) H2
    routeAtom422x611 routeMove50x83 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem routeMove50x125 : ([5,4,3,2,1]++[4,3,2]).Perm [5,4,4,3,3,2,2,1] ∨ ShortTurn ([5,4,3,2,1]++[4,3,2]) [5,4,4,3,3,2,2,1] :=
  Or.inl (by decide +kernel)

theorem routeMove50x126 : ([5,4,4,3,3,2,2,1]++[4,3,1]).Perm [11,9,7,4,1] ∨ ShortTurn ([5,4,4,3,3,2,2,1]++[4,3,1]) [11,9,7,4,1] :=
  Or.inr (by decide +kernel)

theorem route50x296 : Reach 40 [7,7,5,5,3,2,2,2,2] := by
  have H0 := Route.step (v:=[5,4,4,3,3,2,2,1]) (y:=[7,2]) (Route.start 5)
    routeAtom432x72 routeMove50x125 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[7,5,3,2]) H0
    routeAtom431x53 routeMove50x126 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[7,5,5,3,2,2,2]) H1
    routeAtom621x522 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,7,5,5,3,2,2,2,2]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x297 : Reach 40 [7,7,5,5,3,3,2,2,1] := by
  have H0 := Route.step (v:=[5,4,4,3,3,2,2,1]) (y:=[7,2]) (Route.start 5)
    routeAtom432x72 routeMove50x125 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[7,5,3,2]) H0
    routeAtom431x53 routeMove50x126 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[7,5,5,3,3,2,1]) H1
    routeAtom621x531 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,7,5,5,3,3,2,2,1]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x298 : Reach 40 [7,7,5,5,4,2,2,2,1] := by
  have H0 := Route.step (v:=[5,4,4,4,3,2,1,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x101 (by decide +kernel)
  have H1 := Route.step (v:=[11,9,7,4,1]) (y:=[7,5,4,1]) H0
    routeAtom332x71 routeMove50x102 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[7,5,5,4,2,2,1]) H1
    routeAtom621x522 routeMove50x103 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,7,5,5,4,2,2,2,1]) H2
    routeAtom432x72 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

theorem route50x299 : Reach 40 [7,7,5,5,4,3,2,1,1] := by
  have H0 := Route.step (v:=[8,6,5,4,1]) (y:=[5,4]) (Route.start 5)
    routeAtom441x54 routeMove50x80 (by decide +kernel)
  have H1 := Route.step (v:=[8,6,5,4,4,3,2,1]) (y:=[7,5,4,2]) H0
    routeAtom432x72 routeMove50x87 (by decide +kernel)
  have H2 := Route.step (v:=[11,9,7,6,4,2,1,1]) (y:=[7,5,5,4,3,2]) H1
    routeAtom521x53 routeMove50x38 (by decide +kernel)
  have H3 := Route.step (v:=[11,9,7,6,4,4,3,2,2,1,1]) (y:=[7,7,5,5,4,3,2,1,1]) H2
    routeAtom432x711 routeMove50x35 (by decide +kernel)
  exact Route.reach H3 (by decide)

def routeTable50Part2 : List (List ℕ) := [
  [9,7,6,5,3,3,1,1],
  [9,7,6,5,4,2,1,1],
  [9,7,6,6,3,2,1,1],
  [9,8,5,3,3,3,2,2],
  [9,8,5,4,3,2,2,2],
  [9,8,5,4,3,3,2,1],
  [9,8,5,4,4,2,2,1],
  [9,8,5,4,4,3,1,1],
  [9,8,5,5,2,2,2,2],
  [9,8,5,5,3,2,2,1],
  [9,8,5,5,3,3,1,1],
  [9,8,5,5,4,2,1,1],
  [9,8,6,3,3,2,2,2],
  [9,8,6,4,3,2,2,1],
  [9,8,6,4,4,2,1,1],
  [9,8,6,5,2,2,2,1],
  [9,8,6,5,3,2,1,1],
  [9,8,6,5,4,1,1,1],
  [9,8,6,6,3,1,1,1],
  [9,9,4,4,3,2,2,2],
  [9,9,5,3,3,2,2,2],
  [9,9,5,4,2,2,2,2],
  [9,9,5,4,3,2,2,1],
  [9,9,5,4,4,2,1,1],
  [9,9,5,5,2,2,2,1],
  [9,9,5,5,3,2,1,1],
  [9,9,6,3,3,3,1,1],
  [9,9,6,4,3,2,1,1],
  [9,9,6,4,4,1,1,1],
  [9,9,6,5,2,2,1,1],
  [9,9,6,5,3,1,1,1],
  [2,2,2,1,1,1,1,1,1],
  [3,2,1,1,1,1,1,1,1],
  [2,2,2,2,2,2,2,1,1],
  [5,3,2,2,2,2,2,1,1],
  [5,4,2,2,2,2,1,1,1],
  [7,2,2,2,2,2,1,1,1],
  [6,5,3,2,2,1,1,1,1],
  [6,5,3,3,1,1,1,1,1],
  [6,5,4,2,1,1,1,1,1],
  [6,6,3,2,1,1,1,1,1],
  [7,2,2,2,2,2,2,2,1],
  [7,5,2,2,2,1,1,1,1],
  [7,5,3,2,1,1,1,1,1],
  [8,2,2,2,2,2,2,1,1],
  [8,5,2,2,1,1,1,1,1],
  [8,5,3,1,1,1,1,1,1],
  [7,6,3,2,2,2,2,2,2],
  [7,6,4,2,2,2,2,2,1],
  [8,5,3,2,2,2,2,2,2],
  [8,5,3,3,2,2,2,2,1],
  [8,5,4,2,2,2,2,2,1],
  [8,6,2,2,2,2,2,2,2],
  [8,6,3,2,2,2,2,2,1],
  [8,6,4,2,2,2,2,1,1],
  [9,5,3,2,2,2,2,2,1],
  [9,5,4,2,2,2,2,1,1],
  [9,6,2,2,2,2,2,2,1],
  [9,6,3,2,2,2,2,1,1],
  [9,6,4,2,2,2,1,1,1],
  [9,8,3,2,2,1,1,1,1],
  [9,8,3,3,1,1,1,1,1],
  [9,9,3,2,2,2,2,2,2],
  [9,9,3,3,2,2,2,2,1],
  [5,5,5,5,4,4,3,2,2],
  [5,5,5,5,4,4,3,3,1],
  [5,5,5,5,4,4,4,2,1],
  [6,5,5,5,4,3,3,2,2],
  [6,5,5,5,4,3,3,3,1],
  [6,5,5,5,4,4,2,2,2],
  [6,5,5,5,4,4,3,2,1],
  [6,5,5,5,4,4,4,1,1],
  [6,6,5,5,3,3,3,2,2],
  [6,6,5,5,4,3,2,2,2],
  [6,6,5,5,4,3,3,2,1],
  [6,6,5,5,4,4,2,2,1],
  [6,6,5,5,4,4,3,1,1],
  [6,6,6,5,3,3,2,2,2],
  [6,6,6,5,4,3,2,2,1],
  [6,6,6,6,3,3,2,2,1],
  [6,6,6,6,3,3,3,1,1],
  [7,5,5,5,4,3,2,2,2],
  [7,5,5,5,4,3,3,2,1],
  [7,5,5,5,4,4,2,2,1],
  [7,5,5,5,4,4,3,1,1],
  [7,6,5,5,3,3,2,2,2],
  [7,6,5,5,4,2,2,2,2],
  [7,6,5,5,4,3,2,2,1],
  [7,6,5,5,4,4,2,1,1],
  [7,6,6,5,3,2,2,2,2],
  [7,6,6,5,3,3,2,2,1],
  [7,6,6,5,3,3,3,1,1],
  [7,6,6,5,4,2,2,2,1],
  [7,6,6,5,4,3,2,1,1],
  [7,6,6,6,3,2,2,2,1],
  [7,6,6,6,3,3,2,1,1],
  [7,7,5,5,3,2,2,2,2],
  [7,7,5,5,3,3,2,2,1],
  [7,7,5,5,4,2,2,2,1],
  [7,7,5,5,4,3,2,1,1]]

theorem routeTable50Part2_valid : ∀ w ∈ routeTable50Part2, Reach 40 w := by
  simp only [routeTable50Part2,List.forall_mem_cons]
  exact ⟨route50x200,
    route50x201,
    route50x202,
    route50x203,
    route50x204,
    route50x205,
    route50x206,
    route50x207,
    route50x208,
    route50x209,
    route50x210,
    route50x211,
    route50x212,
    route50x213,
    route50x214,
    route50x215,
    route50x216,
    route50x217,
    route50x218,
    route50x219,
    route50x220,
    route50x221,
    route50x222,
    route50x223,
    route50x224,
    route50x225,
    route50x226,
    route50x227,
    route50x228,
    route50x229,
    route50x230,
    route50x231,
    route50x232,
    route50x233,
    route50x234,
    route50x235,
    route50x236,
    route50x237,
    route50x238,
    route50x239,
    route50x240,
    route50x241,
    route50x242,
    route50x243,
    route50x244,
    route50x245,
    route50x246,
    route50x247,
    route50x248,
    route50x249,
    route50x250,
    route50x251,
    route50x252,
    route50x253,
    route50x254,
    route50x255,
    route50x256,
    route50x257,
    route50x258,
    route50x259,
    route50x260,
    route50x261,
    route50x262,
    route50x263,
    route50x264,
    route50x265,
    route50x266,
    route50x267,
    route50x268,
    route50x269,
    route50x270,
    route50x271,
    route50x272,
    route50x273,
    route50x274,
    route50x275,
    route50x276,
    route50x277,
    route50x278,
    route50x279,
    route50x280,
    route50x281,
    route50x282,
    route50x283,
    route50x284,
    route50x285,
    route50x286,
    route50x287,
    route50x288,
    route50x289,
    route50x290,
    route50x291,
    route50x292,
    route50x293,
    route50x294,
    route50x295,
    route50x296,
    route50x297,
    route50x298,
    route50x299,by simp⟩

#print axioms routeTable50Part2_valid
end
end KiwiLean.S0047.FiniteCore
