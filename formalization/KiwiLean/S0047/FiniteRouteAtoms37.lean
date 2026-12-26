import KiwiLean.S0047.FiniteDonorReach

/-! Ordinary signed packets needed for the donor paths at degrees 37–44. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem routeAtom11x11 : SomeSign (rowsShape [1,1]) (columnShape [1,1]) :=
  route_atom (n:=2) [1,1] [1,1] [2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom31x1111 : SomeSign (rowsShape [3,1]) (columnShape [1,1,1,1]) :=
  route_atom (n:=4) [3,1] [1,1,1,1] [4] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom4x1111 : SomeSign (rowsShape [4]) (columnShape [1,1,1,1]) :=
  route_atom (n:=4) [4] [1,1,1,1] [4] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom41x11111 : SomeSign (rowsShape [4,1]) (columnShape [1,1,1,1,1]) :=
  route_atom (n:=5) [4,1] [1,1,1,1,1] [5] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom41x2111 : SomeSign (rowsShape [4,1]) (columnShape [2,1,1,1]) :=
  route_atom (n:=5) [4,1] [2,1,1,1] [4,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom411x222 : SomeSign (rowsShape [4,1,1]) (columnShape [2,2,2]) :=
  route_atom (n:=6) [4,1,1] [2,2,2] [3,3] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom411x321 : SomeSign (rowsShape [4,1,1]) (columnShape [3,2,1]) :=
  route_atom (n:=6) [4,1,1] [3,2,1] [3,2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom51x21111 : SomeSign (rowsShape [5,1]) (columnShape [2,1,1,1,1]) :=
  route_atom (n:=6) [5,1] [2,1,1,1,1] [5,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom51x2211 : SomeSign (rowsShape [5,1]) (columnShape [2,2,1,1]) :=
  route_atom (n:=6) [5,1] [2,2,1,1] [4,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom51x3111 : SomeSign (rowsShape [5,1]) (columnShape [3,1,1,1]) :=
  route_atom (n:=6) [5,1] [3,1,1,1] [4,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom6x111111 : SomeSign (rowsShape [6]) (columnShape [1,1,1,1,1,1]) :=
  route_atom (n:=6) [6] [1,1,1,1,1,1] [6] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom421x22111 : SomeSign (rowsShape [4,2,1]) (columnShape [2,2,1,1,1]) :=
  route_atom (n:=7) [4,2,1] [2,2,1,1,1] [5,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom421x2221 : SomeSign (rowsShape [4,2,1]) (columnShape [2,2,2,1]) :=
  route_atom (n:=7) [4,2,1] [2,2,2,1] [4,3] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom421x3211 : SomeSign (rowsShape [4,2,1]) (columnShape [3,2,1,1]) :=
  route_atom (n:=7) [4,2,1] [3,2,1,1] [4,2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom421x4111 : SomeSign (rowsShape [4,2,1]) (columnShape [4,1,1,1]) :=
  route_atom (n:=7) [4,2,1] [4,1,1,1] [4,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom421x511 : SomeSign (rowsShape [4,2,1]) (columnShape [5,1,1]) :=
  route_atom (n:=7) [4,2,1] [5,1,1] [3,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom43x3211 : SomeSign (rowsShape [4,3]) (columnShape [3,2,1,1]) :=
  route_atom (n:=7) [4,3] [3,2,1,1] [4,2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom511x2221 : SomeSign (rowsShape [5,1,1]) (columnShape [2,2,2,1]) :=
  route_atom (n:=7) [5,1,1] [2,2,2,1] [4,3] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom52x22111 : SomeSign (rowsShape [5,2]) (columnShape [2,2,1,1,1]) :=
  route_atom (n:=7) [5,2] [2,2,1,1,1] [5,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom52x31111 : SomeSign (rowsShape [5,2]) (columnShape [3,1,1,1,1]) :=
  route_atom (n:=7) [5,2] [3,1,1,1,1] [5,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom52x3211 : SomeSign (rowsShape [5,2]) (columnShape [3,2,1,1]) :=
  route_atom (n:=7) [5,2] [3,2,1,1] [4,2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom52x4111 : SomeSign (rowsShape [5,2]) (columnShape [4,1,1,1]) :=
  route_atom (n:=7) [5,2] [4,1,1,1] [4,1,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom7x1111111 : SomeSign (rowsShape [7]) (columnShape [1,1,1,1,1,1,1]) :=
  route_atom (n:=7) [7] [1,1,1,1,1,1,1] [7] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom4211x2222 : SomeSign (rowsShape [4,2,1,1]) (columnShape [2,2,2,2]) :=
  route_atom (n:=8) [4,2,1,1] [2,2,2,2] [4,4] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom4211x422 : SomeSign (rowsShape [4,2,1,1]) (columnShape [4,2,2]) :=
  route_atom (n:=8) [4,2,1,1] [4,2,2] [3,3,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom4211x431 : SomeSign (rowsShape [4,2,1,1]) (columnShape [4,3,1]) :=
  route_atom (n:=8) [4,2,1,1] [4,3,1] [3,2,2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom4211x44 : SomeSign (rowsShape [4,2,1,1]) (columnShape [4,4]) :=
  route_atom (n:=8) [4,2,1,1] [4,4] [2,2,2,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom4211x521 : SomeSign (rowsShape [4,2,1,1]) (columnShape [5,2,1]) :=
  route_atom (n:=8) [4,2,1,1] [5,2,1] [3,2,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom4211x53 : SomeSign (rowsShape [4,2,1,1]) (columnShape [5,3]) :=
  route_atom (n:=8) [4,2,1,1] [5,3] [2,2,2,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom4211x62 : SomeSign (rowsShape [4,2,1,1]) (columnShape [6,2]) :=
  route_atom (n:=8) [4,2,1,1] [6,2] [2,2,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom4211x71 : SomeSign (rowsShape [4,2,1,1]) (columnShape [7,1]) :=
  route_atom (n:=8) [4,2,1,1] [7,1] [2,1,1,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom431x22211 : SomeSign (rowsShape [4,3,1]) (columnShape [2,2,2,1,1]) :=
  route_atom (n:=8) [4,3,1] [2,2,2,1,1] [5,3] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom431x2222 : SomeSign (rowsShape [4,3,1]) (columnShape [2,2,2,2]) :=
  route_atom (n:=8) [4,3,1] [2,2,2,2] [4,4] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom431x32111 : SomeSign (rowsShape [4,3,1]) (columnShape [3,2,1,1,1]) :=
  route_atom (n:=8) [4,3,1] [3,2,1,1,1] [5,2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom431x3221 : SomeSign (rowsShape [4,3,1]) (columnShape [3,2,2,1]) :=
  route_atom (n:=8) [4,3,1] [3,2,2,1] [4,3,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom431x3311 : SomeSign (rowsShape [4,3,1]) (columnShape [3,3,1,1]) :=
  route_atom (n:=8) [4,3,1] [3,3,1,1] [4,2,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom431x41111 : SomeSign (rowsShape [4,3,1]) (columnShape [4,1,1,1,1]) :=
  route_atom (n:=8) [4,3,1] [4,1,1,1,1] [5,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom431x4211 : SomeSign (rowsShape [4,3,1]) (columnShape [4,2,1,1]) :=
  route_atom (n:=8) [4,3,1] [4,2,1,1] [4,2,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom431x431 : SomeSign (rowsShape [4,3,1]) (columnShape [4,3,1]) :=
  route_atom (n:=8) [4,3,1] [4,3,1] [3,2,2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom431x5111 : SomeSign (rowsShape [4,3,1]) (columnShape [5,1,1,1]) :=
  route_atom (n:=8) [4,3,1] [5,1,1,1] [4,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom431x611 : SomeSign (rowsShape [4,3,1]) (columnShape [6,1,1]) :=
  route_atom (n:=8) [4,3,1] [6,1,1] [3,1,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom521x2222 : SomeSign (rowsShape [5,2,1]) (columnShape [2,2,2,2]) :=
  route_atom (n:=8) [5,2,1] [2,2,2,2] [4,4] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom521x3311 : SomeSign (rowsShape [5,2,1]) (columnShape [3,3,1,1]) :=
  route_atom (n:=8) [5,2,1] [3,3,1,1] [4,2,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom521x4211 : SomeSign (rowsShape [5,2,1]) (columnShape [4,2,1,1]) :=
  route_atom (n:=8) [5,2,1] [4,2,1,1] [4,2,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom521x431 : SomeSign (rowsShape [5,2,1]) (columnShape [4,3,1]) :=
  route_atom (n:=8) [5,2,1] [4,3,1] [3,2,2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom521x5111 : SomeSign (rowsShape [5,2,1]) (columnShape [5,1,1,1]) :=
  route_atom (n:=8) [5,2,1] [5,1,1,1] [4,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom521x521 : SomeSign (rowsShape [5,2,1]) (columnShape [5,2,1]) :=
  route_atom (n:=8) [5,2,1] [5,2,1] [3,2,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom521x611 : SomeSign (rowsShape [5,2,1]) (columnShape [6,1,1]) :=
  route_atom (n:=8) [5,2,1] [6,1,1] [3,1,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom53x22211 : SomeSign (rowsShape [5,3]) (columnShape [2,2,2,1,1]) :=
  route_atom (n:=8) [5,3] [2,2,2,1,1] [5,3] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom53x32111 : SomeSign (rowsShape [5,3]) (columnShape [3,2,1,1,1]) :=
  route_atom (n:=8) [5,3] [3,2,1,1,1] [5,2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom53x3221 : SomeSign (rowsShape [5,3]) (columnShape [3,2,2,1]) :=
  route_atom (n:=8) [5,3] [3,2,2,1] [4,3,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom53x3311 : SomeSign (rowsShape [5,3]) (columnShape [3,3,1,1]) :=
  route_atom (n:=8) [5,3] [3,3,1,1] [4,2,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom53x41111 : SomeSign (rowsShape [5,3]) (columnShape [4,1,1,1,1]) :=
  route_atom (n:=8) [5,3] [4,1,1,1,1] [5,1,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom53x4211 : SomeSign (rowsShape [5,3]) (columnShape [4,2,1,1]) :=
  route_atom (n:=8) [5,3] [4,2,1,1] [4,2,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom611x4211 : SomeSign (rowsShape [6,1,1]) (columnShape [4,2,1,1]) :=
  route_atom (n:=8) [6,1,1] [4,2,1,1] [4,2,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom611x5111 : SomeSign (rowsShape [6,1,1]) (columnShape [5,1,1,1]) :=
  route_atom (n:=8) [6,1,1] [5,1,1,1] [4,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom62x2222 : SomeSign (rowsShape [6,2]) (columnShape [2,2,2,2]) :=
  route_atom (n:=8) [6,2] [2,2,2,2] [4,4] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom33111x63 : SomeSign (rowsShape [3,3,1,1,1]) (columnShape [6,3]) :=
  route_atom (n:=9) [3,3,1,1,1] [6,3] [2,2,2,1,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom333x42111 : SomeSign (rowsShape [3,3,3]) (columnShape [4,2,1,1,1]) :=
  route_atom (n:=9) [3,3,3] [4,2,1,1,1] [5,2,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom333x4311 : SomeSign (rowsShape [3,3,3]) (columnShape [4,3,1,1]) :=
  route_atom (n:=9) [3,3,3] [4,3,1,1] [4,2,2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom333x5211 : SomeSign (rowsShape [3,3,3]) (columnShape [5,2,1,1]) :=
  route_atom (n:=9) [3,3,3] [5,2,1,1] [4,2,1,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom333x6111 : SomeSign (rowsShape [3,3,3]) (columnShape [6,1,1,1]) :=
  route_atom (n:=9) [3,3,3] [6,1,1,1] [4,1,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom4221x63 : SomeSign (rowsShape [4,2,2,1]) (columnShape [6,3]) :=
  route_atom (n:=9) [4,2,2,1] [6,3] [2,2,2,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom4221x72 : SomeSign (rowsShape [4,2,2,1]) (columnShape [7,2]) :=
  route_atom (n:=9) [4,2,2,1] [7,2] [2,2,1,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom4221x81 : SomeSign (rowsShape [4,2,2,1]) (columnShape [8,1]) :=
  route_atom (n:=9) [4,2,2,1] [8,1] [2,1,1,1,1,1,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom4311x22221 : SomeSign (rowsShape [4,3,1,1]) (columnShape [2,2,2,2,1]) :=
  route_atom (n:=9) [4,3,1,1] [2,2,2,2,1] [5,4] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom4311x3321 : SomeSign (rowsShape [4,3,1,1]) (columnShape [3,3,2,1]) :=
  route_atom (n:=9) [4,3,1,1] [3,3,2,1] [4,3,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom4311x4221 : SomeSign (rowsShape [4,3,1,1]) (columnShape [4,2,2,1]) :=
  route_atom (n:=9) [4,3,1,1] [4,2,2,1] [4,3,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom4311x441 : SomeSign (rowsShape [4,3,1,1]) (columnShape [4,4,1]) :=
  route_atom (n:=9) [4,3,1,1] [4,4,1] [3,2,2,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom4311x531 : SomeSign (rowsShape [4,3,1,1]) (columnShape [5,3,1]) :=
  route_atom (n:=9) [4,3,1,1] [5,3,1] [3,2,2,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom4311x621 : SomeSign (rowsShape [4,3,1,1]) (columnShape [6,2,1]) :=
  route_atom (n:=9) [4,3,1,1] [6,2,1] [3,2,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom432x22221 : SomeSign (rowsShape [4,3,2]) (columnShape [2,2,2,2,1]) :=
  route_atom (n:=9) [4,3,2] [2,2,2,2,1] [5,4] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom432x32211 : SomeSign (rowsShape [4,3,2]) (columnShape [3,2,2,1,1]) :=
  route_atom (n:=9) [4,3,2] [3,2,2,1,1] [5,3,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom432x3321 : SomeSign (rowsShape [4,3,2]) (columnShape [3,3,2,1]) :=
  route_atom (n:=9) [4,3,2] [3,3,2,1] [4,3,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom432x333 : SomeSign (rowsShape [4,3,2]) (columnShape [3,3,3]) :=
  route_atom (n:=9) [4,3,2] [3,3,3] [3,3,3] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom441x333 : SomeSign (rowsShape [4,4,1]) (columnShape [3,3,3]) :=
  route_atom (n:=9) [4,4,1] [3,3,3] [3,3,3] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom441x522 : SomeSign (rowsShape [4,4,1]) (columnShape [5,2,2]) :=
  route_atom (n:=9) [4,4,1] [5,2,2] [3,3,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom441x621 : SomeSign (rowsShape [4,4,1]) (columnShape [6,2,1]) :=
  route_atom (n:=9) [4,4,1] [6,2,1] [3,2,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom531x441 : SomeSign (rowsShape [5,3,1]) (columnShape [4,4,1]) :=
  route_atom (n:=9) [5,3,1] [4,4,1] [3,2,2,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom531x5211 : SomeSign (rowsShape [5,3,1]) (columnShape [5,2,1,1]) :=
  route_atom (n:=9) [5,3,1] [5,2,1,1] [4,2,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom531x531 : SomeSign (rowsShape [5,3,1]) (columnShape [5,3,1]) :=
  route_atom (n:=9) [5,3,1] [5,3,1] [3,2,2,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom531x6111 : SomeSign (rowsShape [5,3,1]) (columnShape [6,1,1,1]) :=
  route_atom (n:=9) [5,3,1] [6,1,1,1] [4,1,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom531x621 : SomeSign (rowsShape [5,3,1]) (columnShape [6,2,1]) :=
  route_atom (n:=9) [5,3,1] [6,2,1] [3,2,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom54x333 : SomeSign (rowsShape [5,4]) (columnShape [3,3,3]) :=
  route_atom (n:=9) [5,4] [3,3,3] [3,3,3] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom54x42111 : SomeSign (rowsShape [5,4]) (columnShape [4,2,1,1,1]) :=
  route_atom (n:=9) [5,4] [4,2,1,1,1] [5,2,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom54x4221 : SomeSign (rowsShape [5,4]) (columnShape [4,2,2,1]) :=
  route_atom (n:=9) [5,4] [4,2,2,1] [4,3,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom54x4311 : SomeSign (rowsShape [5,4]) (columnShape [4,3,1,1]) :=
  route_atom (n:=9) [5,4] [4,3,1,1] [4,2,2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom54x432 : SomeSign (rowsShape [5,4]) (columnShape [4,3,2]) :=
  route_atom (n:=9) [5,4] [4,3,2] [3,3,2,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom54x441 : SomeSign (rowsShape [5,4]) (columnShape [4,4,1]) :=
  route_atom (n:=9) [5,4] [4,4,1] [3,2,2,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom621x3222 : SomeSign (rowsShape [6,2,1]) (columnShape [3,2,2,2]) :=
  route_atom (n:=9) [6,2,1] [3,2,2,2] [4,4,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom621x4221 : SomeSign (rowsShape [6,2,1]) (columnShape [4,2,2,1]) :=
  route_atom (n:=9) [6,2,1] [4,2,2,1] [4,3,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom621x4311 : SomeSign (rowsShape [6,2,1]) (columnShape [4,3,1,1]) :=
  route_atom (n:=9) [6,2,1] [4,3,1,1] [4,2,2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom621x432 : SomeSign (rowsShape [6,2,1]) (columnShape [4,3,2]) :=
  route_atom (n:=9) [6,2,1] [4,3,2] [3,3,2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom621x441 : SomeSign (rowsShape [6,2,1]) (columnShape [4,4,1]) :=
  route_atom (n:=9) [6,2,1] [4,4,1] [3,2,2,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom621x51111 : SomeSign (rowsShape [6,2,1]) (columnShape [5,1,1,1,1]) :=
  route_atom (n:=9) [6,2,1] [5,1,1,1,1] [5,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom621x5211 : SomeSign (rowsShape [6,2,1]) (columnShape [5,2,1,1]) :=
  route_atom (n:=9) [6,2,1] [5,2,1,1] [4,2,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom621x522 : SomeSign (rowsShape [6,2,1]) (columnShape [5,2,2]) :=
  route_atom (n:=9) [6,2,1] [5,2,2] [3,3,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom621x531 : SomeSign (rowsShape [6,2,1]) (columnShape [5,3,1]) :=
  route_atom (n:=9) [6,2,1] [5,3,1] [3,2,2,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom621x6111 : SomeSign (rowsShape [6,2,1]) (columnShape [6,1,1,1]) :=
  route_atom (n:=9) [6,2,1] [6,1,1,1] [4,1,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom63x3222 : SomeSign (rowsShape [6,3]) (columnShape [3,2,2,2]) :=
  route_atom (n:=9) [6,3] [3,2,2,2] [4,4,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom63x333 : SomeSign (rowsShape [6,3]) (columnShape [3,3,3]) :=
  route_atom (n:=9) [6,3] [3,3,3] [3,3,3] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom63x4221 : SomeSign (rowsShape [6,3]) (columnShape [4,2,2,1]) :=
  route_atom (n:=9) [6,3] [4,2,2,1] [4,3,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom63x4311 : SomeSign (rowsShape [6,3]) (columnShape [4,3,1,1]) :=
  route_atom (n:=9) [6,3] [4,3,1,1] [4,2,2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

#print axioms routeAtom63x4311
end
end KiwiLean.S0047.FiniteCore
