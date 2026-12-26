import KiwiLean.S0047.FiniteDonorReach

/-! Ordinary signed packets needed for the donor paths at degrees 30–35. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem routeAtom1x1 : SomeSign (rowsShape [1]) (columnShape [1]) :=
  route_atom (n:=1) [1] [1] [1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom21x111 : SomeSign (rowsShape [2,1]) (columnShape [1,1,1]) :=
  route_atom (n:=3) [2,1] [1,1,1] [3] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom21x21 : SomeSign (rowsShape [2,1]) (columnShape [2,1]) :=
  route_atom (n:=3) [2,1] [2,1] [2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom311x221 : SomeSign (rowsShape [3,1,1]) (columnShape [2,2,1]) :=
  route_atom (n:=5) [3,1,1] [2,2,1] [3,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom311x32 : SomeSign (rowsShape [3,1,1]) (columnShape [3,2]) :=
  route_atom (n:=5) [3,1,1] [3,2] [2,2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom311x41 : SomeSign (rowsShape [3,1,1]) (columnShape [4,1]) :=
  route_atom (n:=5) [3,1,1] [4,1] [2,1,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom411x33 : SomeSign (rowsShape [4,1,1]) (columnShape [3,3]) :=
  route_atom (n:=6) [4,1,1] [3,3] [2,2,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom411x42 : SomeSign (rowsShape [4,1,1]) (columnShape [4,2]) :=
  route_atom (n:=6) [4,1,1] [4,2] [2,2,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom411x51 : SomeSign (rowsShape [4,1,1]) (columnShape [5,1]) :=
  route_atom (n:=6) [4,1,1] [5,1] [2,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom3211x322 : SomeSign (rowsShape [3,2,1,1]) (columnShape [3,2,2]) :=
  route_atom (n:=7) [3,2,1,1] [3,2,2] [3,3,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom3211x331 : SomeSign (rowsShape [3,2,1,1]) (columnShape [3,3,1]) :=
  route_atom (n:=7) [3,2,1,1] [3,3,1] [3,2,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom3211x421 : SomeSign (rowsShape [3,2,1,1]) (columnShape [4,2,1]) :=
  route_atom (n:=7) [3,2,1,1] [4,2,1] [3,2,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom3211x43 : SomeSign (rowsShape [3,2,1,1]) (columnShape [4,3]) :=
  route_atom (n:=7) [3,2,1,1] [4,3] [2,2,2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom3211x52 : SomeSign (rowsShape [3,2,1,1]) (columnShape [5,2]) :=
  route_atom (n:=7) [3,2,1,1] [5,2] [2,2,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom3211x61 : SomeSign (rowsShape [3,2,1,1]) (columnShape [6,1]) :=
  route_atom (n:=7) [3,2,1,1] [6,1] [2,1,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom322x322 : SomeSign (rowsShape [3,2,2]) (columnShape [3,2,2]) :=
  route_atom (n:=7) [3,2,2] [3,2,2] [3,3,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom322x331 : SomeSign (rowsShape [3,2,2]) (columnShape [3,3,1]) :=
  route_atom (n:=7) [3,2,2] [3,3,1] [3,2,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom322x43 : SomeSign (rowsShape [3,2,2]) (columnShape [4,3]) :=
  route_atom (n:=7) [3,2,2] [4,3] [2,2,2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom322x511 : SomeSign (rowsShape [3,2,2]) (columnShape [5,1,1]) :=
  route_atom (n:=7) [3,2,2] [5,1,1] [3,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom322x52 : SomeSign (rowsShape [3,2,2]) (columnShape [5,2]) :=
  route_atom (n:=7) [3,2,2] [5,2] [2,2,1,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom322x61 : SomeSign (rowsShape [3,2,2]) (columnShape [6,1]) :=
  route_atom (n:=7) [3,2,2] [6,1] [2,1,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom421x322 : SomeSign (rowsShape [4,2,1]) (columnShape [3,2,2]) :=
  route_atom (n:=7) [4,2,1] [3,2,2] [3,3,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom421x331 : SomeSign (rowsShape [4,2,1]) (columnShape [3,3,1]) :=
  route_atom (n:=7) [4,2,1] [3,3,1] [3,2,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom421x421 : SomeSign (rowsShape [4,2,1]) (columnShape [4,2,1]) :=
  route_atom (n:=7) [4,2,1] [4,2,1] [3,2,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom421x43 : SomeSign (rowsShape [4,2,1]) (columnShape [4,3]) :=
  route_atom (n:=7) [4,2,1] [4,3] [2,2,2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom421x61 : SomeSign (rowsShape [4,2,1]) (columnShape [6,1]) :=
  route_atom (n:=7) [4,2,1] [6,1] [2,1,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom511x331 : SomeSign (rowsShape [5,1,1]) (columnShape [3,3,1]) :=
  route_atom (n:=7) [5,1,1] [3,3,1] [3,2,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom511x421 : SomeSign (rowsShape [5,1,1]) (columnShape [4,2,1]) :=
  route_atom (n:=7) [5,1,1] [4,2,1] [3,2,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom52x2221 : SomeSign (rowsShape [5,2]) (columnShape [2,2,2,1]) :=
  route_atom (n:=7) [5,2] [2,2,2,1] [4,3] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom3311x44 : SomeSign (rowsShape [3,3,1,1]) (columnShape [4,4]) :=
  route_atom (n:=8) [3,3,1,1] [4,4] [2,2,2,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom3311x53 : SomeSign (rowsShape [3,3,1,1]) (columnShape [5,3]) :=
  route_atom (n:=8) [3,3,1,1] [5,3] [2,2,2,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom332x22211 : SomeSign (rowsShape [3,3,2]) (columnShape [2,2,2,1,1]) :=
  route_atom (n:=8) [3,3,2] [2,2,2,1,1] [5,3] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom332x2222 : SomeSign (rowsShape [3,3,2]) (columnShape [2,2,2,2]) :=
  route_atom (n:=8) [3,3,2] [2,2,2,2] [4,4] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom332x32111 : SomeSign (rowsShape [3,3,2]) (columnShape [3,2,1,1,1]) :=
  route_atom (n:=8) [3,3,2] [3,2,1,1,1] [5,2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom332x3221 : SomeSign (rowsShape [3,3,2]) (columnShape [3,2,2,1]) :=
  route_atom (n:=8) [3,3,2] [3,2,2,1] [4,3,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom332x3311 : SomeSign (rowsShape [3,3,2]) (columnShape [3,3,1,1]) :=
  route_atom (n:=8) [3,3,2] [3,3,1,1] [4,2,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom332x332 : SomeSign (rowsShape [3,3,2]) (columnShape [3,3,2]) :=
  route_atom (n:=8) [3,3,2] [3,3,2] [3,3,2] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom332x4211 : SomeSign (rowsShape [3,3,2]) (columnShape [4,2,1,1]) :=
  route_atom (n:=8) [3,3,2] [4,2,1,1] [4,2,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom332x422 : SomeSign (rowsShape [3,3,2]) (columnShape [4,2,2]) :=
  route_atom (n:=8) [3,3,2] [4,2,2] [3,3,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom332x431 : SomeSign (rowsShape [3,3,2]) (columnShape [4,3,1]) :=
  route_atom (n:=8) [3,3,2] [4,3,1] [3,2,2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom332x44 : SomeSign (rowsShape [3,3,2]) (columnShape [4,4]) :=
  route_atom (n:=8) [3,3,2] [4,4] [2,2,2,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom332x5111 : SomeSign (rowsShape [3,3,2]) (columnShape [5,1,1,1]) :=
  route_atom (n:=8) [3,3,2] [5,1,1,1] [4,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom332x521 : SomeSign (rowsShape [3,3,2]) (columnShape [5,2,1]) :=
  route_atom (n:=8) [3,3,2] [5,2,1] [3,2,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom332x53 : SomeSign (rowsShape [3,3,2]) (columnShape [5,3]) :=
  route_atom (n:=8) [3,3,2] [5,3] [2,2,2,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom332x611 : SomeSign (rowsShape [3,3,2]) (columnShape [6,1,1]) :=
  route_atom (n:=8) [3,3,2] [6,1,1] [3,1,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom332x62 : SomeSign (rowsShape [3,3,2]) (columnShape [6,2]) :=
  route_atom (n:=8) [3,3,2] [6,2] [2,2,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom332x71 : SomeSign (rowsShape [3,3,2]) (columnShape [7,1]) :=
  route_atom (n:=8) [3,3,2] [7,1] [2,1,1,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom332x8 : SomeSign (rowsShape [3,3,2]) (columnShape [8]) :=
  route_atom (n:=8) [3,3,2] [8] [1,1,1,1,1,1,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom4211x8 : SomeSign (rowsShape [4,2,1,1]) (columnShape [8]) :=
  route_atom (n:=8) [4,2,1,1] [8] [1,1,1,1,1,1,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom422x422 : SomeSign (rowsShape [4,2,2]) (columnShape [4,2,2]) :=
  route_atom (n:=8) [4,2,2] [4,2,2] [3,3,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom422x431 : SomeSign (rowsShape [4,2,2]) (columnShape [4,3,1]) :=
  route_atom (n:=8) [4,2,2] [4,3,1] [3,2,2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom422x44 : SomeSign (rowsShape [4,2,2]) (columnShape [4,4]) :=
  route_atom (n:=8) [4,2,2] [4,4] [2,2,2,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom422x5111 : SomeSign (rowsShape [4,2,2]) (columnShape [5,1,1,1]) :=
  route_atom (n:=8) [4,2,2] [5,1,1,1] [4,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom422x521 : SomeSign (rowsShape [4,2,2]) (columnShape [5,2,1]) :=
  route_atom (n:=8) [4,2,2] [5,2,1] [3,2,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom422x53 : SomeSign (rowsShape [4,2,2]) (columnShape [5,3]) :=
  route_atom (n:=8) [4,2,2] [5,3] [2,2,2,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom422x611 : SomeSign (rowsShape [4,2,2]) (columnShape [6,1,1]) :=
  route_atom (n:=8) [4,2,2] [6,1,1] [3,1,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom422x62 : SomeSign (rowsShape [4,2,2]) (columnShape [6,2]) :=
  route_atom (n:=8) [4,2,2] [6,2] [2,2,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom431x332 : SomeSign (rowsShape [4,3,1]) (columnShape [3,3,2]) :=
  route_atom (n:=8) [4,3,1] [3,3,2] [3,3,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom431x422 : SomeSign (rowsShape [4,3,1]) (columnShape [4,2,2]) :=
  route_atom (n:=8) [4,3,1] [4,2,2] [3,3,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom431x521 : SomeSign (rowsShape [4,3,1]) (columnShape [5,2,1]) :=
  route_atom (n:=8) [4,3,1] [5,2,1] [3,2,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom5111x422 : SomeSign (rowsShape [5,1,1,1]) (columnShape [4,2,2]) :=
  route_atom (n:=8) [5,1,1,1] [4,2,2] [3,3,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom5111x44 : SomeSign (rowsShape [5,1,1,1]) (columnShape [4,4]) :=
  route_atom (n:=8) [5,1,1,1] [4,4] [2,2,2,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom5111x53 : SomeSign (rowsShape [5,1,1,1]) (columnShape [5,3]) :=
  route_atom (n:=8) [5,1,1,1] [5,3] [2,2,2,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom5111x62 : SomeSign (rowsShape [5,1,1,1]) (columnShape [6,2]) :=
  route_atom (n:=8) [5,1,1,1] [6,2] [2,2,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom5111x71 : SomeSign (rowsShape [5,1,1,1]) (columnShape [7,1]) :=
  route_atom (n:=8) [5,1,1,1] [7,1] [2,1,1,1,1,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom521x332 : SomeSign (rowsShape [5,2,1]) (columnShape [3,3,2]) :=
  route_atom (n:=8) [5,2,1] [3,3,2] [3,3,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom521x422 : SomeSign (rowsShape [5,2,1]) (columnShape [4,2,2]) :=
  route_atom (n:=8) [5,2,1] [4,2,2] [3,3,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom521x44 : SomeSign (rowsShape [5,2,1]) (columnShape [4,4]) :=
  route_atom (n:=8) [5,2,1] [4,4] [2,2,2,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom521x53 : SomeSign (rowsShape [5,2,1]) (columnShape [5,3]) :=
  route_atom (n:=8) [5,2,1] [5,3] [2,2,2,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom53x332 : SomeSign (rowsShape [5,3]) (columnShape [3,3,2]) :=
  route_atom (n:=8) [5,3] [3,3,2] [3,3,2] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom53x431 : SomeSign (rowsShape [5,3]) (columnShape [4,3,1]) :=
  route_atom (n:=8) [5,3] [4,3,1] [3,2,2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom3321x333 : SomeSign (rowsShape [3,3,2,1]) (columnShape [3,3,3]) :=
  route_atom (n:=9) [3,3,2,1] [3,3,3] [3,3,3] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom3321x54 : SomeSign (rowsShape [3,3,2,1]) (columnShape [5,4]) :=
  route_atom (n:=9) [3,3,2,1] [5,4] [2,2,2,2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom3321x63 : SomeSign (rowsShape [3,3,2,1]) (columnShape [6,3]) :=
  route_atom (n:=9) [3,3,2,1] [6,3] [2,2,2,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom3321x711 : SomeSign (rowsShape [3,3,2,1]) (columnShape [7,1,1]) :=
  route_atom (n:=9) [3,3,2,1] [7,1,1] [3,1,1,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom3321x72 : SomeSign (rowsShape [3,3,2,1]) (columnShape [7,2]) :=
  route_atom (n:=9) [3,3,2,1] [7,2] [2,2,1,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom3321x81 : SomeSign (rowsShape [3,3,2,1]) (columnShape [8,1]) :=
  route_atom (n:=9) [3,3,2,1] [8,1] [2,1,1,1,1,1,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom333x3222 : SomeSign (rowsShape [3,3,3]) (columnShape [3,2,2,2]) :=
  route_atom (n:=9) [3,3,3] [3,2,2,2] [4,4,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom333x333 : SomeSign (rowsShape [3,3,3]) (columnShape [3,3,3]) :=
  route_atom (n:=9) [3,3,3] [3,3,3] [3,3,3] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom333x4221 : SomeSign (rowsShape [3,3,3]) (columnShape [4,2,2,1]) :=
  route_atom (n:=9) [3,3,3] [4,2,2,1] [4,3,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom333x441 : SomeSign (rowsShape [3,3,3]) (columnShape [4,4,1]) :=
  route_atom (n:=9) [3,3,3] [4,4,1] [3,2,2,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom333x522 : SomeSign (rowsShape [3,3,3]) (columnShape [5,2,2]) :=
  route_atom (n:=9) [3,3,3] [5,2,2] [3,3,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom333x63 : SomeSign (rowsShape [3,3,3]) (columnShape [6,3]) :=
  route_atom (n:=9) [3,3,3] [6,3] [2,2,2,1,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom333x72 : SomeSign (rowsShape [3,3,3]) (columnShape [7,2]) :=
  route_atom (n:=9) [3,3,3] [7,2] [2,2,1,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom333x9 : SomeSign (rowsShape [3,3,3]) (columnShape [9]) :=
  route_atom (n:=9) [3,3,3] [9] [1,1,1,1,1,1,1,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom4311x3222 : SomeSign (rowsShape [4,3,1,1]) (columnShape [3,2,2,2]) :=
  route_atom (n:=9) [4,3,1,1] [3,2,2,2] [4,4,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom4311x333 : SomeSign (rowsShape [4,3,1,1]) (columnShape [3,3,3]) :=
  route_atom (n:=9) [4,3,1,1] [3,3,3] [3,3,3] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom4311x432 : SomeSign (rowsShape [4,3,1,1]) (columnShape [4,3,2]) :=
  route_atom (n:=9) [4,3,1,1] [4,3,2] [3,3,2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom4311x522 : SomeSign (rowsShape [4,3,1,1]) (columnShape [5,2,2]) :=
  route_atom (n:=9) [4,3,1,1] [5,2,2] [3,3,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom4311x54 : SomeSign (rowsShape [4,3,1,1]) (columnShape [5,4]) :=
  route_atom (n:=9) [4,3,1,1] [5,4] [2,2,2,2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom4311x63 : SomeSign (rowsShape [4,3,1,1]) (columnShape [6,3]) :=
  route_atom (n:=9) [4,3,1,1] [6,3] [2,2,2,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom4311x72 : SomeSign (rowsShape [4,3,1,1]) (columnShape [7,2]) :=
  route_atom (n:=9) [4,3,1,1] [7,2] [2,2,1,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom4311x81 : SomeSign (rowsShape [4,3,1,1]) (columnShape [8,1]) :=
  route_atom (n:=9) [4,3,1,1] [8,1] [2,1,1,1,1,1,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom432x3222 : SomeSign (rowsShape [4,3,2]) (columnShape [3,2,2,2]) :=
  route_atom (n:=9) [4,3,2] [3,2,2,2] [4,4,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom432x42111 : SomeSign (rowsShape [4,3,2]) (columnShape [4,2,1,1,1]) :=
  route_atom (n:=9) [4,3,2] [4,2,1,1,1] [5,2,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom432x4221 : SomeSign (rowsShape [4,3,2]) (columnShape [4,2,2,1]) :=
  route_atom (n:=9) [4,3,2] [4,2,2,1] [4,3,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom432x4311 : SomeSign (rowsShape [4,3,2]) (columnShape [4,3,1,1]) :=
  route_atom (n:=9) [4,3,2] [4,3,1,1] [4,2,2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom432x432 : SomeSign (rowsShape [4,3,2]) (columnShape [4,3,2]) :=
  route_atom (n:=9) [4,3,2] [4,3,2] [3,3,2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom432x441 : SomeSign (rowsShape [4,3,2]) (columnShape [4,4,1]) :=
  route_atom (n:=9) [4,3,2] [4,4,1] [3,2,2,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom432x5211 : SomeSign (rowsShape [4,3,2]) (columnShape [5,2,1,1]) :=
  route_atom (n:=9) [4,3,2] [5,2,1,1] [4,2,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom432x522 : SomeSign (rowsShape [4,3,2]) (columnShape [5,2,2]) :=
  route_atom (n:=9) [4,3,2] [5,2,2] [3,3,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom432x531 : SomeSign (rowsShape [4,3,2]) (columnShape [5,3,1]) :=
  route_atom (n:=9) [4,3,2] [5,3,1] [3,2,2,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom432x54 : SomeSign (rowsShape [4,3,2]) (columnShape [5,4]) :=
  route_atom (n:=9) [4,3,2] [5,4] [2,2,2,2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom432x6111 : SomeSign (rowsShape [4,3,2]) (columnShape [6,1,1,1]) :=
  route_atom (n:=9) [4,3,2] [6,1,1,1] [4,1,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom432x621 : SomeSign (rowsShape [4,3,2]) (columnShape [6,2,1]) :=
  route_atom (n:=9) [4,3,2] [6,2,1] [3,2,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom432x63 : SomeSign (rowsShape [4,3,2]) (columnShape [6,3]) :=
  route_atom (n:=9) [4,3,2] [6,3] [2,2,2,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom432x711 : SomeSign (rowsShape [4,3,2]) (columnShape [7,1,1]) :=
  route_atom (n:=9) [4,3,2] [7,1,1] [3,1,1,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom432x72 : SomeSign (rowsShape [4,3,2]) (columnShape [7,2]) :=
  route_atom (n:=9) [4,3,2] [7,2] [2,2,1,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom432x81 : SomeSign (rowsShape [4,3,2]) (columnShape [8,1]) :=
  route_atom (n:=9) [4,3,2] [8,1] [2,1,1,1,1,1,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom441x54 : SomeSign (rowsShape [4,4,1]) (columnShape [5,4]) :=
  route_atom (n:=9) [4,4,1] [5,4] [2,2,2,2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom441x63 : SomeSign (rowsShape [4,4,1]) (columnShape [6,3]) :=
  route_atom (n:=9) [4,4,1] [6,3] [2,2,2,1,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom5211x333 : SomeSign (rowsShape [5,2,1,1]) (columnShape [3,3,3]) :=
  route_atom (n:=9) [5,2,1,1] [3,3,3] [3,3,3] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom5211x54 : SomeSign (rowsShape [5,2,1,1]) (columnShape [5,4]) :=
  route_atom (n:=9) [5,2,1,1] [5,4] [2,2,2,2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom5211x63 : SomeSign (rowsShape [5,2,1,1]) (columnShape [6,3]) :=
  route_atom (n:=9) [5,2,1,1] [6,3] [2,2,2,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom5211x72 : SomeSign (rowsShape [5,2,1,1]) (columnShape [7,2]) :=
  route_atom (n:=9) [5,2,1,1] [7,2] [2,2,1,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom522x522 : SomeSign (rowsShape [5,2,2]) (columnShape [5,2,2]) :=
  route_atom (n:=9) [5,2,2] [5,2,2] [3,3,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom522x54 : SomeSign (rowsShape [5,2,2]) (columnShape [5,4]) :=
  route_atom (n:=9) [5,2,2] [5,4] [2,2,2,2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom522x63 : SomeSign (rowsShape [5,2,2]) (columnShape [6,3]) :=
  route_atom (n:=9) [5,2,2] [6,3] [2,2,2,1,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom531x3222 : SomeSign (rowsShape [5,3,1]) (columnShape [3,2,2,2]) :=
  route_atom (n:=9) [5,3,1] [3,2,2,2] [4,4,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom531x333 : SomeSign (rowsShape [5,3,1]) (columnShape [3,3,3]) :=
  route_atom (n:=9) [5,3,1] [3,3,3] [3,3,3] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom531x432 : SomeSign (rowsShape [5,3,1]) (columnShape [4,3,2]) :=
  route_atom (n:=9) [5,3,1] [4,3,2] [3,3,2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom531x522 : SomeSign (rowsShape [5,3,1]) (columnShape [5,2,2]) :=
  route_atom (n:=9) [5,3,1] [5,2,2] [3,3,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom531x63 : SomeSign (rowsShape [5,3,1]) (columnShape [6,3]) :=
  route_atom (n:=9) [5,3,1] [6,3] [2,2,2,1,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

#print axioms routeAtom531x63
end
end KiwiLean.S0047.FiniteCore
