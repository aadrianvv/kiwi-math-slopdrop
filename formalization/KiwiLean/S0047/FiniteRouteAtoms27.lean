import KiwiLean.S0047.FiniteDonorReach

/-! Ordinary signed packets needed for the donor paths at degrees 27–29. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem routeAtom2x11 : SomeSign (rowsShape [2]) (columnShape [1,1]) :=
  route_atom (n:=2) [2] [1,1] [2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom21x3 : SomeSign (rowsShape [2,1]) (columnShape [3]) :=
  route_atom (n:=3) [2,1] [3] [1,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom3x111 : SomeSign (rowsShape [3]) (columnShape [1,1,1]) :=
  route_atom (n:=3) [3] [1,1,1] [3] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom22x22 : SomeSign (rowsShape [2,2]) (columnShape [2,2]) :=
  route_atom (n:=4) [2,2] [2,2] [2,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom22x4 : SomeSign (rowsShape [2,2]) (columnShape [4]) :=
  route_atom (n:=4) [2,2] [4] [1,1,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom31x211 : SomeSign (rowsShape [3,1]) (columnShape [2,1,1]) :=
  route_atom (n:=4) [3,1] [2,1,1] [3,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom31x22 : SomeSign (rowsShape [3,1]) (columnShape [2,2]) :=
  route_atom (n:=4) [3,1] [2,2] [2,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom31x31 : SomeSign (rowsShape [3,1]) (columnShape [3,1]) :=
  route_atom (n:=4) [3,1] [3,1] [2,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom221x32 : SomeSign (rowsShape [2,2,1]) (columnShape [3,2]) :=
  route_atom (n:=5) [2,2,1] [3,2] [2,2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom311x5 : SomeSign (rowsShape [3,1,1]) (columnShape [5]) :=
  route_atom (n:=5) [3,1,1] [5] [1,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom32x11111 : SomeSign (rowsShape [3,2]) (columnShape [1,1,1,1,1]) :=
  route_atom (n:=5) [3,2] [1,1,1,1,1] [5] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom32x2111 : SomeSign (rowsShape [3,2]) (columnShape [2,1,1,1]) :=
  route_atom (n:=5) [3,2] [2,1,1,1] [4,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom32x221 : SomeSign (rowsShape [3,2]) (columnShape [2,2,1]) :=
  route_atom (n:=5) [3,2] [2,2,1] [3,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom32x311 : SomeSign (rowsShape [3,2]) (columnShape [3,1,1]) :=
  route_atom (n:=5) [3,2] [3,1,1] [3,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom32x32 : SomeSign (rowsShape [3,2]) (columnShape [3,2]) :=
  route_atom (n:=5) [3,2] [3,2] [2,2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom32x41 : SomeSign (rowsShape [3,2]) (columnShape [4,1]) :=
  route_atom (n:=5) [3,2] [4,1] [2,1,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom41x221 : SomeSign (rowsShape [4,1]) (columnShape [2,2,1]) :=
  route_atom (n:=5) [4,1] [2,2,1] [3,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom41x311 : SomeSign (rowsShape [4,1]) (columnShape [3,1,1]) :=
  route_atom (n:=5) [4,1] [3,1,1] [3,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom5x11111 : SomeSign (rowsShape [5]) (columnShape [1,1,1,1,1]) :=
  route_atom (n:=5) [5] [1,1,1,1,1] [5] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom321x2211 : SomeSign (rowsShape [3,2,1]) (columnShape [2,2,1,1]) :=
  route_atom (n:=6) [3,2,1] [2,2,1,1] [4,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom321x222 : SomeSign (rowsShape [3,2,1]) (columnShape [2,2,2]) :=
  route_atom (n:=6) [3,2,1] [2,2,2] [3,3] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom321x3111 : SomeSign (rowsShape [3,2,1]) (columnShape [3,1,1,1]) :=
  route_atom (n:=6) [3,2,1] [3,1,1,1] [4,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom321x321 : SomeSign (rowsShape [3,2,1]) (columnShape [3,2,1]) :=
  route_atom (n:=6) [3,2,1] [3,2,1] [3,2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom321x33 : SomeSign (rowsShape [3,2,1]) (columnShape [3,3]) :=
  route_atom (n:=6) [3,2,1] [3,3] [2,2,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom321x411 : SomeSign (rowsShape [3,2,1]) (columnShape [4,1,1]) :=
  route_atom (n:=6) [3,2,1] [4,1,1] [3,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom321x42 : SomeSign (rowsShape [3,2,1]) (columnShape [4,2]) :=
  route_atom (n:=6) [3,2,1] [4,2] [2,2,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom321x51 : SomeSign (rowsShape [3,2,1]) (columnShape [5,1]) :=
  route_atom (n:=6) [3,2,1] [5,1] [2,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom321x6 : SomeSign (rowsShape [3,2,1]) (columnShape [6]) :=
  route_atom (n:=6) [3,2,1] [6] [1,1,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom33x2211 : SomeSign (rowsShape [3,3]) (columnShape [2,2,1,1]) :=
  route_atom (n:=6) [3,3] [2,2,1,1] [4,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom33x33 : SomeSign (rowsShape [3,3]) (columnShape [3,3]) :=
  route_atom (n:=6) [3,3] [3,3] [2,2,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom33x411 : SomeSign (rowsShape [3,3]) (columnShape [4,1,1]) :=
  route_atom (n:=6) [3,3] [4,1,1] [3,1,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom42x21111 : SomeSign (rowsShape [4,2]) (columnShape [2,1,1,1,1]) :=
  route_atom (n:=6) [4,2] [2,1,1,1,1] [5,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom42x2211 : SomeSign (rowsShape [4,2]) (columnShape [2,2,1,1]) :=
  route_atom (n:=6) [4,2] [2,2,1,1] [4,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom42x3111 : SomeSign (rowsShape [4,2]) (columnShape [3,1,1,1]) :=
  route_atom (n:=6) [4,2] [3,1,1,1] [4,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom42x321 : SomeSign (rowsShape [4,2]) (columnShape [3,2,1]) :=
  route_atom (n:=6) [4,2] [3,2,1] [3,2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom42x33 : SomeSign (rowsShape [4,2]) (columnShape [3,3]) :=
  route_atom (n:=6) [4,2] [3,3] [2,2,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom42x411 : SomeSign (rowsShape [4,2]) (columnShape [4,1,1]) :=
  route_atom (n:=6) [4,2] [4,1,1] [3,1,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom331x22111 : SomeSign (rowsShape [3,3,1]) (columnShape [2,2,1,1,1]) :=
  route_atom (n:=7) [3,3,1] [2,2,1,1,1] [5,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom331x2221 : SomeSign (rowsShape [3,3,1]) (columnShape [2,2,2,1]) :=
  route_atom (n:=7) [3,3,1] [2,2,2,1] [4,3] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom331x31111 : SomeSign (rowsShape [3,3,1]) (columnShape [3,1,1,1,1]) :=
  route_atom (n:=7) [3,3,1] [3,1,1,1,1] [5,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom331x3211 : SomeSign (rowsShape [3,3,1]) (columnShape [3,2,1,1]) :=
  route_atom (n:=7) [3,3,1] [3,2,1,1] [4,2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom331x322 : SomeSign (rowsShape [3,3,1]) (columnShape [3,2,2]) :=
  route_atom (n:=7) [3,3,1] [3,2,2] [3,3,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom331x331 : SomeSign (rowsShape [3,3,1]) (columnShape [3,3,1]) :=
  route_atom (n:=7) [3,3,1] [3,3,1] [3,2,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom331x4111 : SomeSign (rowsShape [3,3,1]) (columnShape [4,1,1,1]) :=
  route_atom (n:=7) [3,3,1] [4,1,1,1] [4,1,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom331x421 : SomeSign (rowsShape [3,3,1]) (columnShape [4,2,1]) :=
  route_atom (n:=7) [3,3,1] [4,2,1] [3,2,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom331x43 : SomeSign (rowsShape [3,3,1]) (columnShape [4,3]) :=
  route_atom (n:=7) [3,3,1] [4,3] [2,2,2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom331x511 : SomeSign (rowsShape [3,3,1]) (columnShape [5,1,1]) :=
  route_atom (n:=7) [3,3,1] [5,1,1] [3,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom331x52 : SomeSign (rowsShape [3,3,1]) (columnShape [5,2]) :=
  route_atom (n:=7) [3,3,1] [5,2] [2,2,1,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom331x61 : SomeSign (rowsShape [3,3,1]) (columnShape [6,1]) :=
  route_atom (n:=7) [3,3,1] [6,1] [2,1,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom421x52 : SomeSign (rowsShape [4,2,1]) (columnShape [5,2]) :=
  route_atom (n:=7) [4,2,1] [5,2] [2,2,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom43x2221 : SomeSign (rowsShape [4,3]) (columnShape [2,2,2,1]) :=
  route_atom (n:=7) [4,3] [2,2,2,1] [4,3] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom43x322 : SomeSign (rowsShape [4,3]) (columnShape [3,2,2]) :=
  route_atom (n:=7) [4,3] [3,2,2] [3,3,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom43x331 : SomeSign (rowsShape [4,3]) (columnShape [3,3,1]) :=
  route_atom (n:=7) [4,3] [3,3,1] [3,2,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom43x4111 : SomeSign (rowsShape [4,3]) (columnShape [4,1,1,1]) :=
  route_atom (n:=7) [4,3] [4,1,1,1] [4,1,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom43x421 : SomeSign (rowsShape [4,3]) (columnShape [4,2,1]) :=
  route_atom (n:=7) [4,3] [4,2,1] [3,2,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom43x43 : SomeSign (rowsShape [4,3]) (columnShape [4,3]) :=
  route_atom (n:=7) [4,3] [4,3] [2,2,2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom52x322 : SomeSign (rowsShape [5,2]) (columnShape [3,2,2]) :=
  route_atom (n:=7) [5,2] [3,2,2] [3,3,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom52x331 : SomeSign (rowsShape [5,2]) (columnShape [3,3,1]) :=
  route_atom (n:=7) [5,2] [3,3,1] [3,2,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom431x44 : SomeSign (rowsShape [4,3,1]) (columnShape [4,4]) :=
  route_atom (n:=8) [4,3,1] [4,4] [2,2,2,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom431x53 : SomeSign (rowsShape [4,3,1]) (columnShape [5,3]) :=
  route_atom (n:=8) [4,3,1] [5,3] [2,2,2,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom431x62 : SomeSign (rowsShape [4,3,1]) (columnShape [6,2]) :=
  route_atom (n:=8) [4,3,1] [6,2] [2,2,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom44x2222 : SomeSign (rowsShape [4,4]) (columnShape [2,2,2,2]) :=
  route_atom (n:=8) [4,4] [2,2,2,2] [4,4] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom44x422 : SomeSign (rowsShape [4,4]) (columnShape [4,2,2]) :=
  route_atom (n:=8) [4,4] [4,2,2] [3,3,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom44x44 : SomeSign (rowsShape [4,4]) (columnShape [4,4]) :=
  route_atom (n:=8) [4,4] [4,4] [2,2,2,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom53x2222 : SomeSign (rowsShape [5,3]) (columnShape [2,2,2,2]) :=
  route_atom (n:=8) [5,3] [2,2,2,2] [4,4] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom53x422 : SomeSign (rowsShape [5,3]) (columnShape [4,2,2]) :=
  route_atom (n:=8) [5,3] [4,2,2] [3,3,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom531x54 : SomeSign (rowsShape [5,3,1]) (columnShape [5,4]) :=
  route_atom (n:=9) [5,3,1] [5,4] [2,2,2,2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

#print axioms routeAtom531x54
end
end KiwiLean.S0047.FiniteCore
