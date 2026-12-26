import KiwiLean.S0047.FiniteDonorReach

/-! Ordinary signed packets needed for the donor paths at degrees 48–48. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem routeAtom3221x2222 : SomeSign (rowsShape [3,2,2,1]) (columnShape [2,2,2,2]) :=
  route_atom (n:=8) [3,2,2,1] [2,2,2,2] [4,4] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom3221x422 : SomeSign (rowsShape [3,2,2,1]) (columnShape [4,2,2]) :=
  route_atom (n:=8) [3,2,2,1] [4,2,2] [3,3,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom3221x44 : SomeSign (rowsShape [3,2,2,1]) (columnShape [4,4]) :=
  route_atom (n:=8) [3,2,2,1] [4,4] [2,2,2,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom3221x62 : SomeSign (rowsShape [3,2,2,1]) (columnShape [6,2]) :=
  route_atom (n:=8) [3,2,2,1] [6,2] [2,2,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom521x22211 : SomeSign (rowsShape [5,2,1]) (columnShape [2,2,2,1,1]) :=
  route_atom (n:=8) [5,2,1] [2,2,2,1,1] [5,3] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom521x3221 : SomeSign (rowsShape [5,2,1]) (columnShape [3,2,2,1]) :=
  route_atom (n:=8) [5,2,1] [3,2,2,1] [4,3,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom521x41111 : SomeSign (rowsShape [5,2,1]) (columnShape [4,1,1,1,1]) :=
  route_atom (n:=8) [5,2,1] [4,1,1,1,1] [5,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom432x33111 : SomeSign (rowsShape [4,3,2]) (columnShape [3,3,1,1,1]) :=
  route_atom (n:=9) [4,3,2] [3,3,1,1,1] [5,2,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom432x51111 : SomeSign (rowsShape [4,3,2]) (columnShape [5,1,1,1,1]) :=
  route_atom (n:=9) [4,3,2] [5,1,1,1,1] [5,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

#print axioms routeAtom432x51111
end
end KiwiLean.S0047.FiniteCore
