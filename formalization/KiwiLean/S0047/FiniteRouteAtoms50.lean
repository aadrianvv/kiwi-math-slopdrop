import KiwiLean.S0047.FiniteDonorReach

/-! Ordinary signed packets needed for the donor paths at degrees 50–50. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem routeAtom42x111111 : SomeSign (rowsShape [4,2]) (columnShape [1,1,1,1,1,1]) :=
  route_atom (n:=6) [4,2] [1,1,1,1,1,1] [6] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom61x31111 : SomeSign (rowsShape [6,1]) (columnShape [3,1,1,1,1]) :=
  route_atom (n:=7) [6,1] [3,1,1,1,1] [5,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom62x3221 : SomeSign (rowsShape [6,2]) (columnShape [3,2,2,1]) :=
  route_atom (n:=8) [6,2] [3,2,2,1] [4,3,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom4221x54 : SomeSign (rowsShape [4,2,2,1]) (columnShape [5,4]) :=
  route_atom (n:=9) [4,2,2,1] [5,4] [2,2,2,2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom4221x621 : SomeSign (rowsShape [4,2,2,1]) (columnShape [6,2,1]) :=
  route_atom (n:=9) [4,2,2,1] [6,2,1] [3,2,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom4221x711 : SomeSign (rowsShape [4,2,2,1]) (columnShape [7,1,1]) :=
  route_atom (n:=9) [4,2,2,1] [7,1,1] [3,1,1,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom522x621 : SomeSign (rowsShape [5,2,2]) (columnShape [6,2,1]) :=
  route_atom (n:=9) [5,2,2] [6,2,1] [3,2,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom621x22221 : SomeSign (rowsShape [6,2,1]) (columnShape [2,2,2,2,1]) :=
  route_atom (n:=9) [6,2,1] [2,2,2,2,1] [5,4] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom621x32211 : SomeSign (rowsShape [6,2,1]) (columnShape [3,2,2,1,1]) :=
  route_atom (n:=9) [6,2,1] [3,2,2,1,1] [5,3,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom621x333 : SomeSign (rowsShape [6,2,1]) (columnShape [3,3,3]) :=
  route_atom (n:=9) [6,2,1] [3,3,3] [3,3,3] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom621x411111 : SomeSign (rowsShape [6,2,1]) (columnShape [4,1,1,1,1,1]) :=
  route_atom (n:=9) [6,2,1] [4,1,1,1,1,1] [6,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom621x42111 : SomeSign (rowsShape [6,2,1]) (columnShape [4,2,1,1,1]) :=
  route_atom (n:=9) [6,2,1] [4,2,1,1,1] [5,2,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

#print axioms routeAtom621x42111
end
end KiwiLean.S0047.FiniteCore
