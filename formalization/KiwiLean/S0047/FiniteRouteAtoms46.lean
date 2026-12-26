import KiwiLean.S0047.FiniteDonorReach

/-! Ordinary signed packets needed for the donor paths at degrees 46–46. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem routeAtom511x4111 : SomeSign (rowsShape [5,1,1]) (columnShape [4,1,1,1]) :=
  route_atom (n:=7) [5,1,1] [4,1,1,1] [4,1,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom511x511 : SomeSign (rowsShape [5,1,1]) (columnShape [5,1,1]) :=
  route_atom (n:=7) [5,1,1] [5,1,1] [3,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom4311x411111 : SomeSign (rowsShape [4,3,1,1]) (columnShape [4,1,1,1,1,1]) :=
  route_atom (n:=9) [4,3,1,1] [4,1,1,1,1,1] [6,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom4311x42111 : SomeSign (rowsShape [4,3,1,1]) (columnShape [4,2,1,1,1]) :=
  route_atom (n:=9) [4,3,1,1] [4,2,1,1,1] [5,2,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom4311x4311 : SomeSign (rowsShape [4,3,1,1]) (columnShape [4,3,1,1]) :=
  route_atom (n:=9) [4,3,1,1] [4,3,1,1] [4,2,2,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom4311x51111 : SomeSign (rowsShape [4,3,1,1]) (columnShape [5,1,1,1,1]) :=
  route_atom (n:=9) [4,3,1,1] [5,1,1,1,1] [5,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom4311x5211 : SomeSign (rowsShape [4,3,1,1]) (columnShape [5,2,1,1]) :=
  route_atom (n:=9) [4,3,1,1] [5,2,1,1] [4,2,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom4311x6111 : SomeSign (rowsShape [4,3,1,1]) (columnShape [6,1,1,1]) :=
  route_atom (n:=9) [4,3,1,1] [6,1,1,1] [4,1,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom4311x711 : SomeSign (rowsShape [4,3,1,1]) (columnShape [7,1,1]) :=
  route_atom (n:=9) [4,3,1,1] [7,1,1] [3,1,1,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

#print axioms routeAtom4311x711
end
end KiwiLean.S0047.FiniteCore
