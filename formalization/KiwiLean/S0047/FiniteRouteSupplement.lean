import KiwiLean.S0047.FiniteDonorReach

/-! Additional signed packets for the donor paths at even degrees. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem routeAtom4111x7 : SomeSign (rowsShape [4,1,1,1]) (columnShape [7]) :=
  route_atom (n:=7) [4,1,1,1] [7] [1,1,1,1,1,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom61x22111 : SomeSign (rowsShape [6,1]) (columnShape [2,2,1,1,1]) :=
  route_atom (n:=7) [6,1] [2,2,1,1,1] [5,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom71x221111 : SomeSign (rowsShape [7,1]) (columnShape [2,2,1,1,1,1]) :=
  route_atom (n:=8) [7,1] [2,2,1,1,1,1] [6,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom441x531 : SomeSign (rowsShape [4,4,1]) (columnShape [5,3,1]) :=
  route_atom (n:=9) [4,4,1] [5,3,1] [3,2,2,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom441x6111 : SomeSign (rowsShape [4,4,1]) (columnShape [6,1,1,1]) :=
  route_atom (n:=9) [4,4,1] [6,1,1,1] [4,1,1,1,1,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom5211x81 : SomeSign (rowsShape [5,2,1,1]) (columnShape [8,1]) :=
  route_atom (n:=9) [5,2,1,1] [8,1] [2,1,1,1,1,1,1,1] false (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom54x22221 : SomeSign (rowsShape [5,4]) (columnShape [2,2,2,2,1]) :=
  route_atom (n:=9) [5,4] [2,2,2,2,1] [5,4] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom54x3222 : SomeSign (rowsShape [5,4]) (columnShape [3,2,2,2]) :=
  route_atom (n:=9) [5,4] [3,2,2,2] [4,4,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom63x22221 : SomeSign (rowsShape [6,3]) (columnShape [2,2,2,2,1]) :=
  route_atom (n:=9) [6,3] [2,2,2,2,1] [5,4] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom63x32211 : SomeSign (rowsShape [6,3]) (columnShape [3,2,2,1,1]) :=
  route_atom (n:=9) [6,3] [3,2,2,1,1] [5,3,1] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

theorem routeAtom63x3321 : SomeSign (rowsShape [6,3]) (columnShape [3,3,2,1]) :=
  route_atom (n:=9) [6,3] [3,3,2,1] [4,3,2] true (by decide)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide +kernel)

#print axioms routeAtom63x3321
end
end KiwiLean.S0047.FiniteCore
