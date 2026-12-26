import KiwiLean.S0047.FiniteDirectPieces

namespace KiwiLean.S0047.FiniteCore.Pieces
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part4322y74 : Both (rowsShape [4,3,2,2]) (columnShape [7,4]) :=
  dual (n:=11) [4,3,2,2] [7,4] [2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part533y74 : SomeSign (rowsShape [5,3,3]) (columnShape [7,4]) :=
  route_atom (n:=11) [5,3,3] [7,4] [2,2,2,2,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part533y83 : SomeSign (rowsShape [5,3,3]) (columnShape [8,3]) :=
  route_atom (n:=11) [5,3,3] [8,3] [2,2,2,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5411y74 : Both (rowsShape [5,4,1,1]) (columnShape [7,4]) :=
  dual (n:=11) [5,4,1,1] [7,4] [2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part542y74 : Both (rowsShape [5,4,2]) (columnShape [7,4]) :=
  dual (n:=11) [5,4,2] [7,4] [2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43221y66 : Both (rowsShape [4,3,2,2,1]) (columnShape [6,6]) :=
  dual (n:=12) [4,3,2,2,1] [6,6] [2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43221y75 : Both (rowsShape [4,3,2,2,1]) (columnShape [7,5]) :=
  dual (n:=12) [4,3,2,2,1] [7,5] [2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43221y84 : Both (rowsShape [4,3,2,2,1]) (columnShape [8,4]) :=
  dual (n:=12) [4,3,2,2,1] [8,4] [2,2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4332y75 : Both (rowsShape [4,3,3,2]) (columnShape [7,5]) :=
  dual (n:=12) [4,3,3,2] [7,5] [2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4332y84 : Both (rowsShape [4,3,3,2]) (columnShape [8,4]) :=
  dual (n:=12) [4,3,3,2] [8,4] [2,2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part44211y75 : SomeSign (rowsShape [4,4,2,1,1]) (columnShape [7,5]) :=
  route_atom (n:=12) [4,4,2,1,1] [7,5] [2,2,2,2,2,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4422y66 : Both (rowsShape [4,4,2,2]) (columnShape [6,6]) :=
  dual (n:=12) [4,4,2,2] [6,6] [2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part444y66 : SomeSign (rowsShape [4,4,4]) (columnShape [6,6]) :=
  route_atom (n:=12) [4,4,4] [6,6] [2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5331y75 : Both (rowsShape [5,3,3,1]) (columnShape [7,5]) :=
  dual (n:=12) [5,3,3,1] [7,5] [2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part543y75 : Both (rowsShape [5,4,3]) (columnShape [7,5]) :=
  dual (n:=12) [5,4,3] [7,5] [2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part552y75 : SomeSign (rowsShape [5,5,2]) (columnShape [7,5]) :=
  route_atom (n:=12) [5,5,2] [7,5] [2,2,2,2,2,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part552y84 : SomeSign (rowsShape [5,5,2]) (columnShape [8,4]) :=
  route_atom (n:=12) [5,5,2] [8,4] [2,2,2,2,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part62211y75 : Both (rowsShape [6,2,2,1,1]) (columnShape [7,5]) :=
  dual (n:=12) [6,2,2,1,1] [7,5] [2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6321y75 : Both (rowsShape [6,3,2,1]) (columnShape [7,5]) :=
  dual (n:=12) [6,3,2,1] [7,5] [2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6411y75 : SomeSign (rowsShape [6,4,1,1]) (columnShape [7,5]) :=
  route_atom (n:=12) [6,4,1,1] [7,5] [2,2,2,2,2,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part7221y75 : SomeSign (rowsShape [7,2,2,1]) (columnShape [7,5]) :=
  route_atom (n:=12) [7,2,2,1] [7,5] [2,2,2,2,2,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part7221y75
end
end KiwiLean.S0047.FiniteCore.Pieces
