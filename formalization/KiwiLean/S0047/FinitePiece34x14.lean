import KiwiLean.S0047.FiniteDirectPieces

namespace KiwiLean.S0047.FiniteCore.Pieces
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part532211y77 : Both (rowsShape [5,3,2,2,1,1]) (columnShape [7,7]) :=
  dual (n:=14) [5,3,2,2,1,1] [7,7] [2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part532211y86 : Both (rowsShape [5,3,2,2,1,1]) (columnShape [8,6]) :=
  dual (n:=14) [5,3,2,2,1,1] [8,6] [2,2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part54221y77 : Both (rowsShape [5,4,2,2,1]) (columnShape [7,7]) :=
  dual (n:=14) [5,4,2,2,1] [7,7] [2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part54221y86 : Both (rowsShape [5,4,2,2,1]) (columnShape [8,6]) :=
  dual (n:=14) [5,4,2,2,1] [8,6] [2,2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5432y77 : SomeSign (rowsShape [5,4,3,2]) (columnShape [7,7]) :=
  route_atom (n:=14) [5,4,3,2] [7,7] [2,2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5441y77 : SomeSign (rowsShape [5,4,4,1]) (columnShape [7,7]) :=
  route_atom (n:=14) [5,4,4,1] [7,7] [2,2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5441y86 : Both (rowsShape [5,4,4,1]) (columnShape [8,6]) :=
  dual (n:=14) [5,4,4,1] [8,6] [2,2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part55211y77 : Both (rowsShape [5,5,2,1,1]) (columnShape [7,7]) :=
  dual (n:=14) [5,5,2,1,1] [7,7] [2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5522y77 : Both (rowsShape [5,5,2,2]) (columnShape [7,7]) :=
  dual (n:=14) [5,5,2,2] [7,7] [2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5522y86 : Both (rowsShape [5,5,2,2]) (columnShape [8,6]) :=
  dual (n:=14) [5,5,2,2] [8,6] [2,2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5531y77 : SomeSign (rowsShape [5,5,3,1]) (columnShape [7,7]) :=
  route_atom (n:=14) [5,5,3,1] [7,7] [2,2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part63221y77 : Both (rowsShape [6,3,2,2,1]) (columnShape [7,7]) :=
  dual (n:=14) [6,3,2,2,1] [7,7] [2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part63221y86 : SomeSign (rowsShape [6,3,2,2,1]) (columnShape [8,6]) :=
  route_atom (n:=14) [6,3,2,2,1] [8,6] [2,2,2,2,2,2,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6422y77 : SomeSign (rowsShape [6,4,2,2]) (columnShape [7,7]) :=
  route_atom (n:=14) [6,4,2,2] [7,7] [2,2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6431y77 : Both (rowsShape [6,4,3,1]) (columnShape [7,7]) :=
  dual (n:=14) [6,4,3,1] [7,7] [2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part6431y77
end
end KiwiLean.S0047.FiniteCore.Pieces
