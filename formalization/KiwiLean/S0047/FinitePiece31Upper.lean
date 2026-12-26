import KiwiLean.S0047.FiniteDirectPieces

namespace KiwiLean.S0047.FiniteCore.Pieces.ThirtyOne
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part33332y77 : SomeSign (rowsShape [3,3,3,3,2]) (columnShape [7,7]) :=
  route_atom (n:=14) [3,3,3,3,2] [7,7] [2,2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part44221y76 : Both (rowsShape [4,4,2,2,1]) (columnShape [7,6]) :=
  dual (n:=13) [4,4,2,2,1] [7,6] [2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part53221y76 : SomeSign (rowsShape [5,3,2,2,1]) (columnShape [7,6]) :=
  route_atom (n:=13) [5,3,2,2,1] [7,6] [2,2,2,2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part53311y76 : SomeSign (rowsShape [5,3,3,1,1]) (columnShape [7,6]) :=
  route_atom (n:=13) [5,3,3,1,1] [7,6] [2,2,2,2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part533111y77 : Both (rowsShape [5,3,3,1,1,1]) (columnShape [7,7]) :=
  dual (n:=14) [5,3,3,1,1,1] [7,7] [2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part533111y86 : Both (rowsShape [5,3,3,1,1,1]) (columnShape [8,6]) :=
  dual (n:=14) [5,3,3,1,1,1] [8,6] [2,2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part54211y85 : SomeSign (rowsShape [5,4,2,1,1]) (columnShape [8,5]) :=
  route_atom (n:=13) [5,4,2,1,1] [8,5] [2,2,2,2,2,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part54211y94 : SomeSign (rowsShape [5,4,2,1,1]) (columnShape [9,4]) :=
  route_atom (n:=13) [5,4,2,1,1] [9,4] [2,2,2,2,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part55211y77 : Both (rowsShape [5,5,2,1,1]) (columnShape [7,7]) :=
  dual (n:=14) [5,5,2,1,1] [7,7] [2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part63211y76 : Both (rowsShape [6,3,2,1,1]) (columnShape [7,6]) :=
  dual (n:=13) [6,3,2,1,1] [7,6] [2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part63211y85 : Both (rowsShape [6,3,2,1,1]) (columnShape [8,5]) :=
  dual (n:=13) [6,3,2,1,1] [8,5] [2,2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6331y85 : Both (rowsShape [6,3,3,1]) (columnShape [8,5]) :=
  dual (n:=13) [6,3,3,1] [8,5] [2,2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6331y94 : Both (rowsShape [6,3,3,1]) (columnShape [9,4]) :=
  dual (n:=13) [6,3,3,1] [9,4] [2,2,2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part63311y77 : SomeSign (rowsShape [6,3,3,1,1]) (columnShape [7,7]) :=
  route_atom (n:=14) [6,3,3,1,1] [7,7] [2,2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part633111y87 : Both (rowsShape [6,3,3,1,1,1]) (columnShape [8,7]) :=
  dual (n:=15) [6,3,3,1,1,1] [8,7] [2,2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part65211y555 : Both (rowsShape [6,5,2,1,1]) (columnShape [5,5,5]) :=
  dual (n:=15) [6,5,2,1,1] [5,5,5] [3,3,3,3,3]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part7331y77 : SomeSign (rowsShape [7,3,3,1]) (columnShape [7,7]) :=
  route_atom (n:=14) [7,3,3,1] [7,7] [2,2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part33332y77

end
end KiwiLean.S0047.FiniteCore.Pieces.ThirtyOne
