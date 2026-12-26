import KiwiLean.S0047.FiniteDirectPieces

namespace KiwiLean.S0047.FiniteCore.Pieces.ThirtyThree
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part432211y76 : Both (rowsShape [4,3,2,2,1,1]) (columnShape [7,6]) :=
  dual (n:=13) [4,3,2,2,1,1] [7,6] [2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43322y77 : SomeSign (rowsShape [4,3,3,2,2]) (columnShape [7,7]) :=
  route_atom (n:=14) [4,3,3,2,2] [7,7] [2,2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part44221y76 : Both (rowsShape [4,4,2,2,1]) (columnShape [7,6]) :=
  dual (n:=13) [4,4,2,2,1] [7,6] [2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part532211y77 : Both (rowsShape [5,3,2,2,1,1]) (columnShape [7,7]) :=
  dual (n:=14) [5,3,2,2,1,1] [7,7] [2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part54211y76 : SomeSign (rowsShape [5,4,2,1,1]) (columnShape [7,6]) :=
  route_atom (n:=13) [5,4,2,1,1] [7,6] [2,2,2,2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part553y76 : Both (rowsShape [5,5,3]) (columnShape [7,6]) :=
  dual (n:=13) [5,5,3] [7,6] [2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part63211ya3 : Both (rowsShape [6,3,2,1,1]) (columnShape [10,3]) :=
  dual (n:=13) [6,3,2,1,1] [10,3] [2,2,2,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part63221y77 : SomeSign (rowsShape [6,3,2,2,1]) (columnShape [7,7]) :=
  route_atom (n:=14) [6,3,2,2,1] [7,7] [2,2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6421y76 : SomeSign (rowsShape [6,4,2,1]) (columnShape [7,6]) :=
  route_atom (n:=13) [6,4,2,1] [7,6] [2,2,2,2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6431y77 : Both (rowsShape [6,4,3,1]) (columnShape [7,7]) :=
  dual (n:=14) [6,4,3,1] [7,7] [2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part653y77 : SomeSign (rowsShape [6,5,3]) (columnShape [7,7]) :=
  route_atom (n:=14) [6,5,3] [7,7] [2,2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part72211y76 : Both (rowsShape [7,2,2,1,1]) (columnShape [7,6]) :=
  dual (n:=13) [7,2,2,1,1] [7,6] [2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part432211y76

end
end KiwiLean.S0047.FiniteCore.Pieces.ThirtyThree
