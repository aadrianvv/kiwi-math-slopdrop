import KiwiLean.S0047.FiniteDirectPieces

namespace KiwiLean.S0047.FiniteCore.Pieces.TwentyNine
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part53311y76 : Both (rowsShape [5,3,3,1,1]) (columnShape [7,6]) :=
  dual (n:=13) [5,3,3,1,1] [7,6] [2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part54311y95 : Both (rowsShape [5,4,3,1,1]) (columnShape [9,5]) :=
  dual (n:=14) [5,4,3,1,1] [9,5] [2,2,2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5441y77 : SomeSign (rowsShape [5,4,4,1]) (columnShape [7,7]) :=
  route_atom (n:=14) [5,4,4,1] [7,7] [2,2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part653y77 : SomeSign (rowsShape [6,5,3]) (columnShape [7,7]) :=
  route_atom (n:=14) [6,5,3] [7,7] [2,2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part73211y77 : Both (rowsShape [7,3,2,1,1]) (columnShape [7,7]) :=
  dual (n:=14) [7,3,2,1,1] [7,7] [2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part53311y76

end
end KiwiLean.S0047.FiniteCore.Pieces.TwentyNine
