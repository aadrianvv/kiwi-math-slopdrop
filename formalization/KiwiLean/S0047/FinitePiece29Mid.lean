import KiwiLean.S0047.FiniteDirectPieces

namespace KiwiLean.S0047.FiniteCore.Pieces.TwentyNine
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part33311y65 : SomeSign (rowsShape [3,3,3,1,1]) (columnShape [6,5]) :=
  route_atom (n:=11) [3,3,3,1,1] [6,5] [2,2,2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part33311y722 : SomeSign (rowsShape [3,3,3,1,1]) (columnShape [7,2,2]) :=
  route_atom (n:=11) [3,3,3,1,1] [7,2,2] [3,3,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part33311y74 : SomeSign (rowsShape [3,3,3,1,1]) (columnShape [7,4]) :=
  route_atom (n:=11) [3,3,3,1,1] [7,4] [2,2,2,2,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part33311y83 : SomeSign (rowsShape [3,3,3,1,1]) (columnShape [8,3]) :=
  route_atom (n:=11) [3,3,3,1,1] [8,3] [2,2,2,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3332y65 : SomeSign (rowsShape [3,3,3,2]) (columnShape [6,5]) :=
  route_atom (n:=11) [3,3,3,2] [6,5] [2,2,2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3332y83 : SomeSign (rowsShape [3,3,3,2]) (columnShape [8,3]) :=
  route_atom (n:=11) [3,3,3,2] [8,3] [2,2,2,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43211y65 : Both (rowsShape [4,3,2,1,1]) (columnShape [6,5]) :=
  dual (n:=11) [4,3,2,1,1] [6,5] [2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4322y65 : SomeSign (rowsShape [4,3,2,2]) (columnShape [6,5]) :=
  route_atom (n:=11) [4,3,2,2] [6,5] [2,2,2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4322y74 : SomeSign (rowsShape [4,3,2,2]) (columnShape [7,4]) :=
  route_atom (n:=11) [4,3,2,2] [7,4] [2,2,2,2,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4331y74 : Both (rowsShape [4,3,3,1]) (columnShape [7,4]) :=
  dual (n:=11) [4,3,3,1] [7,4] [2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43311y75 : Both (rowsShape [4,3,3,1,1]) (columnShape [7,5]) :=
  dual (n:=12) [4,3,3,1,1] [7,5] [2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part44211y66 : Both (rowsShape [4,4,2,1,1]) (columnShape [6,6]) :=
  dual (n:=12) [4,4,2,1,1] [6,6] [2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4422y66 : Both (rowsShape [4,4,2,2]) (columnShape [6,6]) :=
  dual (n:=12) [4,4,2,2] [6,6] [2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4422y75 : Both (rowsShape [4,4,2,2]) (columnShape [7,5]) :=
  dual (n:=12) [4,4,2,2] [7,5] [2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part443y74 : SomeSign (rowsShape [4,4,3]) (columnShape [7,4]) :=
  route_atom (n:=11) [4,4,3] [7,4] [2,2,2,2,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4431y66 : SomeSign (rowsShape [4,4,3,1]) (columnShape [6,6]) :=
  route_atom (n:=12) [4,4,3,1] [6,6] [2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5321y74 : Both (rowsShape [5,3,2,1]) (columnShape [7,4]) :=
  dual (n:=11) [5,3,2,1] [7,4] [2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5321y83 : Both (rowsShape [5,3,2,1]) (columnShape [8,3]) :=
  dual (n:=11) [5,3,2,1] [8,3] [2,2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part53211y66 : Both (rowsShape [5,3,2,1,1]) (columnShape [6,6]) :=
  dual (n:=12) [5,3,2,1,1] [6,6] [2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part533y74 : SomeSign (rowsShape [5,3,3]) (columnShape [7,4]) :=
  route_atom (n:=11) [5,3,3] [7,4] [2,2,2,2,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part533y83 : SomeSign (rowsShape [5,3,3]) (columnShape [8,3]) :=
  route_atom (n:=11) [5,3,3] [8,3] [2,2,2,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5331y75 : Both (rowsShape [5,3,3,1]) (columnShape [7,5]) :=
  dual (n:=12) [5,3,3,1] [7,5] [2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5331y84 : Both (rowsShape [5,3,3,1]) (columnShape [8,4]) :=
  dual (n:=12) [5,3,3,1] [8,4] [2,2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5421y75 : SomeSign (rowsShape [5,4,2,1]) (columnShape [7,5]) :=
  route_atom (n:=12) [5,4,2,1] [7,5] [2,2,2,2,2,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5421y84 : SomeSign (rowsShape [5,4,2,1]) (columnShape [8,4]) :=
  route_atom (n:=12) [5,4,2,1] [8,4] [2,2,2,2,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6311y65 : Both (rowsShape [6,3,1,1]) (columnShape [6,5]) :=
  dual (n:=11) [6,3,1,1] [6,5] [2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6311y74 : Both (rowsShape [6,3,1,1]) (columnShape [7,4]) :=
  dual (n:=11) [6,3,1,1] [7,4] [2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part33311y65

end
end KiwiLean.S0047.FiniteCore.Pieces.TwentyNine
