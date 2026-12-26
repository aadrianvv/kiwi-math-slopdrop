import KiwiLean.S0047.FiniteDirectPieces

namespace KiwiLean.S0047.FiniteCore.Pieces.ThirtyThree
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part33221y74 : Both (rowsShape [3,3,2,2,1]) (columnShape [7,4]) :=
  dual (n:=11) [3,3,2,2,1] [7,4] [2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3332y74 : SomeSign (rowsShape [3,3,3,2]) (columnShape [7,4]) :=
  route_atom (n:=11) [3,3,3,2] [7,4] [2,2,2,2,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part33321y75 : Both (rowsShape [3,3,3,2,1]) (columnShape [7,5]) :=
  dual (n:=12) [3,3,3,2,1] [7,5] [2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part42221y74 : SomeSign (rowsShape [4,2,2,2,1]) (columnShape [7,4]) :=
  route_atom (n:=11) [4,2,2,2,1] [7,4] [2,2,2,2,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part422211y75 : SomeSign (rowsShape [4,2,2,2,1,1]) (columnShape [7,5]) :=
  route_atom (n:=12) [4,2,2,2,1,1] [7,5] [2,2,2,2,2,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43221y552 : Both (rowsShape [4,3,2,2,1]) (columnShape [5,5,2]) :=
  dual (n:=12) [4,3,2,2,1] [5,5,2] [3,3,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43221y66 : Both (rowsShape [4,3,2,2,1]) (columnShape [6,6]) :=
  dual (n:=12) [4,3,2,2,1] [6,6] [2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43221y75 : SomeSign (rowsShape [4,3,2,2,1]) (columnShape [7,5]) :=
  route_atom (n:=12) [4,3,2,2,1] [7,5] [2,2,2,2,2,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4331yb : SomeSign (rowsShape [4,3,3,1]) (columnShape [11]) :=
  route_atom (n:=11) [4,3,3,1] [11] [1,1,1,1,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4332y75 : SomeSign (rowsShape [4,3,3,2]) (columnShape [7,5]) :=
  route_atom (n:=12) [4,3,3,2] [7,5] [2,2,2,2,2,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part44211y75 : Both (rowsShape [4,4,2,1,1]) (columnShape [7,5]) :=
  dual (n:=12) [4,4,2,1,1] [7,5] [2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4422y66 : Both (rowsShape [4,4,2,2]) (columnShape [6,6]) :=
  dual (n:=12) [4,4,2,2] [6,6] [2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4422y75 : Both (rowsShape [4,4,2,2]) (columnShape [7,5]) :=
  dual (n:=12) [4,4,2,2] [7,5] [2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part52211y92 : Both (rowsShape [5,2,2,1,1]) (columnShape [9,2]) :=
  dual (n:=11) [5,2,2,1,1] [9,2] [2,2,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part533y74 : SomeSign (rowsShape [5,3,3]) (columnShape [7,4]) :=
  route_atom (n:=11) [5,3,3] [7,4] [2,2,2,2,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5331y75 : SomeSign (rowsShape [5,3,3,1]) (columnShape [7,5]) :=
  route_atom (n:=12) [5,3,3,1] [7,5] [2,2,2,2,2,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part542y65 : Both (rowsShape [5,4,2]) (columnShape [6,5]) :=
  dual (n:=11) [5,4,2] [6,5] [2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part542y74 : Both (rowsShape [5,4,2]) (columnShape [7,4]) :=
  dual (n:=11) [5,4,2] [7,4] [2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part543y75 : Both (rowsShape [5,4,3]) (columnShape [7,5]) :=
  dual (n:=12) [5,4,3] [7,5] [2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6221y74 : Both (rowsShape [6,2,2,1]) (columnShape [7,4]) :=
  dual (n:=11) [6,2,2,1] [7,4] [2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6311y74 : Both (rowsShape [6,3,1,1]) (columnShape [7,4]) :=
  dual (n:=11) [6,3,1,1] [7,4] [2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part632y65 : SomeSign (rowsShape [6,3,2]) (columnShape [6,5]) :=
  route_atom (n:=11) [6,3,2] [6,5] [2,2,2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part7221y66 : SomeSign (rowsShape [7,2,2,1]) (columnShape [6,6]) :=
  route_atom (n:=12) [7,2,2,1] [6,6] [2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part7221y75 : SomeSign (rowsShape [7,2,2,1]) (columnShape [7,5]) :=
  route_atom (n:=12) [7,2,2,1] [7,5] [2,2,2,2,2,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part33221y74

end
end KiwiLean.S0047.FiniteCore.Pieces.ThirtyThree
