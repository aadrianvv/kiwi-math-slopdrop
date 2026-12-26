import KiwiLean.S0047.FiniteDirectPieces

namespace KiwiLean.S0047.FiniteCore.Pieces.ThirtyOne
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part3332y74 : SomeSign (rowsShape [3,3,3,2]) (columnShape [7,4]) :=
  route_atom (n:=11) [3,3,3,2] [7,4] [2,2,2,2,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part33321y66 : SomeSign (rowsShape [3,3,3,2,1]) (columnShape [6,6]) :=
  route_atom (n:=12) [3,3,3,2,1] [6,6] [2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part33321y75 : SomeSign (rowsShape [3,3,3,2,1]) (columnShape [7,5]) :=
  route_atom (n:=12) [3,3,3,2,1] [7,5] [2,2,2,2,2,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part33321y84 : SomeSign (rowsShape [3,3,3,2,1]) (columnShape [8,4]) :=
  route_atom (n:=12) [3,3,3,2,1] [8,4] [2,2,2,2,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43211y65 : Both (rowsShape [4,3,2,1,1]) (columnShape [6,5]) :=
  dual (n:=11) [4,3,2,1,1] [6,5] [2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43211y92 : Both (rowsShape [4,3,2,1,1]) (columnShape [9,2]) :=
  dual (n:=11) [4,3,2,1,1] [9,2] [2,2,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part432111y66 : Both (rowsShape [4,3,2,1,1,1]) (columnShape [6,6]) :=
  dual (n:=12) [4,3,2,1,1,1] [6,6] [2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part432111y75 : Both (rowsShape [4,3,2,1,1,1]) (columnShape [7,5]) :=
  dual (n:=12) [4,3,2,1,1,1] [7,5] [2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part432111y93 : Both (rowsShape [4,3,2,1,1,1]) (columnShape [9,3]) :=
  dual (n:=12) [4,3,2,1,1,1] [9,3] [2,2,2,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4322y65 : SomeSign (rowsShape [4,3,2,2]) (columnShape [6,5]) :=
  route_atom (n:=11) [4,3,2,2] [6,5] [2,2,2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4322y74 : SomeSign (rowsShape [4,3,2,2]) (columnShape [7,4]) :=
  route_atom (n:=11) [4,3,2,2] [7,4] [2,2,2,2,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4322y83 : Both (rowsShape [4,3,2,2]) (columnShape [8,3]) :=
  dual (n:=11) [4,3,2,2] [8,3] [2,2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4322y92 : SomeSign (rowsShape [4,3,2,2]) (columnShape [9,2]) :=
  route_atom (n:=11) [4,3,2,2] [9,2] [2,2,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43221y66 : SomeSign (rowsShape [4,3,2,2,1]) (columnShape [6,6]) :=
  route_atom (n:=12) [4,3,2,2,1] [6,6] [2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43221y75 : SomeSign (rowsShape [4,3,2,2,1]) (columnShape [7,5]) :=
  route_atom (n:=12) [4,3,2,2,1] [7,5] [2,2,2,2,2,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4331y92 : Both (rowsShape [4,3,3,1]) (columnShape [9,2]) :=
  dual (n:=11) [4,3,3,1] [9,2] [2,2,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4331yb : SomeSign (rowsShape [4,3,3,1]) (columnShape [11]) :=
  route_atom (n:=11) [4,3,3,1] [11] [1,1,1,1,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4421y65 : Both (rowsShape [4,4,2,1]) (columnShape [6,5]) :=
  dual (n:=11) [4,4,2,1] [6,5] [2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4421y92 : SomeSign (rowsShape [4,4,2,1]) (columnShape [9,2]) :=
  route_atom (n:=11) [4,4,2,1] [9,2] [2,2,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part44211y66 : SomeSign (rowsShape [4,4,2,1,1]) (columnShape [6,6]) :=
  route_atom (n:=12) [4,4,2,1,1] [6,6] [2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part44211y75 : SomeSign (rowsShape [4,4,2,1,1]) (columnShape [7,5]) :=
  route_atom (n:=12) [4,4,2,1,1] [7,5] [2,2,2,2,2,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4422y66 : Both (rowsShape [4,4,2,2]) (columnShape [6,6]) :=
  dual (n:=12) [4,4,2,2] [6,6] [2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4422y75 : Both (rowsShape [4,4,2,2]) (columnShape [7,5]) :=
  dual (n:=12) [4,4,2,2] [7,5] [2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4422y93 : Both (rowsShape [4,4,2,2]) (columnShape [9,3]) :=
  dual (n:=12) [4,4,2,2] [9,3] [2,2,2,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part52211y92 : SomeSign (rowsShape [5,2,2,1,1]) (columnShape [9,2]) :=
  route_atom (n:=11) [5,2,2,1,1] [9,2] [2,2,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part53111y74 : Both (rowsShape [5,3,1,1,1]) (columnShape [7,4]) :=
  dual (n:=11) [5,3,1,1,1] [7,4] [2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part53111y92 : SomeSign (rowsShape [5,3,1,1,1]) (columnShape [9,2]) :=
  route_atom (n:=11) [5,3,1,1,1] [9,2] [2,2,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5321y83 : Both (rowsShape [5,3,2,1]) (columnShape [8,3]) :=
  dual (n:=11) [5,3,2,1] [8,3] [2,2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5321y92 : Both (rowsShape [5,3,2,1]) (columnShape [9,2]) :=
  dual (n:=11) [5,3,2,1] [9,2] [2,2,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part53211y75 : Both (rowsShape [5,3,2,1,1]) (columnShape [7,5]) :=
  dual (n:=12) [5,3,2,1,1] [7,5] [2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part53211y84 : Both (rowsShape [5,3,2,1,1]) (columnShape [8,4]) :=
  dual (n:=12) [5,3,2,1,1] [8,4] [2,2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5331y66 : Both (rowsShape [5,3,3,1]) (columnShape [6,6]) :=
  dual (n:=12) [5,3,3,1] [6,6] [2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5331y75 : Both (rowsShape [5,3,3,1]) (columnShape [7,5]) :=
  dual (n:=12) [5,3,3,1] [7,5] [2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5331y84 : Both (rowsShape [5,3,3,1]) (columnShape [8,4]) :=
  dual (n:=12) [5,3,3,1] [8,4] [2,2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part542y74 : Both (rowsShape [5,4,2]) (columnShape [7,4]) :=
  dual (n:=11) [5,4,2] [7,4] [2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part552y75 : SomeSign (rowsShape [5,5,2]) (columnShape [7,5]) :=
  route_atom (n:=12) [5,5,2] [7,5] [2,2,2,2,2,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6311y443 : Both (rowsShape [6,3,1,1]) (columnShape [4,4,3]) :=
  dual (n:=11) [6,3,1,1] [4,4,3] [3,3,3,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6311y533 : Both (rowsShape [6,3,1,1]) (columnShape [5,3,3]) :=
  dual (n:=11) [6,3,1,1] [5,3,3] [3,3,3,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6311y65 : Both (rowsShape [6,3,1,1]) (columnShape [6,5]) :=
  dual (n:=11) [6,3,1,1] [6,5] [2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6311y74 : Both (rowsShape [6,3,1,1]) (columnShape [7,4]) :=
  dual (n:=11) [6,3,1,1] [7,4] [2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6311y83 : SomeSign (rowsShape [6,3,1,1]) (columnShape [8,3]) :=
  route_atom (n:=11) [6,3,1,1] [8,3] [2,2,2,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part63111y66 : Both (rowsShape [6,3,1,1,1]) (columnShape [6,6]) :=
  dual (n:=12) [6,3,1,1,1] [6,6] [2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part63111y75 : Both (rowsShape [6,3,1,1,1]) (columnShape [7,5]) :=
  dual (n:=12) [6,3,1,1,1] [7,5] [2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part3332y74

end
end KiwiLean.S0047.FiniteCore.Pieces.ThirtyOne
