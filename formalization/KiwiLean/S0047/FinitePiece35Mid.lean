import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Pieces.ThirtyFive
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part33221y722 : Both (rowsShape [3,3,2,2,1]) (columnShape [7,2,2]) :=
  dual (n:=11) [3,3,2,2,1] [7,2,2] [3,3,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part33221y74 : Both (rowsShape [3,3,2,2,1]) (columnShape [7,4]) :=
  dual (n:=11) [3,3,2,2,1] [7,4] [2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part33321y75 : Both (rowsShape [3,3,3,2,1]) (columnShape [7,5]) :=
  dual (n:=12) [3,3,3,2,1] [7,5] [2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part33321y84 : Both (rowsShape [3,3,3,2,1]) (columnShape [8,4]) :=
  dual (n:=12) [3,3,3,2,1] [8,4] [2,2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part422211y75 : SomeSign (rowsShape [4,2,2,2,1,1]) (columnShape [7,5]) :=
  route_atom (n:=12) [4,2,2,2,1,1] [7,5] [2,2,2,2,2,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4322y92 : SomeSign (rowsShape [4,3,2,2]) (columnShape [9,2]) :=
  route_atom (n:=11) [4,3,2,2] [9,2] [2,2,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43221y552 : Both (rowsShape [4,3,2,2,1]) (columnShape [5,5,2]) :=
  dual (n:=12) [4,3,2,2,1] [5,5,2] [3,3,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43221y84 : Both (rowsShape [4,3,2,2,1]) (columnShape [8,4]) :=
  dual (n:=12) [4,3,2,2,1] [8,4] [2,2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4331yb : SomeSign (rowsShape [4,3,3,1]) (columnShape [11]) :=
  single_column (by decide) (by decide) (by decide)

theorem part43311y222222 : Both (rowsShape [4,3,3,1,1]) (columnShape [2,2,2,2,2,2]) :=
  dual (n:=12) [4,3,3,1,1] [2,2,2,2,2,2] [6,6]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4421y92 : Both (rowsShape [4,4,2,1]) (columnShape [9,2]) :=
  dual (n:=11) [4,4,2,1] [9,2] [2,2,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part44211y75 : SomeSign (rowsShape [4,4,2,1,1]) (columnShape [7,5]) :=
  route_atom (n:=12) [4,4,2,1,1] [7,5] [2,2,2,2,2,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4422y222222 : Both (rowsShape [4,4,2,2]) (columnShape [2,2,2,2,2,2]) :=
  dual (n:=12) [4,4,2,2] [2,2,2,2,2,2] [6,6]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4422y42222 : Both (rowsShape [4,4,2,2]) (columnShape [4,2,2,2,2]) :=
  dual (n:=12) [4,4,2,2] [4,2,2,2,2] [5,5,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4422yc : SomeSign (rowsShape [4,4,2,2]) (columnShape [12]) :=
  single_column (by decide) (by decide) (by decide)

theorem part52211y92 : Both (rowsShape [5,2,2,1,1]) (columnShape [9,2]) :=
  dual (n:=11) [5,2,2,1,1] [9,2] [2,2,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part53111y92 : Both (rowsShape [5,3,1,1,1]) (columnShape [9,2]) :=
  dual (n:=11) [5,3,1,1,1] [9,2] [2,2,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5321y92 : Both (rowsShape [5,3,2,1]) (columnShape [9,2]) :=
  dual (n:=11) [5,3,2,1] [9,2] [2,2,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part53211y84 : SomeSign (rowsShape [5,3,2,1,1]) (columnShape [8,4]) :=
  route_atom (n:=12) [5,3,2,1,1] [8,4] [2,2,2,2,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part53211yc : SomeSign (rowsShape [5,3,2,1,1]) (columnShape [12]) :=
  single_column (by decide) (by decide) (by decide)

theorem part5331y222222 : Both (rowsShape [5,3,3,1]) (columnShape [2,2,2,2,2,2]) :=
  dual (n:=12) [5,3,3,1] [2,2,2,2,2,2] [6,6]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5331y75 : Both (rowsShape [5,3,3,1]) (columnShape [7,5]) :=
  dual (n:=12) [5,3,3,1] [7,5] [2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5411y722 : Both (rowsShape [5,4,1,1]) (columnShape [7,2,2]) :=
  dual (n:=11) [5,4,1,1] [7,2,2] [3,3,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part542y74 : Both (rowsShape [5,4,2]) (columnShape [7,4]) :=
  dual (n:=11) [5,4,2] [7,4] [2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6221y65 : Both (rowsShape [6,2,2,1]) (columnShape [6,5]) :=
  dual (n:=11) [6,2,2,1] [6,5] [2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6221y74 : Both (rowsShape [6,2,2,1]) (columnShape [7,4]) :=
  dual (n:=11) [6,2,2,1] [7,4] [2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6222y75 : SomeSign (rowsShape [6,2,2,2]) (columnShape [7,5]) :=
  route_atom (n:=12) [6,2,2,2] [7,5] [2,2,2,2,2,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6311y5222 : Both (rowsShape [6,3,1,1]) (columnShape [5,2,2,2]) :=
  dual (n:=11) [6,3,1,1] [5,2,2,2] [4,4,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6311y722 : Both (rowsShape [6,3,1,1]) (columnShape [7,2,2]) :=
  dual (n:=11) [6,3,1,1] [7,2,2] [3,3,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part72111y75 : SomeSign (rowsShape [7,2,1,1,1]) (columnShape [7,5]) :=
  route_atom (n:=12) [7,2,1,1,1] [7,5] [2,2,2,2,2,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part72111y93 : SomeSign (rowsShape [7,2,1,1,1]) (columnShape [9,3]) :=
  route_atom (n:=12) [7,2,1,1,1] [9,3] [2,2,2,1,1,1,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part33221y722

end
end KiwiLean.S0047.FiniteCore.Pieces.ThirtyFive
