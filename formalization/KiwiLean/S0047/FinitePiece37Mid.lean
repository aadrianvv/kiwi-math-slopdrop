import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 37000

theorem part33311y74 : SomeSign (rowsShape [3,3,3,1,1]) (columnShape [7,4]) :=
  route_atom (n:=11) [3,3,3,1,1] [7,4] [2,2,2,2,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part333111y66 : SomeSign (rowsShape [3,3,3,1,1,1]) (columnShape [6,6]) :=
  route_atom (n:=12) [3,3,3,1,1,1] [6,6] [2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3332y65 : SomeSign (rowsShape [3,3,3,2]) (columnShape [6,5]) :=
  route_atom (n:=11) [3,3,3,2] [6,5] [2,2,2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part3332y74 : SomeSign (rowsShape [3,3,3,2]) (columnShape [7,4]) :=
  route_atom (n:=11) [3,3,3,2] [7,4] [2,2,2,2,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part33321y444 : Both (rowsShape [3,3,3,2,1]) (columnShape [4,4,4]) :=
  dual (n:=12) [3,3,3,2,1] [4,4,4] [3,3,3,3]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part33321y66 : SomeSign (rowsShape [3,3,3,2,1]) (columnShape [6,6]) :=
  route_atom (n:=12) [3,3,3,2,1] [6,6] [2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part33321y75 : Both (rowsShape [3,3,3,2,1]) (columnShape [7,5]) :=
  dual (n:=12) [3,3,3,2,1] [7,5] [2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part33321y84 : Both (rowsShape [3,3,3,2,1]) (columnShape [8,4]) :=
  dual (n:=12) [3,3,3,2,1] [8,4] [2,2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part42221y74 : Both (rowsShape [4,2,2,2,1]) (columnShape [7,4]) :=
  dual (n:=11) [4,2,2,2,1] [7,4] [2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part422211y75 : SomeSign (rowsShape [4,2,2,2,1,1]) (columnShape [7,5]) :=
  route_atom (n:=12) [4,2,2,2,1,1] [7,5] [2,2,2,2,2,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43211y74 : Both (rowsShape [4,3,2,1,1]) (columnShape [7,4]) :=
  dual (n:=11) [4,3,2,1,1] [7,4] [2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43211y83 : Both (rowsShape [4,3,2,1,1]) (columnShape [8,3]) :=
  dual (n:=11) [4,3,2,1,1] [8,3] [2,2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43211y92 : Both (rowsShape [4,3,2,1,1]) (columnShape [9,2]) :=
  dual (n:=11) [4,3,2,1,1] [9,2] [2,2,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4331y551 : Both (rowsShape [4,3,3,1]) (columnShape [5,5,1]) :=
  dual (n:=11) [4,3,3,1] [5,5,1] [3,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4331y65 : Both (rowsShape [4,3,3,1]) (columnShape [6,5]) :=
  dual (n:=11) [4,3,3,1] [6,5] [2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4331y74 : Both (rowsShape [4,3,3,1]) (columnShape [7,4]) :=
  dual (n:=11) [4,3,3,1] [7,4] [2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4331y83 : Both (rowsShape [4,3,3,1]) (columnShape [8,3]) :=
  dual (n:=11) [4,3,3,1] [8,3] [2,2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4331y92 : Both (rowsShape [4,3,3,1]) (columnShape [9,2]) :=
  dual (n:=11) [4,3,3,1] [9,2] [2,2,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4331yb : SomeSign (rowsShape [4,3,3,1]) (columnShape [11]) :=
  single_column (by decide) (by decide) (by decide)

theorem part43311y444 : SomeSign (rowsShape [4,3,3,1,1]) (columnShape [4,4,4]) :=
  route_atom (n:=12) [4,3,3,1,1] [4,4,4] [3,3,3,3] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43311y75 : SomeSign (rowsShape [4,3,3,1,1]) (columnShape [7,5]) :=
  route_atom (n:=12) [4,3,3,1,1] [7,5] [2,2,2,2,2,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43311y84 : SomeSign (rowsShape [4,3,3,1,1]) (columnShape [8,4]) :=
  route_atom (n:=12) [4,3,3,1,1] [8,4] [2,2,2,2,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43311y93 : Both (rowsShape [4,3,3,1,1]) (columnShape [9,3]) :=
  dual (n:=12) [4,3,3,1,1] [9,3] [2,2,2,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4422y444 : Both (rowsShape [4,4,2,2]) (columnShape [4,4,4]) :=
  dual (n:=12) [4,4,2,2] [4,4,4] [3,3,3,3]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4422yc : SomeSign (rowsShape [4,4,2,2]) (columnShape [12]) :=
  single_column (by decide) (by decide) (by decide)

theorem part443y74 : SomeSign (rowsShape [4,4,3]) (columnShape [7,4]) :=
  route_atom (n:=11) [4,4,3] [7,4] [2,2,2,2,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part53111y83 : Both (rowsShape [5,3,1,1,1]) (columnShape [8,3]) :=
  dual (n:=11) [5,3,1,1,1] [8,3] [2,2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part53111y92 : Both (rowsShape [5,3,1,1,1]) (columnShape [9,2]) :=
  dual (n:=11) [5,3,1,1,1] [9,2] [2,2,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5321y65 : Both (rowsShape [5,3,2,1]) (columnShape [6,5]) :=
  dual (n:=11) [5,3,2,1] [6,5] [2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5321y83 : Both (rowsShape [5,3,2,1]) (columnShape [8,3]) :=
  dual (n:=11) [5,3,2,1] [8,3] [2,2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5321y92 : Both (rowsShape [5,3,2,1]) (columnShape [9,2]) :=
  dual (n:=11) [5,3,2,1] [9,2] [2,2,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part53211yc : SomeSign (rowsShape [5,3,2,1,1]) (columnShape [12]) :=
  single_column (by decide) (by decide) (by decide)

theorem part533y65 : SomeSign (rowsShape [5,3,3]) (columnShape [6,5]) :=
  route_atom (n:=11) [5,3,3] [6,5] [2,2,2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part533y74 : SomeSign (rowsShape [5,3,3]) (columnShape [7,4]) :=
  route_atom (n:=11) [5,3,3] [7,4] [2,2,2,2,1,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5331y66 : Both (rowsShape [5,3,3,1]) (columnShape [6,6]) :=
  dual (n:=12) [5,3,3,1] [6,6] [2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5331y75 : SomeSign (rowsShape [5,3,3,1]) (columnShape [7,5]) :=
  route_atom (n:=12) [5,3,3,1] [7,5] [2,2,2,2,2,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5331y93 : Both (rowsShape [5,3,3,1]) (columnShape [9,3]) :=
  dual (n:=12) [5,3,3,1] [9,3] [2,2,2,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part542y551 : Both (rowsShape [5,4,2]) (columnShape [5,5,1]) :=
  dual (n:=11) [5,4,2] [5,5,1] [3,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part542y65 : Both (rowsShape [5,4,2]) (columnShape [6,5]) :=
  dual (n:=11) [5,4,2] [6,5] [2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part542y74 : Both (rowsShape [5,4,2]) (columnShape [7,4]) :=
  dual (n:=11) [5,4,2] [7,4] [2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part542y83 : SomeSign (rowsShape [5,4,2]) (columnShape [8,3]) :=
  route_atom (n:=11) [5,4,2] [8,3] [2,2,2,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5421ya2 : Both (rowsShape [5,4,2,1]) (columnShape [10,2]) :=
  dual (n:=12) [5,4,2,1] [10,2] [2,2,1,1,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part543y444 : Both (rowsShape [5,4,3]) (columnShape [4,4,4]) :=
  dual (n:=12) [5,4,3] [4,4,4] [3,3,3,3]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part543y75 : Both (rowsShape [5,4,3]) (columnShape [7,5]) :=
  dual (n:=12) [5,4,3] [7,5] [2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part543y84 : Both (rowsShape [5,4,3]) (columnShape [8,4]) :=
  dual (n:=12) [5,4,3] [8,4] [2,2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part552y552 : Both (rowsShape [5,5,2]) (columnShape [5,5,2]) :=
  dual (n:=12) [5,5,2] [5,5,2] [3,3,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part552y75 : SomeSign (rowsShape [5,5,2]) (columnShape [7,5]) :=
  route_atom (n:=12) [5,5,2] [7,5] [2,2,2,2,2,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part62111y74 : Both (rowsShape [6,2,1,1,1]) (columnShape [7,4]) :=
  dual (n:=11) [6,2,1,1,1] [7,4] [2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6221y74 : SomeSign (rowsShape [6,2,2,1]) (columnShape [7,4]) :=
  route_atom (n:=11) [6,2,2,1] [7,4] [2,2,2,2,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6311y65 : Both (rowsShape [6,3,1,1]) (columnShape [6,5]) :=
  dual (n:=11) [6,3,1,1] [6,5] [2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6311y74 : Both (rowsShape [6,3,1,1]) (columnShape [7,4]) :=
  dual (n:=11) [6,3,1,1] [7,4] [2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part63111y75 : Both (rowsShape [6,3,1,1,1]) (columnShape [7,5]) :=
  dual (n:=12) [6,3,1,1,1] [7,5] [2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part63111y84 : Both (rowsShape [6,3,1,1,1]) (columnShape [8,4]) :=
  dual (n:=12) [6,3,1,1,1] [8,4] [2,2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part632y542 : Both (rowsShape [6,3,2]) (columnShape [5,4,2]) :=
  dual (n:=11) [6,3,2] [5,4,2] [3,3,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part632y65 : SomeSign (rowsShape [6,3,2]) (columnShape [6,5]) :=
  route_atom (n:=11) [6,3,2] [6,5] [2,2,2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part632y722 : Both (rowsShape [6,3,2]) (columnShape [7,2,2]) :=
  dual (n:=11) [6,3,2] [7,2,2] [3,3,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6321y75 : Both (rowsShape [6,3,2,1]) (columnShape [7,5]) :=
  dual (n:=12) [6,3,2,1] [7,5] [2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part33311y74

end
end KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven
