import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 37000

theorem part4332111y87 : Both (rowsShape [4,3,3,2,1,1,1]) (columnShape [8,7]) :=
  dual (n:=15) [4,3,3,2,1,1,1] [8,7] [2,2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4332111y96 : Both (rowsShape [4,3,3,2,1,1,1]) (columnShape [9,6]) :=
  dual (n:=15) [4,3,3,2,1,1,1] [9,6] [2,2,2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43332y87 : SomeSign (rowsShape [4,3,3,3,2]) (columnShape [8,7]) :=
  route_atom (n:=15) [4,3,3,3,2] [8,7] [2,2,2,2,2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43332y96 : SomeSign (rowsShape [4,3,3,3,2]) (columnShape [9,6]) :=
  route_atom (n:=15) [4,3,3,3,2] [9,6] [2,2,2,2,2,2,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part533211y96 : Both (rowsShape [5,3,3,2,1,1]) (columnShape [9,6]) :=
  dual (n:=15) [5,3,3,2,1,1] [9,6] [2,2,2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part533211ya5 : Both (rowsShape [5,3,3,2,1,1]) (columnShape [10,5]) :=
  dual (n:=15) [5,3,3,2,1,1] [10,5] [2,2,2,2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part53331y96 : Both (rowsShape [5,3,3,3,1]) (columnShape [9,6]) :=
  dual (n:=15) [5,3,3,3,1] [9,6] [2,2,2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part54222ya5 : SomeSign (rowsShape [5,4,2,2,2]) (columnShape [10,5]) :=
  route_atom (n:=15) [5,4,2,2,2] [10,5] [2,2,2,2,2,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part54321yf : SomeSign (rowsShape [5,4,3,2,1]) (columnShape [15]) :=
  single_column (by decide) (by decide) (by decide)

theorem part5532y7332 : Both (rowsShape [5,5,3,2]) (columnShape [7,3,3,2]) :=
  dual (n:=15) [5,5,3,2] [7,3,3,2] [4,4,3,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part633111y555 : Both (rowsShape [6,3,3,1,1,1]) (columnShape [5,5,5]) :=
  dual (n:=15) [6,3,3,1,1,1] [5,5,5] [3,3,3,3,3]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part633111yf : SomeSign (rowsShape [6,3,3,1,1,1]) (columnShape [15]) :=
  single_column (by decide) (by decide) (by decide)

theorem part65211y96 : SomeSign (rowsShape [6,5,2,1,1]) (columnShape [9,6]) :=
  route_atom (n:=15) [6,5,2,1,1] [9,6] [2,2,2,2,2,2,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part74211y87 : Both (rowsShape [7,4,2,1,1]) (columnShape [8,7]) :=
  dual (n:=15) [7,4,2,1,1] [8,7] [2,2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part74211y96 : Both (rowsShape [7,4,2,1,1]) (columnShape [9,6]) :=
  dual (n:=15) [7,4,2,1,1] [9,6] [2,2,2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part4332111y87

end
end KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven
