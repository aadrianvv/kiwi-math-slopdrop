import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Pieces.ThirtyFive
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part4332111y87 : Both (rowsShape [4,3,3,2,1,1,1]) (columnShape [8,7]) :=
  dual (n:=15) [4,3,3,2,1,1,1] [8,7] [2,2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5332111y88 : Both (rowsShape [5,3,3,2,1,1,1]) (columnShape [8,8]) :=
  dual (n:=16) [5,3,3,2,1,1,1] [8,8] [2,2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part55222y10 : SomeSign (rowsShape [5,5,2,2,2]) (columnShape [16]) :=
  single_column (by decide) (by decide) (by decide)

theorem part633111yf : SomeSign (rowsShape [6,3,3,1,1,1]) (columnShape [15]) :=
  single_column (by decide) (by decide) (by decide)

theorem part63331y88 : SomeSign (rowsShape [6,3,3,3,1]) (columnShape [8,8]) :=
  route_atom (n:=16) [6,3,3,3,1] [8,8] [2,2,2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part642211y10 : SomeSign (rowsShape [6,4,2,2,1,1]) (columnShape [16]) :=
  single_column (by decide) (by decide) (by decide)

theorem part643211y11 : SomeSign (rowsShape [6,4,3,2,1,1]) (columnShape [17]) :=
  single_column (by decide) (by decide) (by decide)

theorem part652221y12 : SomeSign (rowsShape [6,5,2,2,2,1]) (columnShape [18]) :=
  single_column (by decide) (by decide) (by decide)

theorem part74211y87 : SomeSign (rowsShape [7,4,2,1,1]) (columnShape [8,7]) :=
  route_atom (n:=15) [7,4,2,1,1] [8,7] [2,2,2,2,2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part4332111y87

end
end KiwiLean.S0047.FiniteCore.Pieces.ThirtyFive
