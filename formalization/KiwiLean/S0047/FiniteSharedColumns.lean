import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Pieces.Shared
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part4443yf : SomeSign (rowsShape [4,4,4,3]) (columnShape [15]) :=
  single_column (by decide) (by decide) (by decide)

theorem part4444y10 : SomeSign (rowsShape [4,4,4,4]) (columnShape [16]) :=
  single_column (by decide) (by decide) (by decide)

theorem part54431y11 : SomeSign (rowsShape [5,4,4,3,1]) (columnShape [17]) :=
  single_column (by decide) (by decide) (by decide)

theorem part54441y12 : SomeSign (rowsShape [5,4,4,4,1]) (columnShape [18]) :=
  single_column (by decide) (by decide) (by decide)

theorem part55432y13 : SomeSign (rowsShape [5,5,4,3,2]) (columnShape [19]) :=
  single_column (by decide) (by decide) (by decide)

theorem part55442y14 : SomeSign (rowsShape [5,5,4,4,2]) (columnShape [20]) :=
  single_column (by decide) (by decide) (by decide)

theorem part644311y13 : SomeSign (rowsShape [6,4,4,3,1,1]) (columnShape [19]) :=
  single_column (by decide) (by decide) (by decide)

theorem part644411y14 : SomeSign (rowsShape [6,4,4,4,1,1]) (columnShape [20]) :=
  single_column (by decide) (by decide) (by decide)

theorem part654321y15 : SomeSign (rowsShape [6,5,4,3,2,1]) (columnShape [21]) :=
  single_column (by decide) (by decide) (by decide)

theorem part654421y16 : SomeSign (rowsShape [6,5,4,4,2,1]) (columnShape [22]) :=
  single_column (by decide) (by decide) (by decide)

theorem part655431y18 : SomeSign (rowsShape [6,5,5,4,3,1]) (columnShape [24]) :=
  single_column (by decide) (by decide) (by decide)

theorem part7544211y18 : SomeSign (rowsShape [7,5,4,4,2,1,1]) (columnShape [24]) :=
  single_column (by decide) (by decide) (by decide)

#print axioms part7544211y18

end
end KiwiLean.S0047.FiniteCore.Pieces.Shared
