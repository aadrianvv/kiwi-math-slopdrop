import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 37000

theorem part333311y77 : SomeSign (rowsShape [3,3,3,3,1,1]) (columnShape [7,7]) :=
  route_atom (n:=14) [3,3,3,3,1,1] [7,7] [2,2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part433211y77 : Both (rowsShape [4,3,3,2,1,1]) (columnShape [7,7]) :=
  dual (n:=14) [4,3,3,2,1,1] [7,7] [2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part433211y86 : Both (rowsShape [4,3,3,2,1,1]) (columnShape [8,6]) :=
  dual (n:=14) [4,3,3,2,1,1] [8,6] [2,2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part433211y95 : Both (rowsShape [4,3,3,2,1,1]) (columnShape [9,5]) :=
  dual (n:=14) [4,3,3,2,1,1] [9,5] [2,2,2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43331y77 : SomeSign (rowsShape [4,3,3,3,1]) (columnShape [7,7]) :=
  route_atom (n:=14) [4,3,3,3,1] [7,7] [2,2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43331y86 : Both (rowsShape [4,3,3,3,1]) (columnShape [8,6]) :=
  dual (n:=14) [4,3,3,3,1] [8,6] [2,2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43331y95 : Both (rowsShape [4,3,3,3,1]) (columnShape [9,5]) :=
  dual (n:=14) [4,3,3,3,1] [9,5] [2,2,2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part443111y77 : Both (rowsShape [4,4,3,1,1,1]) (columnShape [7,7]) :=
  dual (n:=14) [4,4,3,1,1,1] [7,7] [2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4433y8222 : Both (rowsShape [4,4,3,3]) (columnShape [8,2,2,2]) :=
  dual (n:=14) [4,4,3,3] [8,2,2,2] [4,4,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part53222y77 : Both (rowsShape [5,3,2,2,2]) (columnShape [7,7]) :=
  dual (n:=14) [5,3,2,2,2] [7,7] [2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part53321y86 : Both (rowsShape [5,3,3,2,1]) (columnShape [8,6]) :=
  dual (n:=14) [5,3,3,2,1] [8,6] [2,2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5333y77 : SomeSign (rowsShape [5,3,3,3]) (columnShape [7,7]) :=
  route_atom (n:=14) [5,3,3,3] [7,7] [2,2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part54221y77 : SomeSign (rowsShape [5,4,2,2,1]) (columnShape [7,7]) :=
  route_atom (n:=14) [5,4,2,2,1] [7,7] [2,2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part54221y86 : SomeSign (rowsShape [5,4,2,2,1]) (columnShape [8,6]) :=
  route_atom (n:=14) [5,4,2,2,1] [8,6] [2,2,2,2,2,2,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part54221y95 : SomeSign (rowsShape [5,4,2,2,1]) (columnShape [9,5]) :=
  route_atom (n:=14) [5,4,2,2,1] [9,5] [2,2,2,2,2,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part55211y77 : Both (rowsShape [5,5,2,1,1]) (columnShape [7,7]) :=
  dual (n:=14) [5,5,2,1,1] [7,7] [2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5522ya4 : Both (rowsShape [5,5,2,2]) (columnShape [10,4]) :=
  dual (n:=14) [5,5,2,2] [10,4] [2,2,2,2,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5531y77 : Both (rowsShape [5,5,3,1]) (columnShape [7,7]) :=
  dual (n:=14) [5,5,3,1] [7,7] [2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part632111ye : SomeSign (rowsShape [6,3,2,1,1,1]) (columnShape [14]) :=
  single_column (by decide) (by decide) (by decide)

theorem part63221y77 : Both (rowsShape [6,3,2,2,1]) (columnShape [7,7]) :=
  dual (n:=14) [6,3,2,2,1] [7,7] [2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6332y77 : SomeSign (rowsShape [6,3,3,2]) (columnShape [7,7]) :=
  route_atom (n:=14) [6,3,3,2] [7,7] [2,2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6332ya4 : SomeSign (rowsShape [6,3,3,2]) (columnShape [10,4]) :=
  route_atom (n:=14) [6,3,3,2] [10,4] [2,2,2,2,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part73211y77 : Both (rowsShape [7,3,2,1,1]) (columnShape [7,7]) :=
  dual (n:=14) [7,3,2,1,1] [7,7] [2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part73211y86 : Both (rowsShape [7,3,2,1,1]) (columnShape [8,6]) :=
  dual (n:=14) [7,3,2,1,1] [8,6] [2,2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part73211y95 : Both (rowsShape [7,3,2,1,1]) (columnShape [9,5]) :=
  dual (n:=14) [7,3,2,1,1] [9,5] [2,2,2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part7331y77 : SomeSign (rowsShape [7,3,3,1]) (columnShape [7,7]) :=
  route_atom (n:=14) [7,3,3,1] [7,7] [2,2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part333311y77

end
end KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven
