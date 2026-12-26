import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Pieces.ThirtyFive
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part432211y85 : Both (rowsShape [4,3,2,2,1,1]) (columnShape [8,5]) :=
  dual (n:=13) [4,3,2,2,1,1] [8,5] [2,2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4322111y77 : SomeSign (rowsShape [4,3,2,2,1,1,1]) (columnShape [7,7]) :=
  route_atom (n:=14) [4,3,2,2,1,1,1] [7,7] [2,2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43322y77 : Both (rowsShape [4,3,3,2,2]) (columnShape [7,7]) :=
  dual (n:=14) [4,3,3,2,2] [7,7] [2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part43331y77 : SomeSign (rowsShape [4,3,3,3,1]) (columnShape [7,7]) :=
  route_atom (n:=14) [4,3,3,3,1] [7,7] [2,2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part44221y76 : SomeSign (rowsShape [4,4,2,2,1]) (columnShape [7,6]) :=
  route_atom (n:=13) [4,4,2,2,1] [7,6] [2,2,2,2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4432y52222 : Both (rowsShape [4,4,3,2]) (columnShape [5,2,2,2,2]) :=
  dual (n:=13) [4,4,3,2] [5,2,2,2,2] [5,5,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part4432yd : SomeSign (rowsShape [4,4,3,2]) (columnShape [13]) :=
  single_column (by decide) (by decide) (by decide)

theorem part532211y77 : Both (rowsShape [5,3,2,2,1,1]) (columnShape [7,7]) :=
  dual (n:=14) [5,3,2,2,1,1] [7,7] [2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part53311yd : SomeSign (rowsShape [5,3,3,1,1]) (columnShape [13]) :=
  single_column (by decide) (by decide) (by decide)

theorem part54221y77 : Both (rowsShape [5,4,2,2,1]) (columnShape [7,7]) :=
  dual (n:=14) [5,4,2,2,1] [7,7] [2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part54221y95 : Both (rowsShape [5,4,2,2,1]) (columnShape [9,5]) :=
  dual (n:=14) [5,4,2,2,1] [9,5] [2,2,2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part54221ye : SomeSign (rowsShape [5,4,2,2,1]) (columnShape [14]) :=
  single_column (by decide) (by decide) (by decide)

theorem part5521y76 : Both (rowsShape [5,5,2,1]) (columnShape [7,6]) :=
  dual (n:=13) [5,5,2,1] [7,6] [2,2,2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5522y77 : Both (rowsShape [5,5,2,2]) (columnShape [7,7]) :=
  dual (n:=14) [5,5,2,2] [7,7] [2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part622111y922 : SomeSign (rowsShape [6,2,2,1,1,1]) (columnShape [9,2,2]) :=
  route_atom (n:=13) [6,2,2,1,1,1] [9,2,2] [3,3,1,1,1,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part622211y77 : Both (rowsShape [6,2,2,2,1,1]) (columnShape [7,7]) :=
  dual (n:=14) [6,2,2,2,1,1] [7,7] [2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part632111y77 : Both (rowsShape [6,3,2,1,1,1]) (columnShape [7,7]) :=
  dual (n:=14) [6,3,2,1,1,1] [7,7] [2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part632111y95 : Both (rowsShape [6,3,2,1,1,1]) (columnShape [9,5]) :=
  dual (n:=14) [6,3,2,1,1,1] [9,5] [2,2,2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part632111ye : SomeSign (rowsShape [6,3,2,1,1,1]) (columnShape [14]) :=
  single_column (by decide) (by decide) (by decide)

theorem part63221y77 : Both (rowsShape [6,3,2,2,1]) (columnShape [7,7]) :=
  dual (n:=14) [6,3,2,2,1] [7,7] [2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6422y77 : SomeSign (rowsShape [6,4,2,2]) (columnShape [7,7]) :=
  route_atom (n:=14) [6,4,2,2] [7,7] [2,2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part65111y77 : SomeSign (rowsShape [6,5,1,1,1]) (columnShape [7,7]) :=
  route_atom (n:=14) [6,5,1,1,1] [7,7] [2,2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part72211y85 : Both (rowsShape [7,2,2,1,1]) (columnShape [8,5]) :=
  dual (n:=13) [7,2,2,1,1] [8,5] [2,2,2,2,2,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part72211y94 : Both (rowsShape [7,2,2,1,1]) (columnShape [9,4]) :=
  dual (n:=13) [7,2,2,1,1] [9,4] [2,2,2,2,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part7331y77 : SomeSign (rowsShape [7,3,3,1]) (columnShape [7,7]) :=
  route_atom (n:=14) [7,3,3,1] [7,7] [2,2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part432211y85

end
end KiwiLean.S0047.FiniteCore.Pieces.ThirtyFive
