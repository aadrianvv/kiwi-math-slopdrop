import KiwiLean.S0047.FinitePieceSingleColumn

namespace KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 37000

theorem part44332y88 : SomeSign (rowsShape [4,4,3,3,2]) (columnShape [8,8]) :=
  route_atom (n:=16) [4,4,3,3,2] [8,8] [2,2,2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5332111y88 : Both (rowsShape [5,3,3,2,1,1,1]) (columnShape [8,8]) :=
  dual (n:=16) [5,3,3,2,1,1,1] [8,8] [2,2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5332111y97 : Both (rowsShape [5,3,3,2,1,1,1]) (columnShape [9,7]) :=
  dual (n:=16) [5,3,3,2,1,1,1] [9,7] [2,2,2,2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part543211y88 : SomeSign (rowsShape [5,4,3,2,1,1]) (columnShape [8,8]) :=
  route_atom (n:=16) [5,4,3,2,1,1] [8,8] [2,2,2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part632221yb5 : Both (rowsShape [6,3,2,2,2,1]) (columnShape [11,5]) :=
  dual (n:=16) [6,3,2,2,2,1] [11,5] [2,2,2,2,2,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part633211y88 : Both (rowsShape [6,3,3,2,1,1]) (columnShape [8,8]) :=
  dual (n:=16) [6,3,3,2,1,1] [8,8] [2,2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part633211y97 : SomeSign (rowsShape [6,3,3,2,1,1]) (columnShape [9,7]) :=
  route_atom (n:=16) [6,3,3,2,1,1] [9,7] [2,2,2,2,2,2,2,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part642211y10 : SomeSign (rowsShape [6,4,2,2,1,1]) (columnShape [16]) :=
  single_column (by decide) (by decide) (by decide)

theorem part6433y88 : Both (rowsShape [6,4,3,3]) (columnShape [8,8]) :=
  dual (n:=16) [6,4,3,3] [8,8] [2,2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part64411y88 : Both (rowsShape [6,4,4,1,1]) (columnShape [8,8]) :=
  dual (n:=16) [6,4,4,1,1] [8,8] [2,2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6442y88 : Both (rowsShape [6,4,4,2]) (columnShape [8,8]) :=
  dual (n:=16) [6,4,4,2] [8,8] [2,2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6532y88 : SomeSign (rowsShape [6,5,3,2]) (columnShape [8,8]) :=
  route_atom (n:=16) [6,5,3,2] [8,8] [2,2,2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6631y88 : SomeSign (rowsShape [6,6,3,1]) (columnShape [8,8]) :=
  route_atom (n:=16) [6,6,3,1] [8,8] [2,2,2,2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part733111y88 : Both (rowsShape [7,3,3,1,1,1]) (columnShape [8,8]) :=
  dual (n:=16) [7,3,3,1,1,1] [8,8] [2,2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part74311y88 : Both (rowsShape [7,4,3,1,1]) (columnShape [8,8]) :=
  dual (n:=16) [7,4,3,1,1] [8,8] [2,2,2,2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms part44332y88

end
end KiwiLean.S0047.FiniteCore.Pieces.ThirtySeven
