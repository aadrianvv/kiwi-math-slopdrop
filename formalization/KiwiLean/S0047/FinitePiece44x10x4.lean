import KiwiLean.S0047.FinitePairSum

namespace KiwiLean.S0047.FiniteCore.Pieces.FortyFour
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part522y54 : SomeSign (rowsShape [5,2,2]) (columnShape [5,4]) :=
  route_atom (n:=9) [5,2,2] [5,4] [2,2,2,2,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5221y55 : SomeSign (rowsShape [5,2,2,1]) (columnShape [5,5]) :=
  route_atom (n:=10) [5,2,2,1] [5,5] [2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5221y64 : Both (rowsShape [5,2,2,1]) (columnShape [6,4]) :=
  dual (n:=10) [5,2,2,1] [6,4] [2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=14515200) (b:=29030400) (by decide +kernel) (by decide) (by decide))

theorem part5221y82 : Both (rowsShape [5,2,2,1]) (columnShape [8,2]) :=
  dual (n:=10) [5,2,2,1] [8,2] [2,2,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=7257600) (b:=7257600) (by decide +kernel) (by decide) (by decide))

theorem part531y54 : Both (rowsShape [5,3,1]) (columnShape [5,4]) :=
  dual (n:=9) [5,3,1] [5,4] [2,2,2,2,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=725760) (b:=725760) (by decide +kernel) (by decide) (by decide))

theorem part5311y55 : Both (rowsShape [5,3,1,1]) (columnShape [5,5]) :=
  dual (n:=10) [5,3,1,1] [5,5] [2,2,2,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=21772800) (b:=7257600) (by decide +kernel) (by decide) (by decide))

theorem part5311y64 : Both (rowsShape [5,3,1,1]) (columnShape [6,4]) :=
  dual (n:=10) [5,3,1,1] [6,4] [2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=14515200) (b:=29030400) (by decide +kernel) (by decide) (by decide))

theorem part5311y73 : Both (rowsShape [5,3,1,1]) (columnShape [7,3]) :=
  dual (n:=10) [5,3,1,1] [7,3] [2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=21772800) (b:=14515200) (by decide +kernel) (by decide) (by decide))

theorem part5311y82 : Both (rowsShape [5,3,1,1]) (columnShape [8,2]) :=
  dual (n:=10) [5,3,1,1] [8,2] [2,2,1,1,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=7257600) (b:=7257600) (by decide +kernel) (by decide) (by decide))

theorem part532y442 : Both (rowsShape [5,3,2]) (columnShape [4,4,2]) :=
  dual (n:=10) [5,3,2] [4,4,2] [3,3,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=43545600) (b:=43545600) (by decide +kernel) (by decide) (by decide))

theorem part532y55 : SomeSign (rowsShape [5,3,2]) (columnShape [5,5]) :=
  route_atom (n:=10) [5,3,2] [5,5] [2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part532y64 : Both (rowsShape [5,3,2]) (columnShape [6,4]) :=
  dual (n:=10) [5,3,2] [6,4] [2,2,2,2,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=7257600) (b:=14515200) (by decide +kernel) (by decide) (by decide))

theorem part532y73 : Both (rowsShape [5,3,2]) (columnShape [7,3]) :=
  dual (n:=10) [5,3,2] [7,3] [2,2,2,1,1,1,1]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=7257600) (b:=7257600) (by decide +kernel) (by decide) (by decide))

theorem part541y442 : Both (rowsShape [5,4,1]) (columnShape [4,4,2]) :=
  dual (n:=10) [5,4,1] [4,4,2] [3,3,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=21772800) (b:=21772800) (by decide +kernel) (by decide) (by decide))

theorem part541y55 : SomeSign (rowsShape [5,4,1]) (columnShape [5,5]) :=
  route_atom (n:=10) [5,4,1] [5,5] [2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part541y64 : SomeSign (rowsShape [5,4,1]) (columnShape [6,4]) :=
  route_atom (n:=10) [5,4,1] [6,4] [2,2,2,2,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6211y55 : SomeSign (rowsShape [6,2,1,1]) (columnShape [5,5]) :=
  route_atom (n:=10) [6,2,1,1] [5,5] [2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6211y64 : SomeSign (rowsShape [6,2,1,1]) (columnShape [6,4]) :=
  route_atom (n:=10) [6,2,1,1] [6,4] [2,2,2,2,1,1] false
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part6211y73 : SomeSign (rowsShape [6,2,1,1]) (columnShape [7,3]) :=
  route_atom (n:=10) [6,2,1,1] [7,3] [2,2,2,1,1,1,1] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part622y442 : Both (rowsShape [6,2,2]) (columnShape [4,4,2]) :=
  dual (n:=10) [6,2,2] [4,4,2] [3,3,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=7257600) (b:=7257600) (by decide +kernel) (by decide) (by decide))

theorem part622y55 : SomeSign (rowsShape [6,2,2]) (columnShape [5,5]) :=
  route_atom (n:=10) [6,2,2] [5,5] [2,2,2,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part631y442 : Both (rowsShape [6,3,1]) (columnShape [4,4,2]) :=
  dual (n:=10) [6,3,1] [4,4,2] [3,3,2,2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (pair_suffices (a:=14515200) (b:=14515200) (by decide +kernel) (by decide) (by decide))

#print axioms part631y442
end
end KiwiLean.S0047.FiniteCore.Pieces.FortyFour
