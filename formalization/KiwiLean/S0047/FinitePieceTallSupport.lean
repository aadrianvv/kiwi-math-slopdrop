import KiwiLean.S0047.FinitePieceTurnSupport

/-! Tall targets for degrees 39 and 41 via ordinary support of the transposed partition. -/
namespace KiwiLean.S0047.FiniteCore.Pieces.Tall
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

theorem part511y331 : SomeSign (rowsShape [5,1,1]) (columnShape [3,3,1]) :=
  route_atom (n:=7) [5,1,1] [3,3,1] [3,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part55y22111111 : SomeSign (rowsShape [5,5]) (columnShape [2,2,1,1,1,1,1,1]) :=
  route_atom (n:=10) [5,5] [2,2,1,1,1,1,1,1] [8,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part55y331111 : SomeSign (rowsShape [5,5]) (columnShape [3,3,1,1,1,1]) :=
  route_atom (n:=10) [5,5] [3,3,1,1,1,1] [6,2,2] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part55555y172 : SomeSign (rowsShape [5,5,5,5,5]) (columnShape [23,2]) := by
  apply turn_support (d:=[2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (by decide) (by decide)
  exact single part55y22111111
    (row_support (u:=[5,5,5]) (c:=[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (d:=[3,3,3,3,3]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (Or.inl (by decide)) (by decide)

theorem part655551y1722 : SomeSign (rowsShape [6,5,5,5,5,1]) (columnShape [23,2,2]) := by
  apply turn_support (d:=[3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (by decide) (by decide)
  exact single part55y331111
    (row_support (u:=[6,5,5,1]) (c:=[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (d:=[4,3,3,3,3,1]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (Or.inl (by decide)) (by decide)

theorem part655551y174 : SomeSign (rowsShape [6,5,5,5,5,1]) (columnShape [23,4]) := by
  apply turn_support (d:=[2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (by decide) (by decide)
  exact row_support (u:=[6,5,5,5,5,1]) (c:=[2,2,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (d:=[6,5,5,5,5,1]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem part655551y192 : SomeSign (rowsShape [6,5,5,5,5,1]) (columnShape [25,2]) := by
  apply turn_support (d:=[2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (by decide) (by decide)
  exact row_support (u:=[6,5,5,5,5,1]) (c:=[2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (d:=[6,5,5,5,5,1]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem part7555511y1922 : SomeSign (rowsShape [7,5,5,5,5,1,1]) (columnShape [25,2,2]) := by
  apply turn_support (d:=[3,3,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (by decide) (by decide)
  exact single part511y331
    (row_support (u:=[7,5,5,5]) (c:=[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]) (d:=[4,4,4,4,4,1,1]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (Or.inl (by decide)) (by decide)

theorem part65y222221 : SomeSign (rowsShape [6,5]) (columnShape [2,2,2,2,2,1]) :=
  route_atom (n:=11) [6,5] [2,2,2,2,2,1] [6,5] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part5551y22222222 : SomeSign (rowsShape [5,5,5,1]) (columnShape [2,2,2,2,2,2,2,2]) :=
  route_atom (n:=16) [5,5,5,1] [2,2,2,2,2,2,2,2] [8,8] true
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

theorem part655551yed : SomeSign (rowsShape [6,5,5,5,5,1]) (columnShape [14,13]) := by
  apply turn_support (d:=[2,2,2,2,2,2,2,2,2,2,2,2,2,1]) (by decide) (by decide)
  exact single part65y222221 part5551y22222222 (Or.inl (by decide)) (by decide)

#print axioms part655551yed

end
end KiwiLean.S0047.FiniteCore.Pieces.Tall
