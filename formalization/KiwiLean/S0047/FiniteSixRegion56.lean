import KiwiLean.S0047.FiniteSixCover

/-! The six-row region and lists of exceptional targets at degrees 56–59. -/
namespace KiwiLean.S0047.FiniteCore
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def sixCones56 : List SixCone := [
  ⟨⟨0,1,0,0,0,1⟩,11,21,30,37,44⟩,
  ⟨⟨0,0,1,0,0,1⟩,11,21,30,37,44⟩,
  ⟨⟨0,0,0,1,0,1⟩,10,20,29,37,44⟩,
  ⟨⟨3,0,0,0,0,1⟩,13,22,30,37,44⟩,
  ⟨⟨0,0,0,0,1,1⟩,12,22,32,41,49⟩]

def sixEx56 : List SixLabel := [
  ⟨10,10,9,9,9,9⟩,
  ⟨10,10,10,9,9,8⟩,
  ⟨10,10,10,10,10,6⟩,
  ⟨11,9,9,9,9,9⟩,
  ⟨11,10,10,10,10,5⟩,
  ⟨11,11,11,11,11,1⟩,
  ⟨12,9,9,9,9,8⟩]

theorem sixRegion56 : sixAll 56 6 (sixCovered sixCones56 sixEx56) = true := by
  decide +kernel

def sixCones57 : List SixCone := [
  ⟨⟨0,1,0,0,0,1⟩,12,23,32,39,46⟩,
  ⟨⟨0,0,1,0,0,1⟩,12,23,32,39,46⟩,
  ⟨⟨0,0,0,0,1,1⟩,10,20,29,37,45⟩,
  ⟨⟨0,0,0,0,0,2⟩,11,21,30,38,45⟩,
  ⟨⟨2,0,0,0,0,1⟩,15,26,35,42,49⟩]

def sixEx57 : List SixLabel := [
  ⟨10,10,10,9,9,9⟩]

theorem sixRegion57 : sixAll 57 6 (sixCovered sixCones57 sixEx57) = true := by
  decide +kernel

def sixCones58 : List SixCone := [
  ⟨⟨0,1,0,0,0,1⟩,11,21,30,38,45⟩,
  ⟨⟨0,0,1,0,0,1⟩,11,21,31,38,45⟩,
  ⟨⟨0,0,0,1,0,1⟩,11,21,30,38,45⟩,
  ⟨⟨0,0,0,0,1,1⟩,10,20,29,37,45⟩]

def sixEx58 : List SixLabel := [
  ⟨10,10,10,10,9,9⟩]

theorem sixRegion58 : sixAll 58 2 (sixCovered sixCones58 sixEx58) = true := by
  decide +kernel

def sixCones59 : List SixCone := [
  ⟨⟨0,1,0,0,0,1⟩,14,25,34,43,49⟩,
  ⟨⟨0,0,0,0,1,1⟩,12,22,32,41,49⟩,
  ⟨⟨0,0,1,0,0,1⟩,14,25,35,43,49⟩,
  ⟨⟨1,0,0,1,0,1⟩,13,23,33,42,49⟩,
  ⟨⟨0,1,1,0,0,1⟩,13,24,34,42,49⟩,
  ⟨⟨1,0,1,0,0,1⟩,13,24,34,42,49⟩]

def sixEx59 : List SixLabel := [
  ⟨10,10,10,10,10,9⟩,
  ⟨11,10,10,10,9,9⟩,
  ⟨11,10,10,10,10,8⟩,
  ⟨11,11,10,9,9,9⟩,
  ⟨11,11,10,10,9,8⟩,
  ⟨11,11,10,10,10,7⟩,
  ⟨11,11,11,9,9,8⟩,
  ⟨11,11,11,10,8,8⟩,
  ⟨11,11,11,10,9,7⟩,
  ⟨11,11,11,10,10,6⟩,
  ⟨11,11,11,11,8,7⟩,
  ⟨11,11,11,11,9,6⟩,
  ⟨11,11,11,11,10,5⟩,
  ⟨11,11,11,11,11,4⟩,
  ⟨12,10,10,9,9,9⟩,
  ⟨12,11,9,9,9,9⟩,
  ⟨12,11,10,10,8,8⟩,
  ⟨12,11,11,9,8,8⟩,
  ⟨12,11,11,11,7,7⟩,
  ⟨12,12,10,9,8,8⟩,
  ⟨12,12,11,8,8,8⟩,
  ⟨12,12,11,10,7,7⟩,
  ⟨12,12,12,9,7,7⟩,
  ⟨12,12,12,11,6,6⟩,
  ⟨13,10,9,9,9,9⟩,
  ⟨13,13,13,8,6,6⟩,
  ⟨13,13,13,10,5,5⟩,
  ⟨13,13,13,12,4,4⟩,
  ⟨14,9,9,9,9,9⟩]

theorem sixRegion59 : sixAll 59 8 (sixCovered sixCones59 sixEx59) = true := by
  decide +kernel

#print axioms sixRegion59
end
end KiwiLean.S0047.FiniteCore
