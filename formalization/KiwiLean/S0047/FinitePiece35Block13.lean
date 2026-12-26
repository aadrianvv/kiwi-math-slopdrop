import KiwiLean.S0047.FinitePiece35Predicate

namespace KiwiLean.S0047.FiniteCore.ThirtyFive
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

open Seven

def band1312 : List Hint := [
  (5,93,[]),
  (4,4,[]),
  (5,94,[]),
  (4,50,[]),
  (4,19,[]),
  (4,45,[]),
  (4,1,[]),
  (4,4,[]),
  (4,4,[]),
  (4,4,[]),
  (4,17,[]),
  (4,18,[]),
  (4,1,[]),
  (4,1,[]),
  (4,1,[]),
  (4,4,[]),
  (4,1,[]),
  (4,1,[]),
  (4,1,[])]

theorem band_ok1312 : checked 13 12 band1312 = true := by decide +kernel

def band1313 : List Hint := [
  (5,95,[]),
  (5,96,[]),
  (4,48,[]),
  (4,47,[]),
  (4,19,[]),
  (4,1,[]),
  (4,64,[]),
  (4,35,[]),
  (4,17,[]),
  (4,1,[]),
  (4,1,[]),
  (4,1,[])]

theorem band_ok1313 : checked 13 13 band1313 = true := by decide +kernel

def band1413 : List Hint := [
  (5,97,[]),
  (4,4,[]),
  (4,65,[]),
  (4,35,[]),
  (4,1,[]),
  (4,4,[]),
  (4,1,[])]

theorem band_ok1413 : checked 14 13 band1413 = true := by decide +kernel

def band1414 : List Hint := [
  (5,98,[]),
  (4,64,[]),
  (4,63,[]),
  (4,1,[])]

theorem band_ok1414 : checked 14 14 band1414 = true := by decide +kernel

def band1514 : List Hint := [
  (5,99,[]),
  (4,4,[])]

theorem band_ok1514 : checked 15 14 band1514 = true := by decide +kernel

def band1515 : List Hint := [
  (5,100,[])]

theorem band_ok1515 : checked 15 15 band1515 = true := by decide +kernel

end
end KiwiLean.S0047.FiniteCore.ThirtyFive
