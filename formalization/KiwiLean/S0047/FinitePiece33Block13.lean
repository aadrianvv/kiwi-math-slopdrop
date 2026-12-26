import KiwiLean.S0047.FinitePiece33Predicate

namespace KiwiLean.S0047.FiniteCore.ThirtyThree
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram Shape
set_option maxHeartbeats 0
set_option maxRecDepth 35000

open Seven

def band1310 : List Hint := [
  (4,118,[]),
  (4,74,[]),
  (4,76,[]),
  (4,66,[]),
  (4,7,[]),
  (4,47,[]),
  (4,16,[]),
  (4,17,[]),
  (4,6,[]),
  (4,46,[]),
  (4,5,[]),
  (4,44,[]),
  (4,16,[]),
  (4,16,[]),
  (4,16,[]),
  (4,17,[]),
  (4,16,[]),
  (4,16,[]),
  (4,16,[])]

theorem band_ok1310 : checked 13 10 band1310 = true := by decide +kernel

def band1311 : List Hint := [
  (4,118,[]),
  (4,74,[]),
  (4,64,[]),
  (4,51,[]),
  (4,46,[]),
  (4,16,[]),
  (4,17,[]),
  (4,44,[]),
  (4,18,[]),
  (4,16,[]),
  (4,16,[]),
  (4,16,[])]

theorem band_ok1311 : checked 13 11 band1311 = true := by decide +kernel

def band1312 : List Hint := [
  (4,120,[]),
  (4,74,[]),
  (4,49,[]),
  (4,44,[]),
  (4,16,[]),
  (4,17,[]),
  (4,16,[])]

theorem band_ok1312 : checked 13 12 band1312 = true := by decide +kernel

def band1313 : List Hint := [
  (4,111,[]),
  (4,102,[]),
  (4,79,[]),
  (4,16,[])]

theorem band_ok1313 : checked 13 13 band1313 = true := by decide +kernel

def band1411 : List Hint := [
  (4,118,[]),
  (4,74,[]),
  (4,49,[]),
  (4,44,[]),
  (4,16,[]),
  (4,17,[]),
  (4,16,[])]

theorem band_ok1411 : checked 14 11 band1411 = true := by decide +kernel

def band1412 : List Hint := [
  (4,111,[]),
  (4,74,[]),
  (4,76,[]),
  (4,16,[])]

theorem band_ok1412 : checked 14 12 band1412 = true := by decide +kernel

def band1413 : List Hint := [
  (4,102,[]),
  (4,74,[])]

theorem band_ok1413 : checked 14 13 band1413 = true := by decide +kernel

def band1414 : List Hint := [
  (4,120,[])]

theorem band_ok1414 : checked 14 14 band1414 = true := by decide +kernel

def band1512 : List Hint := [
  (4,102,[]),
  (4,74,[])]

theorem band_ok1512 : checked 15 12 band1512 = true := by decide +kernel

def band1513 : List Hint := [
  (4,118,[])]

theorem band_ok1513 : checked 15 13 band1513 = true := by decide +kernel

def band1514 : List Hint := [
  ]

theorem band_ok1514 : checked 15 14 band1514 = true := by decide +kernel

def band1515 : List Hint := [
  ]

theorem band_ok1515 : checked 15 15 band1515 = true := by decide +kernel

end
end KiwiLean.S0047.FiniteCore.ThirtyThree
