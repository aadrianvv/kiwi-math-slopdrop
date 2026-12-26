import KiwiLean.S0047.FiniteSevenPredicate

namespace KiwiLean.S0047.FiniteCore.Seven
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def cuts1211 : List Hint := [
  (3,4,[(4,5),(0,2),(0,2),(0,2),(0,2),(0,2),(2,0),(2,0),(2,0),(2,0),(2,0),(1,0)]),
  (3,3,[(3,5),(0,3),(0,2),(0,2),(0,2),(1,1),(2,0),(2,0),(2,0),(2,0),(2,0),(1,0)]),
  (3,3,[(2,5),(3,1),(0,2),(0,2),(0,2),(0,2),(1,1),(2,0),(2,0),(2,0),(2,0),(1,0)]),
  (3,3,[(2,5),(0,3),(3,0),(0,2),(0,2),(0,2),(1,1),(2,0),(2,0),(2,0),(2,0),(1,0)])]

theorem ok1211 : checked 12 11 cuts1211 = true := by decide +kernel

def cuts1212 : List Hint := [
  (3,3,[(3,5),(0,2),(0,2),(0,2),(0,2),(0,2),(2,0),(2,0),(2,0),(2,0),(2,0),(2,0)]),
  (3,3,[(2,5),(3,0),(0,2),(0,2),(0,2),(0,2),(0,2),(2,0),(2,0),(2,0),(2,0),(2,0)])]

theorem ok1212 : checked 12 12 cuts1212 = true := by decide +kernel

#print axioms ok1212
end
end KiwiLean.S0047.FiniteCore.Seven
