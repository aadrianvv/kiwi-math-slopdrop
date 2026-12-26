import KiwiLean.S0047.FiniteSevenPredicate

namespace KiwiLean.S0047.FiniteCore.Seven
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def cuts1312 : List Hint := [
  (2,3,[(3,4),(0,2),(0,2),(0,2),(0,2),(0,2),(1,1),(2,0),(2,0),(2,0),(2,0),(2,0),(1,0)])]

theorem ok1312 : checked 13 12 cuts1312 = true := by decide +kernel

def cuts1313 : List Hint := [
  ]

theorem ok1313 : checked 13 13 cuts1313 = true := by decide +kernel

#print axioms ok1313
end
end KiwiLean.S0047.FiniteCore.Seven
