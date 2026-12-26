import KiwiLean.S0047.Middle27StripData
import KiwiLean.S0047.FiniteShortTurn

namespace KiwiLean.S0047.FiniteCore.StripAudit
set_option maxHeartbeats 1500000
set_option maxRecDepth 35000
theorem row24 : StripOK 24 := by
  change 28 < 30 ∧ 0 < ([1] : List ℕ).sum ∧ 0 < ([1] : List ℕ).sum ∧
    28+10+(([1] : List ℕ).sum+([1] : List ℕ).sum)=30+10 ∧
    ConjugateTable [9,7,6,5,4,3,2,1,1,1] [10,7,6,5,4,3,2,1,1] ∧ ([10,7,6,5,4,3,2,1,1,1] : List ℕ).Perm [10,7,6,5,4,3,2,1,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row24
theorem row25 : StripOK 25 := by
  change 29 < 31 ∧ 0 < ([1] : List ℕ).sum ∧ 0 < ([1] : List ℕ).sum ∧
    29+10+(([1] : List ℕ).sum+([1] : List ℕ).sum)=31+10 ∧
    ConjugateTable [9,7,6,5,5,3,2,1,1,1] [10,7,6,5,5,3,2,1,1] ∧ ([10,7,6,5,5,3,2,1,1,1] : List ℕ).Perm [10,7,6,5,5,3,2,1,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row25
theorem row26 : StripOK 26 := by
  change 28 < 32 ∧ 0 < ([2] : List ℕ).sum ∧ 0 < ([2] : List ℕ).sum ∧
    28+10+(([2] : List ℕ).sum+([2] : List ℕ).sum)=32+10 ∧
    ConjugateTable [9,7,6,5,4,3,2,1,1,2] [10,8,6,5,4,3,2,1,1] ∧ ([10,8,6,5,4,3,2,1,1,2] : List ℕ).Perm [10,8,6,5,4,3,2,2,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row26
theorem row27 : StripOK 27 := by
  change 29 < 33 ∧ 0 < ([2] : List ℕ).sum ∧ 0 < ([2] : List ℕ).sum ∧
    29+10+(([2] : List ℕ).sum+([2] : List ℕ).sum)=33+10 ∧
    ConjugateTable [9,7,6,5,5,3,2,1,1,2] [10,8,6,5,5,3,2,1,1] ∧ ([10,8,6,5,5,3,2,1,1,2] : List ℕ).Perm [10,8,6,5,5,3,2,2,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row27
theorem row28 : StripOK 28 := by
  change 32 < 34 ∧ 0 < ([1] : List ℕ).sum ∧ 0 < ([1] : List ℕ).sum ∧
    32+10+(([1] : List ℕ).sum+([1] : List ℕ).sum)=34+10 ∧
    ConjugateTable [10,8,6,5,4,3,2,2,1,1,1] [11,8,6,5,4,3,2,2,1,1] ∧ ([11,8,6,5,4,3,2,2,1,1,1] : List ℕ).Perm [11,8,6,5,4,3,2,2,1,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row28
theorem row29 : StripOK 29 := by
  change 29 < 35 ∧ 0 < ([3] : List ℕ).sum ∧ 0 < ([3] : List ℕ).sum ∧
    29+10+(([3] : List ℕ).sum+([3] : List ℕ).sum)=35+10 ∧
    ConjugateTable [9,7,6,5,5,3,2,1,1,3] [10,8,7,5,5,3,2,1,1] ∧ ([10,8,7,5,5,3,2,1,1,3] : List ℕ).Perm [10,8,7,5,5,3,3,2,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row29

end KiwiLean.S0047.FiniteCore.StripAudit
