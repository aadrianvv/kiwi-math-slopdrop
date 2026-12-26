import KiwiLean.S0047.Middle27StripData
import KiwiLean.S0047.FiniteShortTurn

namespace KiwiLean.S0047.FiniteCore.StripAudit
set_option maxHeartbeats 1500000
set_option maxRecDepth 35000
theorem row12 : StripOK 12 := by
  change 12 < 18 ∧ 0 < ([3] : List ℕ).sum ∧ 0 < ([3] : List ℕ).sum ∧
    12+10+(([3] : List ℕ).sum+([3] : List ℕ).sum)=18+10 ∧
    ConjugateTable [6,5,4,4,2,1,3] [7,6,5,4,2,1] ∧ ([7,6,5,4,2,1,3] : List ℕ).Perm [7,6,5,4,3,2,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row12
theorem row13 : StripOK 13 := by
  change 13 < 19 ∧ 0 < ([3] : List ℕ).sum ∧ 0 < ([3] : List ℕ).sum ∧
    13+10+(([3] : List ℕ).sum+([3] : List ℕ).sum)=19+10 ∧
    ConjugateTable [7,5,4,3,2,1,1,3] [8,6,5,3,2,1,1] ∧ ([8,6,5,3,2,1,1,3] : List ℕ).Perm [8,6,5,3,3,2,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row13
theorem row14 : StripOK 14 := by
  change 18 < 20 ∧ 0 < ([1] : List ℕ).sum ∧ 0 < ([1] : List ℕ).sum ∧
    18+10+(([1] : List ℕ).sum+([1] : List ℕ).sum)=20+10 ∧
    ConjugateTable [7,6,5,4,3,2,1,1] [8,6,5,4,3,2,1] ∧ ([8,6,5,4,3,2,1,1] : List ℕ).Perm [8,6,5,4,3,2,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row14
theorem row15 : StripOK 15 := by
  change 19 < 21 ∧ 0 < ([1] : List ℕ).sum ∧ 0 < ([1] : List ℕ).sum ∧
    19+10+(([1] : List ℕ).sum+([1] : List ℕ).sum)=21+10 ∧
    ConjugateTable [8,6,5,3,3,2,1,1,1] [9,6,5,3,3,2,1,1] ∧ ([9,6,5,3,3,2,1,1,1] : List ℕ).Perm [9,6,5,3,3,2,1,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row15
theorem row16 : StripOK 16 := by
  change 20 < 22 ∧ 0 < ([1] : List ℕ).sum ∧ 0 < ([1] : List ℕ).sum ∧
    20+10+(([1] : List ℕ).sum+([1] : List ℕ).sum)=22+10 ∧
    ConjugateTable [8,6,5,4,3,2,1,1,1] [9,6,5,4,3,2,1,1] ∧ ([9,6,5,4,3,2,1,1,1] : List ℕ).Perm [9,6,5,4,3,2,1,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row16
theorem row17 : StripOK 17 := by
  change 19 < 23 ∧ 0 < ([2] : List ℕ).sum ∧ 0 < ([2] : List ℕ).sum ∧
    19+10+(([2] : List ℕ).sum+([2] : List ℕ).sum)=23+10 ∧
    ConjugateTable [8,6,5,3,3,2,1,1,2] [9,7,5,3,3,2,1,1] ∧ ([9,7,5,3,3,2,1,1,2] : List ℕ).Perm [9,7,5,3,3,2,2,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row17

end KiwiLean.S0047.FiniteCore.StripAudit
