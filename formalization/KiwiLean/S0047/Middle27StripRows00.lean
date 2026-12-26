import KiwiLean.S0047.Middle27StripData
import KiwiLean.S0047.FiniteShortTurn

namespace KiwiLean.S0047.FiniteCore.StripAudit
set_option maxHeartbeats 1500000
set_option maxRecDepth 35000
theorem row00 : StripOK 0 := by
  change 4 < 6 ∧ 0 < ([1] : List ℕ).sum ∧ 0 < ([1] : List ℕ).sum ∧
    4+10+(([1] : List ℕ).sum+([1] : List ℕ).sum)=6+10 ∧
    ConjugateTable [5,4,2,2,1,1] [6,4,2,2,1] ∧ ([6,4,2,2,1,1] : List ℕ).Perm [6,4,2,2,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row00
theorem row01 : StripOK 1 := by
  change 5 < 7 ∧ 0 < ([1] : List ℕ).sum ∧ 0 < ([1] : List ℕ).sum ∧
    5+10+(([1] : List ℕ).sum+([1] : List ℕ).sum)=7+10 ∧
    ConjugateTable [5,4,3,2,1,1] [6,4,3,2,1] ∧ ([6,4,3,2,1,1] : List ℕ).Perm [6,4,3,2,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row01
theorem row02 : StripOK 2 := by
  change 6 < 8 ∧ 0 < ([1] : List ℕ).sum ∧ 0 < ([1] : List ℕ).sum ∧
    6+10+(([1] : List ℕ).sum+([1] : List ℕ).sum)=8+10 ∧
    ConjugateTable [6,4,2,2,1,1,1] [7,4,2,2,1,1] ∧ ([7,4,2,2,1,1,1] : List ℕ).Perm [7,4,2,2,1,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row02
theorem row03 : StripOK 3 := by
  change 5 < 9 ∧ 0 < ([2] : List ℕ).sum ∧ 0 < ([2] : List ℕ).sum ∧
    5+10+(([2] : List ℕ).sum+([2] : List ℕ).sum)=9+10 ∧
    ConjugateTable [5,4,3,2,1,2] [6,5,3,2,1] ∧ ([6,5,3,2,1,2] : List ℕ).Perm [6,5,3,2,2,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row03
theorem row04 : StripOK 4 := by
  change 6 < 10 ∧ 0 < ([2] : List ℕ).sum ∧ 0 < ([2] : List ℕ).sum ∧
    6+10+(([2] : List ℕ).sum+([2] : List ℕ).sum)=10+10 ∧
    ConjugateTable [6,4,2,2,1,1,2] [7,5,2,2,1,1] ∧ ([7,5,2,2,1,1,2] : List ℕ).Perm [7,5,2,2,2,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row04
theorem row05 : StripOK 5 := by
  change 9 < 11 ∧ 0 < ([1] : List ℕ).sum ∧ 0 < ([1] : List ℕ).sum ∧
    9+10+(([1] : List ℕ).sum+([1] : List ℕ).sum)=11+10 ∧
    ConjugateTable [6,5,3,2,2,1,1] [7,5,3,2,2,1] ∧ ([7,5,3,2,2,1,1] : List ℕ).Perm [7,5,3,2,2,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row05

end KiwiLean.S0047.FiniteCore.StripAudit
