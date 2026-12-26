import KiwiLean.S0047.Middle27StripData
import KiwiLean.S0047.FiniteShortTurn

namespace KiwiLean.S0047.FiniteCore.StripAudit
set_option maxHeartbeats 1500000
set_option maxRecDepth 35000
theorem row06 : StripOK 6 := by
  change 5 < 12 ∧ 0 < ([3] : List ℕ).sum ∧ 0 < ([4] : List ℕ).sum ∧
    5+10+(([3] : List ℕ).sum+([4] : List ℕ).sum)=12+10 ∧
    ConjugateTable [5,4,3,2,1,3] [6,5,4,2,1] ∧ ([6,5,4,2,1,4] : List ℕ).Perm [6,5,4,4,2,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row06
theorem row07 : StripOK 7 := by
  change 7 < 13 ∧ 0 < ([1] : List ℕ).sum ∧ 0 < ([5] : List ℕ).sum ∧
    7+10+(([1] : List ℕ).sum+([5] : List ℕ).sum)=13+10 ∧
    ConjugateTable [6,4,3,2,1,1,1] [7,4,3,2,1,1] ∧ ([7,4,3,2,1,1,5] : List ℕ).Perm [7,5,4,3,2,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row07
theorem row08 : StripOK 8 := by
  change 12 < 14 ∧ 0 < ([1] : List ℕ).sum ∧ 0 < ([1] : List ℕ).sum ∧
    12+10+(([1] : List ℕ).sum+([1] : List ℕ).sum)=14+10 ∧
    ConjugateTable [6,5,4,4,2,1,1] [7,5,4,4,2,1] ∧ ([7,5,4,4,2,1,1] : List ℕ).Perm [7,5,4,4,2,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row08
theorem row09 : StripOK 9 := by
  change 13 < 15 ∧ 0 < ([1] : List ℕ).sum ∧ 0 < ([1] : List ℕ).sum ∧
    13+10+(([1] : List ℕ).sum+([1] : List ℕ).sum)=15+10 ∧
    ConjugateTable [7,5,4,3,2,1,1,1] [8,5,4,3,2,1,1] ∧ ([8,5,4,3,2,1,1,1] : List ℕ).Perm [8,5,4,3,2,1,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row09
theorem row10 : StripOK 10 := by
  change 12 < 16 ∧ 0 < ([2] : List ℕ).sum ∧ 0 < ([2] : List ℕ).sum ∧
    12+10+(([2] : List ℕ).sum+([2] : List ℕ).sum)=16+10 ∧
    ConjugateTable [6,5,4,4,2,1,2] [7,6,4,4,2,1] ∧ ([7,6,4,4,2,1,2] : List ℕ).Perm [7,6,4,4,2,2,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row10
theorem row11 : StripOK 11 := by
  change 13 < 17 ∧ 0 < ([2] : List ℕ).sum ∧ 0 < ([2] : List ℕ).sum ∧
    13+10+(([2] : List ℕ).sum+([2] : List ℕ).sum)=17+10 ∧
    ConjugateTable [7,5,4,3,2,1,1,2] [8,6,4,3,2,1,1] ∧ ([8,6,4,3,2,1,1,2] : List ℕ).Perm [8,6,4,3,2,2,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row11

end KiwiLean.S0047.FiniteCore.StripAudit
