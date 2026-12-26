import KiwiLean.S0047.Middle27StripData
import KiwiLean.S0047.FiniteShortTurn

namespace KiwiLean.S0047.FiniteCore.StripAudit
set_option maxHeartbeats 1500000
set_option maxRecDepth 35000
theorem row18 : StripOK 18 := by
  change 20 < 24 ∧ 0 < ([2] : List ℕ).sum ∧ 0 < ([2] : List ℕ).sum ∧
    20+10+(([2] : List ℕ).sum+([2] : List ℕ).sum)=24+10 ∧
    ConjugateTable [8,6,5,4,3,2,1,1,2] [9,7,5,4,3,2,1,1] ∧ ([9,7,5,4,3,2,1,1,2] : List ℕ).Perm [9,7,5,4,3,2,2,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row18
theorem row19 : StripOK 19 := by
  change 23 < 25 ∧ 0 < ([1] : List ℕ).sum ∧ 0 < ([1] : List ℕ).sum ∧
    23+10+(([1] : List ℕ).sum+([1] : List ℕ).sum)=25+10 ∧
    ConjugateTable [9,7,5,3,3,2,2,1,1,1] [10,7,5,3,3,2,2,1,1] ∧ ([10,7,5,3,3,2,2,1,1,1] : List ℕ).Perm [10,7,5,3,3,2,2,1,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row19
theorem row20 : StripOK 20 := by
  change 20 < 26 ∧ 0 < ([3] : List ℕ).sum ∧ 0 < ([3] : List ℕ).sum ∧
    20+10+(([3] : List ℕ).sum+([3] : List ℕ).sum)=26+10 ∧
    ConjugateTable [8,6,5,4,3,2,1,1,3] [9,7,6,4,3,2,1,1] ∧ ([9,7,6,4,3,2,1,1,3] : List ℕ).Perm [9,7,6,4,3,3,2,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row20
theorem row21 : StripOK 21 := by
  change 21 < 27 ∧ 0 < ([3] : List ℕ).sum ∧ 0 < ([3] : List ℕ).sum ∧
    21+10+(([3] : List ℕ).sum+([3] : List ℕ).sum)=27+10 ∧
    ConjugateTable [9,6,5,3,3,2,1,1,1,3] [10,7,6,3,3,2,1,1,1] ∧ ([10,7,6,3,3,2,1,1,1,3] : List ℕ).Perm [10,7,6,3,3,3,2,1,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row21
theorem row22 : StripOK 22 := by
  change 20 < 28 ∧ 0 < ([1] : List ℕ).sum ∧ 0 < ([7] : List ℕ).sum ∧
    20+10+(([1] : List ℕ).sum+([7] : List ℕ).sum)=28+10 ∧
    ConjugateTable [8,6,5,4,3,2,1,1,1] [9,6,5,4,3,2,1,1] ∧ ([9,6,5,4,3,2,1,1,7] : List ℕ).Perm [9,7,6,5,4,3,2,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row22
theorem row23 : StripOK 23 := by
  change 20 < 29 ∧ 0 < ([4] : List ℕ).sum ∧ 0 < ([5] : List ℕ).sum ∧
    20+10+(([4] : List ℕ).sum+([5] : List ℕ).sum)=29+10 ∧
    ConjugateTable [8,6,5,4,3,2,1,1,4] [9,7,6,5,3,2,1,1] ∧ ([9,7,6,5,3,2,1,1,5] : List ℕ).Perm [9,7,6,5,5,3,2,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row23

end KiwiLean.S0047.FiniteCore.StripAudit
