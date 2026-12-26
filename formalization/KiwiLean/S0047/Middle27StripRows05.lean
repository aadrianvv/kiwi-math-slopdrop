import KiwiLean.S0047.Middle27StripData
import KiwiLean.S0047.FiniteShortTurn

namespace KiwiLean.S0047.FiniteCore.StripAudit
set_option maxHeartbeats 1500000
set_option maxRecDepth 35000
theorem row30 : StripOK 30 := by
  change 30 < 36 ∧ 0 < ([3] : List ℕ).sum ∧ 0 < ([3] : List ℕ).sum ∧
    30+10+(([3] : List ℕ).sum+([3] : List ℕ).sum)=36+10 ∧
    ConjugateTable [10,7,6,5,4,3,2,1,1,1,3] [11,8,7,5,4,3,2,1,1,1] ∧ ([11,8,7,5,4,3,2,1,1,1,3] : List ℕ).Perm [11,8,7,5,4,3,3,2,1,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row30
theorem row31 : StripOK 31 := by
  change 29 < 37 ∧ 0 < ([4] : List ℕ).sum ∧ 0 < ([4] : List ℕ).sum ∧
    29+10+(([4] : List ℕ).sum+([4] : List ℕ).sum)=37+10 ∧
    ConjugateTable [9,7,6,5,5,3,2,1,1,4] [10,8,7,6,5,3,2,1,1] ∧ ([10,8,7,6,5,3,2,1,1,4] : List ℕ).Perm [10,8,7,6,5,4,3,2,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row31
theorem row32 : StripOK 32 := by
  change 32 < 38 ∧ 0 < ([3] : List ℕ).sum ∧ 0 < ([3] : List ℕ).sum ∧
    32+10+(([3] : List ℕ).sum+([3] : List ℕ).sum)=38+10 ∧
    ConjugateTable [10,8,6,5,4,3,2,2,1,1,3] [11,9,7,5,4,3,2,2,1,1] ∧ ([11,9,7,5,4,3,2,2,1,1,3] : List ℕ).Perm [11,9,7,5,4,3,3,2,2,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row32
theorem row33 : StripOK 33 := by
  change 37 < 39 ∧ 0 < ([1] : List ℕ).sum ∧ 0 < ([1] : List ℕ).sum ∧
    37+10+(([1] : List ℕ).sum+([1] : List ℕ).sum)=39+10 ∧
    ConjugateTable [10,8,7,6,5,4,3,2,1,1,1] [11,8,7,6,5,4,3,2,1,1] ∧ ([11,8,7,6,5,4,3,2,1,1,1] : List ℕ).Perm [11,8,7,6,5,4,3,2,1,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row33
theorem row34 : StripOK 34 := by
  change 32 < 40 ∧ 0 < ([4] : List ℕ).sum ∧ 0 < ([4] : List ℕ).sum ∧
    32+10+(([4] : List ℕ).sum+([4] : List ℕ).sum)=40+10 ∧
    ConjugateTable [10,8,6,5,4,3,2,2,1,1,4] [11,9,7,6,4,3,2,2,1,1] ∧ ([11,9,7,6,4,3,2,2,1,1,4] : List ℕ).Perm [11,9,7,6,4,4,3,2,2,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row34
theorem row35 : StripOK 35 := by
  change 37 < 41 ∧ 0 < ([2] : List ℕ).sum ∧ 0 < ([2] : List ℕ).sum ∧
    37+10+(([2] : List ℕ).sum+([2] : List ℕ).sum)=41+10 ∧
    ConjugateTable [10,8,7,6,5,4,3,2,1,1,2] [11,9,7,6,5,4,3,2,1,1] ∧ ([11,9,7,6,5,4,3,2,1,1,2] : List ℕ).Perm [11,9,7,6,5,4,3,2,2,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row35

end KiwiLean.S0047.FiniteCore.StripAudit
