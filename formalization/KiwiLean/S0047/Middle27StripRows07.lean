import KiwiLean.S0047.Middle27StripData
import KiwiLean.S0047.FiniteShortTurn

namespace KiwiLean.S0047.FiniteCore.StripAudit
set_option maxHeartbeats 1500000
set_option maxRecDepth 35000
theorem row42 : StripOK 42 := by
  change 46 < 48 ∧ 0 < ([1] : List ℕ).sum ∧ 0 < ([1] : List ℕ).sum ∧
    46+10+(([1] : List ℕ).sum+([1] : List ℕ).sum)=48+10 ∧
    ConjugateTable [12,10,8,6,4,4,3,3,2,2,1,1,1] [13,10,8,6,4,4,3,3,2,2,1,1] ∧ ([13,10,8,6,4,4,3,3,2,2,1,1,1] : List ℕ).Perm [13,10,8,6,4,4,3,3,2,2,1,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row42
theorem row43 : StripOK 43 := by
  change 41 < 49 ∧ 0 < ([4] : List ℕ).sum ∧ 0 < ([4] : List ℕ).sum ∧
    41+10+(([4] : List ℕ).sum+([4] : List ℕ).sum)=49+10 ∧
    ConjugateTable [11,9,7,6,5,4,3,2,2,1,1,4] [12,10,8,7,5,4,3,2,2,1,1] ∧ ([12,10,8,7,5,4,3,2,2,1,1,4] : List ℕ).Perm [12,10,8,7,5,4,4,3,2,2,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row43
theorem row44 : StripOK 44 := by
  change 39 < 50 ∧ 0 < ([5] : List ℕ).sum ∧ 0 < ([6] : List ℕ).sum ∧
    39+10+(([5] : List ℕ).sum+([6] : List ℕ).sum)=50+10 ∧
    ConjugateTable [11,8,7,6,5,4,3,2,1,1,1,5] [12,9,8,7,6,4,3,2,1,1,1] ∧ ([12,9,8,7,6,4,3,2,1,1,1,6] : List ℕ).Perm [12,9,8,7,6,6,4,3,2,1,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row44
theorem row45 : StripOK 45 := by
  change 41 < 51 ∧ 0 < ([2] : List ℕ).sum ∧ 0 < ([8] : List ℕ).sum ∧
    41+10+(([2] : List ℕ).sum+([8] : List ℕ).sum)=51+10 ∧
    ConjugateTable [11,9,7,6,5,4,3,2,2,1,1,2] [12,10,7,6,5,4,3,2,2,1,1] ∧ ([12,10,7,6,5,4,3,2,2,1,1,8] : List ℕ).Perm [12,10,8,7,6,5,4,3,2,2,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row45
theorem row46 : StripOK 46 := by
  change 41 < 52 ∧ 0 < ([5] : List ℕ).sum ∧ 0 < ([6] : List ℕ).sum ∧
    41+10+(([5] : List ℕ).sum+([6] : List ℕ).sum)=52+10 ∧
    ConjugateTable [11,9,7,6,5,4,3,2,2,1,1,5] [12,10,8,7,6,4,3,2,2,1,1] ∧ ([12,10,8,7,6,4,3,2,2,1,1,6] : List ℕ).Perm [12,10,8,7,6,6,4,3,2,2,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row46
theorem row47 : StripOK 47 := by
  change 51 < 53 ∧ 0 < ([1] : List ℕ).sum ∧ 0 < ([1] : List ℕ).sum ∧
    51+10+(([1] : List ℕ).sum+([1] : List ℕ).sum)=53+10 ∧
    ConjugateTable [12,10,8,7,6,5,4,3,2,2,1,1,1] [13,10,8,7,6,5,4,3,2,2,1,1] ∧ ([13,10,8,7,6,5,4,3,2,2,1,1,1] : List ℕ).Perm [13,10,8,7,6,5,4,3,2,2,1,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row47

end KiwiLean.S0047.FiniteCore.StripAudit
