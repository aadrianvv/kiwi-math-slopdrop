import KiwiLean.S0047.Middle27StripData
import KiwiLean.S0047.FiniteShortTurn

namespace KiwiLean.S0047.FiniteCore.StripAudit
set_option maxHeartbeats 1500000
set_option maxRecDepth 35000
theorem row36 : StripOK 36 := by
  change 40 < 42 ∧ 0 < ([1] : List ℕ).sum ∧ 0 < ([1] : List ℕ).sum ∧
    40+10+(([1] : List ℕ).sum+([1] : List ℕ).sum)=42+10 ∧
    ConjugateTable [11,9,7,6,4,4,3,2,2,1,1,1] [12,9,7,6,4,4,3,2,2,1,1] ∧ ([12,9,7,6,4,4,3,2,2,1,1,1] : List ℕ).Perm [12,9,7,6,4,4,3,2,2,1,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row36
theorem row37 : StripOK 37 := by
  change 41 < 43 ∧ 0 < ([1] : List ℕ).sum ∧ 0 < ([1] : List ℕ).sum ∧
    41+10+(([1] : List ℕ).sum+([1] : List ℕ).sum)=43+10 ∧
    ConjugateTable [11,9,7,6,5,4,3,2,2,1,1,1] [12,9,7,6,5,4,3,2,2,1,1] ∧ ([12,9,7,6,5,4,3,2,2,1,1,1] : List ℕ).Perm [12,9,7,6,5,4,3,2,2,1,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row37
theorem row38 : StripOK 38 := by
  change 36 < 44 ∧ 0 < ([4] : List ℕ).sum ∧ 0 < ([4] : List ℕ).sum ∧
    36+10+(([4] : List ℕ).sum+([4] : List ℕ).sum)=44+10 ∧
    ConjugateTable [11,8,7,5,4,3,3,2,1,1,1,4] [12,9,8,6,4,3,3,2,1,1,1] ∧ ([12,9,8,6,4,3,3,2,1,1,1,4] : List ℕ).Perm [12,9,8,6,4,4,3,3,2,1,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row38
theorem row39 : StripOK 39 := by
  change 39 < 45 ∧ 0 < ([3] : List ℕ).sum ∧ 0 < ([3] : List ℕ).sum ∧
    39+10+(([3] : List ℕ).sum+([3] : List ℕ).sum)=45+10 ∧
    ConjugateTable [11,8,7,6,5,4,3,2,1,1,1,3] [12,9,8,6,5,4,3,2,1,1,1] ∧ ([12,9,8,6,5,4,3,2,1,1,1,3] : List ℕ).Perm [12,9,8,6,5,4,3,3,2,1,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row39
theorem row40 : StripOK 40 := by
  change 40 < 46 ∧ 0 < ([3] : List ℕ).sum ∧ 0 < ([3] : List ℕ).sum ∧
    40+10+(([3] : List ℕ).sum+([3] : List ℕ).sum)=46+10 ∧
    ConjugateTable [11,9,7,6,4,4,3,2,2,1,1,3] [12,10,8,6,4,4,3,2,2,1,1] ∧ ([12,10,8,6,4,4,3,2,2,1,1,3] : List ℕ).Perm [12,10,8,6,4,4,3,3,2,2,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row40
theorem row41 : StripOK 41 := by
  change 41 < 47 ∧ 0 < ([3] : List ℕ).sum ∧ 0 < ([3] : List ℕ).sum ∧
    41+10+(([3] : List ℕ).sum+([3] : List ℕ).sum)=47+10 ∧
    ConjugateTable [11,9,7,6,5,4,3,2,2,1,1,3] [12,10,8,6,5,4,3,2,2,1,1] ∧ ([12,10,8,6,5,4,3,2,2,1,1,3] : List ℕ).Perm [12,10,8,6,5,4,3,3,2,2,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row41

end KiwiLean.S0047.FiniteCore.StripAudit
