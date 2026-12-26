import KiwiLean.S0047.Middle27StripData
import KiwiLean.S0047.FiniteShortTurn

namespace KiwiLean.S0047.FiniteCore.StripAudit
set_option maxHeartbeats 1500000
set_option maxRecDepth 35000
theorem row48 : StripOK 48 := by
  change 52 < 54 ∧ 0 < ([1] : List ℕ).sum ∧ 0 < ([1] : List ℕ).sum ∧
    52+10+(([1] : List ℕ).sum+([1] : List ℕ).sum)=54+10 ∧
    ConjugateTable [12,10,8,7,6,6,4,3,2,2,1,1,1] [13,10,8,7,6,6,4,3,2,2,1,1] ∧ ([13,10,8,7,6,6,4,3,2,2,1,1,1] : List ℕ).Perm [13,10,8,7,6,6,4,3,2,2,1,1,1]
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms row48

end KiwiLean.S0047.FiniteCore.StripAudit
