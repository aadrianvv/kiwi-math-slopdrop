import KiwiLean.S0047.BalancedArmFamilies
import KiwiLean.S0047.EnlargedArmTransfer

namespace KiwiLean.S0047.Shape.ArmPacket
open OAI.Saxl
noncomputable section

theorem actual_arm_eq (r:ℕ) : armShape (r/2) (1+r%2)=balance r :=by
  apply eq_of_rows;intro i
  rw [arm_row _ _ _ (by omega),balance,four_row,val];split_ifs <;>omega

theorem enlarged_short_of (seeds : ShortArmSeeds) {m r:ℕ} (hm:4≤m) {τ υ ν:YoungDiagram} (H:Both (staircase m) τ)
    (sz₁:υ.card=r) (sz₂:ν.card=r) (h₁:υ.colLen 0≤4) (h₂:ν.colLen 0≤4)
    (p₁:r%2=1 ∨ ∀i,υ.rowLen i%2=0) (p₂:r%2=1 ∨ ∀i,ν.rowLen i%2=0) :
    Both (enlarged m (r/2) (1+r%2) hm (by omega)) (hAdd (hAdd τ υ) ν) :=by
  apply enlarged_arm_transfer hm (by omega) H <;>rw [actual_arm_eq]
  · exact balanced_short_support_of seeds r υ sz₁ h₁ p₁
  · exact balanced_short_support_of seeds r ν sz₂ h₂ p₂


#print axioms enlarged_short_of

end
end KiwiLean.S0047.Shape.ArmPacket
