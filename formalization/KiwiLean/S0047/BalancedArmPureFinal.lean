import KiwiLean.S0047.BalancedArmCertifiedSeeds
import KiwiLean.S0047.BalancedArmFamilies

namespace KiwiLean.S0047.Shape.ArmPacket
open OAI.Saxl
noncomputable section

theorem admissible_good (a b c d:ℕ) (H:size a b c d%2=1 ∨ (a%2=0∧b%2=0∧c%2=0∧d%2=0)) : Good a b c d :=
  admissible_good_of checkedShortArmSeeds a b c d H
theorem balanced_short_support (r:ℕ) (μ:YoungDiagram) (sizeμ:μ.card=r) (ht:μ.colLen 0≤4)
    (admit:r%2=1 ∨ ∀i,μ.rowLen i%2=0) : SomeSign (balance r) μ :=
  balanced_short_support_of checkedShortArmSeeds r μ sizeμ ht admit
#print axioms balanced_short_support
end
end KiwiLean.S0047.Shape.ArmPacket
