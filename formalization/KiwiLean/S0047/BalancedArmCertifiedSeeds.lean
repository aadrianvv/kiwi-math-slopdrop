import KiwiLean.S0047.BalancedArmSeeds
import KiwiLean.S0047.BalancedArmSeedEvidence

namespace KiwiLean.S0047.Shape.ArmPacket
open OAI.Saxl
noncomputable section

theorem checkedShortArmSeeds : ShortArmSeeds :=
  ⟨tiny_mask_good, pair_one, pair_two, pair_three, pair_four⟩
#print axioms checkedShortArmSeeds

end
end KiwiLean.S0047.Shape.ArmPacket
