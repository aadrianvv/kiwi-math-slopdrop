import KiwiLean.S0047.BalancedArmGeometry

namespace KiwiLean.S0047.Shape.ArmPacket
open OAI.Saxl
noncomputable section

/-- The thirteen bounded character tests used by the semigroup argument. -/
structure ShortArmSeeds : Prop where
  mask : ∀ a b c d : Fin 2, size a b c d % 2 = 1 ∨ size a b c d = 0 → Good a b c d
  p₁ : Good 2 0 0 0
  p₂ : Good 0 2 0 0
  p₃ : Good 0 0 2 0
  p₄ : Good 0 0 0 2

end
end KiwiLean.S0047.Shape.ArmPacket
