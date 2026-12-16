import KiwiLean.R398.HalfRingBlocking
import KiwiLean.R398.PeelSquareBlocking

/-! The exact planar bank separation discharges the deterministic
obstruction input of the one-ring lemma. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

theorem bankSeparation : BankSeparation := by
  intro V D
  exact D.blocks

theorem ringGap_of_chains (chains : UniformBankChains) : RingGap :=
  ringGap_of_bank_chains chains bankSeparation

#print axioms bankSeparation
#print axioms ringGap_of_chains

end KiwiLean.R398.Arm.Transform.Stop.Peel

