import KiwiLean.S0047.EnlargedShortSignedHigh
import KiwiLean.S0047.BalancedArmCertifiedSeeds

/-! Complete signed support on the high nonhook branch at twelve,
relative only to the two finite regular cyclic levels. -/
namespace KiwiLean.S0047.TwelveResidual
noncomputable section
open OAI.Saxl Shape.ArmPacket

attribute [local irreducible] signedMultiplicity in
theorem twelve_high_nonhooks {n : ℕ} (hn : 65 ≤ n) (hm : parityIndex n = 12)
    (eight : Cut.CyclicRegularLevel 8) (nine : Cut.CyclicRegularLevel 9)
    (μ : YoungDiagram) (t : Tableau n μ) (H : (2,0) ∈ μ) (N : (1,1) ∈ μ)
    (high : 2*parityIndex n+4 ≤ rowPrefix μ 4) :
    ∀ p, 0 < signedMultiplicity (largeTableau n hn) t p :=
  high_of_bases hn hm eight nine checkedShortArmSeeds μ t H N high

attribute [local irreducible] signedMultiplicity in
theorem optimal_of_levels {n : ℕ} (hn : 65 ≤ n) (hm : parityIndex n = 12)
    (eight : Cut.CyclicRegularLevel 8) (nine : Cut.CyclicRegularLevel 9)
    (reduce : (∀ (μ : YoungDiagram) (t : Tableau n μ), (2,0) ∈ μ → (1,1) ∈ μ →
        2*parityIndex n+4 ≤ rowPrefix μ 4 →
        ∀ p, 0 < signedMultiplicity (largeTableau n hn) t p) →
      OptimalSplitSource (largeTableau n hn)) :
    OptimalSplitSource (largeTableau n hn) :=
  reduce (twelve_high_nonhooks hn hm eight nine)

#print axioms twelve_high_nonhooks
#print axioms optimal_of_levels
end
end KiwiLean.S0047.TwelveResidual
