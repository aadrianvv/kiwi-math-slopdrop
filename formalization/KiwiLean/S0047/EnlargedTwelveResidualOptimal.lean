import KiwiLean.S0047.EnlargedTwelveResidualInterfaces
import KiwiLean.S0047.LargeWitness

/-! Conditional assembly at the prescribed source. The hypotheses are
the high-nonhook reduction, previous narrow classifier, and three
physical interfaces. This file does not import their full closures. -/
namespace KiwiLean.S0047.TwelveResidual
noncomputable section
open OAI.Saxl

theorem prescribed_source {n : ℕ} (hn : 65 ≤ n) (hm : parityIndex n = 12) :
    largeDiagram n hn = source (armRadius n) := by
  unfold largeDiagram source
  congr 1

attribute [local irreducible] signedMultiplicity in
theorem optimal_of_interfaces {n : ℕ} (hn : 65 ≤ n) (hm : parityIndex n = 12)
    (reduce : (∀ (μ : YoungDiagram) (t : Tableau n μ), (2,0) ∈ μ → (1,1) ∈ μ →
        2*parityIndex n+4 ≤ rowPrefix μ 4 →
        ∀ p, 0 < signedMultiplicity (largeTableau n hn) t p) →
      OptimalSplitSource (largeTableau n hn))
    (classify : ∀ (μ : YoungDiagram) (t : Tableau n μ), (2,0) ∈ μ → (1,1) ∈ μ →
        2*parityIndex n+4 ≤ rowPrefix μ 4 →
        (∀ p, 0 < signedMultiplicity (largeTableau n hn) t p) ∨ Narrow (armRadius n) μ)
    (away : List (ℕ × ℕ) → ℕ → Bool)
    (nil : ∀ i, away [] i = true)
    (cons : ∀ a b l i, away ((a,b)::l) i =
      (decide (b = 0 ∨ 4 ≤ i ∧ i+a+4 ≤ 23) && away l (i+a)))
    (tile : TileMap (largeTableau n hn) away)
    (direct : DirectMap (armRadius n)) (twist : TwistedMap) :
    OptimalSplitSource (largeTableau n hn) := by
  apply reduce
  intro μ t h₂ h₁ W
  obtain result | H := classify μ t h₂ h₁ W
  · exact result
  · exact narrow_of_interfaces hn hm (largeTableau n hn) (prescribed_source hn hm)
      away nil cons tile direct twist μ t H

#print axioms optimal_of_interfaces
end
end KiwiLean.S0047.TwelveResidual
