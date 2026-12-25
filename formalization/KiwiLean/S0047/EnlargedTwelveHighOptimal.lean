import KiwiLean.S0047.EnlargedTwelveHighTiles
import KiwiLean.S0047.EnlargedTwelveResidualOptimal

/-! Conditional signed endpoint for the full index. No geometric
classification assumption remains. Only the high-nonhook reduction
and the three physical support implications are inputs. -/
namespace KiwiLean.S0047.TwelveResidual
noncomputable section
open OAI.Saxl Adaptive Marked ShortTail Greedy

def TilesSupport {n : ℕ} (hn : 65 ≤ n) : Prop :=
  ∀ (μ : YoungDiagram) (t : Tableau n μ), Tiles μ (armRadius n) →
    ∀ p, 0 < signedMultiplicity (largeTableau n hn) t p

def ColumnsSupport (r : ℕ) : Prop :=
  ∀ (μ : YoungDiagram), FreeColumns μ r → Shape.Both (source r) μ

def RowsSupport (r : ℕ) : Prop :=
  ∀ (μ : YoungDiagram), μ.card = (staircase 12).card + 2*r →
    FiveRows μ r → Shape.Both (source r) μ

attribute [local irreducible] signedMultiplicity in
private theorem use_both {n r : ℕ} {α μ : YoungDiagram} (a : Tableau n α)
    (t : Tableau n μ) (shape : α = source r) (support : Shape.Both (source r) μ) :
    ∀ p, 0 < signedMultiplicity a t p := by
  subst α
  exact fun p => (support p).2 _ a t

attribute [local irreducible] signedMultiplicity in
theorem signed_high {n : ℕ} (hn : 65 ≤ n) (hm : parityIndex n = 12)
    (tiles : TilesSupport hn) (columns : ColumnsSupport (armRadius n))
    (rows : RowsSupport (armRadius n))
    (μ : YoungDiagram) (t : Tableau n μ) (H : (2,0) ∈ μ) (N : (1,1) ∈ μ)
    (high : 2*parityIndex n+4 ≤ rowPrefix μ 4) :
    ∀ p, 0 < signedMultiplicity (largeTableau n hn) t p := by
  obtain ⟨ru,area⟩ := twelve_dimensions hn hm t
  rw [hm] at high
  obtain T|D|W := high_layout ru area H N high
  · exact tiles μ t T
  · exact use_both _ t (prescribed_source hn hm) (columns μ D)
  · exact use_both _ t (prescribed_source hn hm)
      (rows μ (by rw [staircase_card];exact area) W)

attribute [local irreducible] signedMultiplicity in
theorem optimal_of_high_support {n : ℕ} (hn : 65 ≤ n) (hm : parityIndex n = 12)
    (reduce : (∀ (μ : YoungDiagram) (t : Tableau n μ), (2,0) ∈ μ → (1,1) ∈ μ →
        2*parityIndex n+4 ≤ rowPrefix μ 4 →
        ∀ p, 0 < signedMultiplicity (largeTableau n hn) t p) →
      OptimalSplitSource (largeTableau n hn))
    (tiles : TilesSupport hn) (columns : ColumnsSupport (armRadius n))
    (rows : RowsSupport (armRadius n)) :
    OptimalSplitSource (largeTableau n hn) :=
  reduce (signed_high hn hm tiles columns rows)

#print axioms signed_high
#print axioms optimal_of_high_support
end
end KiwiLean.S0047.TwelveResidual
