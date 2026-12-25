import KiwiLean.S0047.EnlargedShortSignedRows
import KiwiLean.S0047.EnlargedTenShortCorner

/-! No geometric or physical transfer assumptions at index twelve.
At ten, a failure must lie in the depth-two or depth-three short corner.
All necessary cyclic levels are supplied by eight and nine. -/
namespace KiwiLean.S0047
noncomputable section
open OAI.Saxl Shape Shape.ArmPacket

namespace TwelveResidual
attribute [local irreducible] signedMultiplicity in
theorem high_of_bases {n : ℕ} (hn : 65 ≤ n) (hm : parityIndex n = 12)
    (eight : Cut.CyclicRegularLevel 8) (nine : Cut.CyclicRegularLevel 9)
    (seeds : ShortArmSeeds)
    (μ : YoungDiagram) (t : Tableau n μ) (H : (2,0) ∈ μ) (N : (1,1) ∈ μ)
    (high : 2*parityIndex n+4 ≤ rowPrefix μ 4) :
    ∀ p, 0 < signedMultiplicity (largeTableau n hn) t p :=
  signed_high hn hm (tiles_of_level hn hm (Cut.regular_from_eight_nine eight nine 10 (by decide)))
    (columns_of_levels _ eight nine seeds) (rows_of_seeds _ seeds) μ t H N high

attribute [local irreducible] signedMultiplicity in
theorem optimal_of_bases {n : ℕ} (hn : 65 ≤ n) (hm : parityIndex n = 12)
    (eight : Cut.CyclicRegularLevel 8) (nine : Cut.CyclicRegularLevel 9)
    (seeds : ShortArmSeeds)
    (reduce : (∀ (μ : YoungDiagram) (t : Tableau n μ), (2,0) ∈ μ → (1,1) ∈ μ →
        2*parityIndex n+4 ≤ rowPrefix μ 4 →
        ∀ p, 0 < signedMultiplicity (largeTableau n hn) t p) →
      OptimalSplitSource (largeTableau n hn)) :
    OptimalSplitSource (largeTableau n hn) :=
  reduce (high_of_bases hn hm eight nine seeds)

#print axioms high_of_bases
#print axioms optimal_of_bases
end TwelveResidual

namespace TenWide
attribute [local irreducible] signedMultiplicity in
theorem high_or_short {n : ℕ} (hn : 65 ≤ n) (hm : parityIndex n = 10)
    (eight : Cut.CyclicRegularLevel 8) (seeds : ShortArmSeeds)
    {μ : YoungDiagram} (t : Tableau n μ) (H : (2,0) ∈ μ) (N : (1,1) ∈ μ)
    (high : 2*parityIndex n+4 ≤ rowPrefix μ 4) :
    (∀ p, 0 < signedMultiplicity (largeTableau n hn) t p) ∨ ShortCorner μ (armRadius n) := by
  let r := armRadius n
  have E : largeDiagram n hn = enlarged 10 (r/2) (1+r%2) (by decide) (by omega) := by
    unfold largeDiagram
    congr 1
  have use_both (B : Both (enlarged 10 (r/2) (1+r%2) (by decide) (by omega)) μ) :
      ∀ p, 0 < signedMultiplicity (largeTableau n hn) t p := by
    have B' : Both (largeDiagram n hn) μ := E.symm ▸ B
    exact fun p => (B' p).2 _ _ t
  obtain S|D|R := signed_or_small hn hm eight t H N high
  · exact Or.inl S
  · exact Or.inl (use_both (direct_of_level eight seeds D))
  have W := (index_radius_window hn).2 (by rw [hm])
  have A := index_decomposition hn
  rw [hm] at W A
  change n = 55+2*armRadius n at A
  have size : μ.card = 55+2*armRadius n :=
    (show μ.card = n by simpa using (Fintype.card_congr t).symm).trans A
  obtain Y|C := rows_or_short (by omega) (by omega) size R
  · exact Or.inl (use_both (rows_of_seeds seeds size Y))
  · exact Or.inr C

attribute [local irreducible] signedMultiplicity in
theorem wide_of_bases {n : ℕ} (hn : 65 ≤ n) (hm : parityIndex n = 10)
    (eight : Cut.CyclicRegularLevel 8) (seeds : ShortArmSeeds)
    {μ : YoungDiagram} (t : Tableau n μ) (H : (2,0) ∈ μ) (N : (1,1) ∈ μ)
    (high : 2*parityIndex n+4 ≤ rowPrefix μ 4) (width : 19 ≤ μ.rowLen 0) :
    ∀ p, 0 < signedMultiplicity (largeTableau n hn) t p :=
  (high_or_short hn hm eight seeds t H N high).resolve_right (fun L => by
    have := L.1.1
    omega)

#print axioms high_or_short
#print axioms wide_of_bases
end TenWide
end
end KiwiLean.S0047
