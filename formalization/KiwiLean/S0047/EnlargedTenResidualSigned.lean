import KiwiLean.S0047.EnlargedShortSignedHigh
import KiwiLean.S0047.EnlargedTenFifthRow
import KiwiLean.S0047.EnlargedTenFiveSigned

/-! All remaining high targets have a large central rectangle.
In particular the first two radii at index ten are exhausted. -/
namespace KiwiLean.S0047.TenWide
noncomputable section
open OAI.Saxl Adaptive Marked YoungDiagram Shape Shape.ArmPacket

def Residual (μ : YoungDiagram) (r : ℕ) : Prop :=
  Corner μ r ∧ 7 ≤ r ∧ 6 ≤ μ.rowLen 4 ∧
    ((9 ≤ r ∧ 19 ≤ rowPrefix μ 2 ∧ rowPrefix μ.transpose 5 ≤ 2*r+13 ∧
      6 ≤ μ.colLen 5 ∧ μ.colLen 5 ≤ 9 ∧ (rowPrefix μ 2 ≤ 23 → 7 ≤ μ.colLen 5)) ∨
     (rowPrefix μ 2 ≤ 18 ∧ 19 ≤ rowPrefix μ 3 ∧
      μ.colLen 0+μ.colLen 1+μ.colLen 2 ≤ 2*r+10 ∧ 8 ≤ μ.colLen 3 ∧ 6 ≤ μ.colLen 4 ∧
      7 ≤ μ.rowLen 4 ∧ μ.rowLen 1 ≤ 9 ∧ μ.rowLen 0 ≤ 11))

attribute [local irreducible] signedMultiplicity in
theorem signed_or_residual {n : ℕ} (hn : 65 ≤ n) (hm : parityIndex n = 10)
    (eight : Cut.CyclicRegularLevel 8) (seeds : ShortArmSeeds)
    {μ : YoungDiagram} (t : Tableau n μ) (H : (2,0) ∈ μ) (N : (1,1) ∈ μ)
    (high : 2*parityIndex n+4 ≤ rowPrefix μ 4) :
    (∀ p, 0 < signedMultiplicity (largeTableau n hn) t p) ∨ Residual μ (armRadius n) := by
  let r := armRadius n
  have E : largeDiagram n hn = enlarged 10 (r/2) (1+r%2) (by decide) (by omega) := by
    unfold largeDiagram
    congr 1
  have use_both (B : Both (enlarged 10 (r/2) (1+r%2) (by decide) (by omega)) μ) :
      ∀ p, 0 < signedMultiplicity (largeTableau n hn) t p := by
    have B' : Both (largeDiagram n hn) μ := E.symm ▸ B
    exact fun p => (B' p).2 _ _ t
  have W := (index_radius_window hn).2 (by rw [hm])
  have A := index_decomposition hn
  rw [hm] at W A
  change n = 55+2*armRadius n at A
  have size : μ.card = 55+2*armRadius n :=
    (show μ.card = n by simpa using (Fintype.card_congr t).symm).trans A
  obtain S|⟨C,⟨X,P,L,J⟩|⟨X,Y,P,L,J,B,U,T⟩⟩ := high_or_short hn hm eight seeds t H N high
  · exact Or.inl S
  · by_cases short : μ.colLen 5 ≤ 5
    · exact Or.inl (use_both (five_signed eight seeds (by omega) (by omega) size H N P L short))
    have R := last_row_bound μ.transpose 5
    rw [rowLen_transpose] at R
    have cell : (4,5) ∈ μ := mem_iff_lt_colLen.mpr (by omega)
    exact Or.inr ⟨C,by omega,mem_iff_lt_rowLen.mp cell,Or.inl ⟨by omega,X,P,by omega,by omega,J⟩⟩
  · have R := μ.colLen_anti 0 3 (by decide)
    have R₁ := μ.colLen_anti 1 3 (by decide)
    have R₂ := μ.colLen_anti 2 3 (by decide)
    by_cases small : μ.rowLen 4 ≤ 6
    · exact Or.inl (use_both (rows_of_seeds seeds size
        (fifth_row (by omega) (by omega) size (by omega) X B small)))
    exact Or.inr ⟨C,by omega,by omega,Or.inr ⟨X,Y,P,L,J,by omega,U,T⟩⟩

attribute [local irreducible] signedMultiplicity in
theorem high_small_radius {n : ℕ} (hn : 65 ≤ n) (hm : parityIndex n = 10)
    (eight : Cut.CyclicRegularLevel 8) (seeds : ShortArmSeeds)
    (small : armRadius n ≤ 6) (μ : YoungDiagram) (t : Tableau n μ)
    (H : (2,0) ∈ μ) (N : (1,1) ∈ μ) (high : 2*parityIndex n+4 ≤ rowPrefix μ 4) :
    ∀ p, 0 < signedMultiplicity (largeTableau n hn) t p :=
  (signed_or_residual hn hm eight seeds t H N high).resolve_right (fun L => by
    have := L.2.1
    omega)

#print axioms signed_or_residual
#print axioms high_small_radius
end
end KiwiLean.S0047.TenWide
