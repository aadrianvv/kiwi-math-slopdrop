import KiwiLean.S0047.EnlargedTenPairActual

/-! Only the two highest radii and at most eleven rows can still require
a separate argument at index ten. -/
namespace KiwiLean.S0047.TenWide
noncomputable section
open OAI.Saxl Adaptive Marked YoungDiagram ShortTail TwelveResidual Shape Shape.ArmPacket

def Last (μ : YoungDiagram) (r : ℕ) : Prop :=
  Second μ r ∧ 16 ≤ r ∧ r ≤ 17 ∧ 8 ≤ μ.colLen 5 ∧
  μ.colLen 0 ≤ 11 ∧ μ.colLen 1 ≤ 9 ∧ (r = 16 → μ.colLen 0 ≤ 9)

theorem second_or_last {r : ℕ} {μ : YoungDiagram} (ru : r ≤ 17)
    (size : μ.card = 55+2*r) (H : (2,0) ∈ μ) (N : (1,1) ∈ μ)
    (S : Second μ r) :
    Both (enlarged 10 (r/2) (1+r%2) (by decide) (by omega)) μ ∨ Last μ r := by
  by_cases small : μ.colLen 5 ≤ 7
  · exact .inl (PairCuts.six_seven ru size H N S small)
  have lack := S.2.2.2.2.2.2.2
  change (μ.colLen 0-2)/2+((μ.colLen 1-2)/2+((μ.colLen 2-2)/2+
    ((μ.colLen 3-2)/2+((μ.colLen 4-2)/2+0)))) < r at lack
  have A := μ.colLen_anti 0 1 (by decide)
  have B := μ.colLen_anti 1 5 (by decide)
  have C := μ.colLen_anti 2 5 (by decide)
  have D := μ.colLen_anti 3 5 (by decide)
  have E := μ.colLen_anti 4 5 (by decide)
  exact .inr ⟨S,by omega,ru,by omega,by omega,by omega,by omega⟩

attribute [local irreducible] signedMultiplicity in
theorem ten_signed_or_last {n : ℕ} (hn : 65 ≤ n) (hm : parityIndex n = 10)
    {μ : YoungDiagram} (t : Tableau n μ) (H : (2,0) ∈ μ) (N : (1,1) ∈ μ)
    (high : 2*parityIndex n+4 ≤ rowPrefix μ 4) :
    (∀ p, 0 < signedMultiplicity (largeTableau n hn) t p) ∨ Last μ (armRadius n) := by
  obtain S|L := ten_signed_or_second hn hm t H N high
  · exact Or.inl S
  have W := (index_radius_window hn).2 (by rw [hm])
  have A := index_decomposition hn
  rw [hm] at W A
  have size : μ.card = 55+2*armRadius n :=
    (show μ.card = n by simpa using (Fintype.card_congr t).symm).trans A
  obtain B|D := second_or_last (by omega) size H N L
  · have E : largeDiagram n hn =
        enlarged 10 (armRadius n/2) (1+armRadius n%2) (by decide) (by omega) := by
      unfold largeDiagram
      congr 1
    rw [←E] at B
    exact Or.inl (fun p => (B p).2 _ _ t)
  exact Or.inr D

theorem optimal_through_fifteen {n : ℕ} (hn : 65 ≤ n) (hm : parityIndex n = 10)
    (small : armRadius n ≤ 15) : OptimalSplitSource (largeTableau n hn) := by
  apply optimal_of_high_nonhooks n hn
  intro μ t H N high
  exact (ten_signed_or_last hn hm t H N high).resolve_right (fun L => by
    have := L.2.1
    omega)

#print axioms second_or_last
#print axioms ten_signed_or_last
#print axioms optimal_through_fifteen
end
end KiwiLean.S0047.TenWide
