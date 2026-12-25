import KiwiLean.S0047.EnlargedTenSmallActual
import KiwiLean.S0047.EnlargedTenOddRows
import KiwiLean.S0047.BaseCover8Closed

/-! Unconditional signed support at ten through radius nine.
At larger radii retain the exact capacity tests of both shifted bands.
An odd depth-three exception must have a fourth column taller than eight. -/
namespace KiwiLean.S0047.TenWide
noncomputable section
open OAI.Saxl Adaptive Marked YoungDiagram Shape Shape.ArmPacket TwelveResidual

def Larger (μ : YoungDiagram) (r : ℕ) : Prop :=
  Residual μ r ∧ 10 ≤ r ∧
    ((19 ≤ rowPrefix μ 2 ∧ 11 ≤ r ∧ roomAt 2 ((List.range 5).map μ.colLen) < r) ∨
     (rowPrefix μ 2 ≤ 18 ∧ (r%2=0 ∨ 9 ≤ μ.colLen 3) ∧
       roomAt 3 ((List.range 3).map μ.colLen) < r))

set_option maxHeartbeats 600000 in
private theorem final_routes {r : ℕ} {μ : YoungDiagram}
    (rp : 9 ≤ r) (ru : r ≤ 17) (size : μ.card = 55+2*r)
    (R : Residual μ r) : Flexible μ r ∨ Rows μ r ∨ Larger μ r := by
  by_cases band : Flexible μ r
  · exact Or.inl band
  obtain ⟨C,_,_,⟨_,X,P,L,U,_⟩|⟨X,Y,P,L,J,_⟩⟩ := show Residual μ r from R
  · have width : rowPrefix μ 1 ≤ 18 := by simpa [rowPrefix] using C.1
    have A := corner_bound (by decide : 0 < 1) width 6
    rw [rowPrefix_succ,rowLen_transpose] at A
    have move : 24 ≤ rowPrefix μ 2 ∨
        19 ≤ rowPrefix μ 2 ∧ 5 ≤ μ.colLen 5 ∧ 4 ≤ μ.colLen 6 := by
      by_cases large : 24 ≤ rowPrefix μ 2
      · exact Or.inl large
      have T := corner_bound (by decide : 0 < 2) (by omega : rowPrefix μ 2 ≤ 23) 6
      rw [rowPrefix_succ,rowLen_transpose] at T
      exact Or.inr ⟨X,by omega,by omega⟩
    have lack : roomAt 2 ((List.range 5).map μ.colLen) < r := by
      by_contra! h
      exact band (shifted (by decide) (by decide) (by decide) (by decide)
        (by omega : 3 ≤ μ.colLen 5) (by omega : 2 ≤ μ.colLen 6) move h)
    have H₀ := μ.colLen_anti 0 5 (by decide)
    have H₁ := μ.colLen_anti 1 5 (by decide)
    have H₂ := μ.colLen_anti 2 5 (by decide)
    have H₃ := μ.colLen_anti 3 5 (by decide)
    have H₄ := μ.colLen_anti 4 5 (by decide)
    have eleven : 11 ≤ r := by
      change (μ.colLen 0-2)/2+((μ.colLen 1-2)/2+((μ.colLen 2-2)/2+
        ((μ.colLen 3-2)/2+((μ.colLen 4-2)/2+0)))) < r at lack
      omega
    exact Or.inr (Or.inr ⟨R,by omega,Or.inl ⟨X,eleven,lack⟩⟩)
  · have lack : roomAt 3 ((List.range 3).map μ.colLen) < r := by
      by_contra! h
      exact band (shifted (by decide) (by decide) (by decide) (by decide)
        (by omega : 3 ≤ μ.colLen 3) (by omega : 2 ≤ μ.colLen 4)
        (Or.inr ⟨Y,by omega,(by omega : 5 ≤ μ.colLen 4)⟩) h)
    by_cases small : r%2=1 ∧ μ.colLen 3 = 8
    · exact Or.inr (Or.inl (odd_rows rp ru small.1 size X P small.2))
    have H₀ := μ.colLen_anti 0 3 (by decide)
    have H₁ := μ.colLen_anti 1 3 (by decide)
    have H₂ := μ.colLen_anti 2 3 (by decide)
    have ten : 10 ≤ r := by
      change (μ.colLen 0-3)/2+((μ.colLen 1-3)/2+((μ.colLen 2-3)/2+0)) < r at lack
      omega
    exact Or.inr (Or.inr ⟨R,ten,Or.inr ⟨X,by omega,lack⟩⟩)

attribute [local irreducible] signedMultiplicity in
theorem ten_signed_or_larger {n : ℕ} (hn : 65 ≤ n) (hm : parityIndex n = 10)
    {μ : YoungDiagram} (t : Tableau n μ) (H : (2,0) ∈ μ) (N : (1,1) ∈ μ)
    (high : 2*parityIndex n+4 ≤ rowPrefix μ 4) :
    (∀ p, 0 < signedMultiplicity (largeTableau n hn) t p) ∨ Larger μ (armRadius n) := by
  obtain S|⟨rp,R⟩ := ten_high_or_larger hn hm BaseCert.verified_regular_8 t H N high
  · exact Or.inl S
  have W := (index_radius_window hn).2 (by rw [hm])
  have A := index_decomposition hn
  rw [hm] at W A
  have size : μ.card = 55+2*armRadius n :=
    (show μ.card = n by simpa using (Fintype.card_congr t).symm).trans A
  obtain B|D|L := final_routes rp (by omega) size R
  · exact Or.inl (signed_band hn hm BaseCert.verified_regular_8 t B)
  · have support := rows_of_seeds checkedShortArmSeeds size D
    have E : largeDiagram n hn =
        enlarged 10 (armRadius n/2) (1+armRadius n%2) (by decide) (by omega) := by
      unfold largeDiagram
      congr 1
    rw [←E] at support
    exact Or.inl (fun p => (support p).2 _ _ t)
  · exact Or.inr L

attribute [local irreducible] signedMultiplicity in
theorem ten_high_through_nine {n : ℕ} (hn : 65 ≤ n) (hm : parityIndex n = 10)
    (small : armRadius n ≤ 9)
    (μ : YoungDiagram) (t : Tableau n μ) (H : (2,0) ∈ μ) (N : (1,1) ∈ μ)
    (high : 2*parityIndex n+4 ≤ rowPrefix μ 4) :
    ∀ p, 0 < signedMultiplicity (largeTableau n hn) t p :=
  (ten_signed_or_larger hn hm t H N high).resolve_right (fun L => by
    have := L.2.1
    omega)

#print axioms ten_signed_or_larger
#print axioms ten_high_through_nine
end
end KiwiLean.S0047.TenWide
