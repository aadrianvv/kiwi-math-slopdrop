import KiwiLean.S0002.PackedDifferenceEven
import KiwiLean.S0002.PackedSmallFactor
import KiwiLean.S0002.PackedGridAll

/-! The exact full real polynomial identity from 49 checked nonnegative
points, their sign-reflected partners, and actual univariate root counting.
No two-variable giant packed literal is needed. -/
namespace KiwiLean.S0002.PackedFourierIdentityGrid
open PackedQPolynomial PackedQBounds PackedSmallFactor DensePolyCertificate DensePolyInteger OuterPolynomial
set_option exponentiation.threshold 10000000

lemma grid_nonneg (n : ℕ) (hn : n≤48) : DensePolyInteger.eval (n:ℤ) (Bsmall:ℤ) difference=0 := by
  rw [Numerical.eval_difference]
  simpa only [Bsmall,Nat.cast_pow,Nat.cast_ofNat] using packed_grid_nonnegative n hn

lemma grid_shifted (i : Fin 97) : DensePolyInteger.eval ((i.val:ℤ)-48) (Bsmall:ℤ) difference=0 := by
  by_cases h : (48 : ℕ) ≤ i.val
  · let n:=i.val-48
    have hn : n≤48 := by dsimp [n];omega
    have hs : (i.val:ℤ)-48=(n:ℤ) := by dsimp [n];omega
    rw [hs];exact grid_nonneg n hn
  · let n:=48-i.val
    have hn : n≤48 := by dsimp [n];omega
    have hs : (i.val:ℤ)-48=-(n:ℤ) := by dsimp [n];omega
    rw [hs,PackedQSemantic.integer_difference_even];exact grid_nonneg n hn

theorem difference_zero (p q : ℝ) : evalPoly p q difference=0 := by
  have hgrid : ∀ i:Fin 97, DensePolyInteger.eval ((i.val:ℤ)+(-48)) (Bsmall:ℤ) diffSmall=0 := by
    intro i
    have H := grid_shifted i
    rw [←scale_small, DensePolyInteger.poly_scale] at H
    exact (mul_eq_zero.mp (show factor*DensePolyInteger.eval ((i.val:ℤ)+(-48)) (Bsmall:ℤ) diffSmall=0 by simpa only [sub_eq_add_neg] using H)).resolve_left (by decide : factor≠0)
  have H := outer_shifted_grid_real_zero (B:=Bsmall) (by decide) diffSmall 96 (-48) (small_degree (Bsmall:ℤ)) small_mass hgrid p q
  rw [←scale_small,evalPoly_scale,H,mul_zero]

#print axioms difference_zero
end KiwiLean.S0002.PackedFourierIdentityGrid
