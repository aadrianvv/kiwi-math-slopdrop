import KiwiLean.Wave3_7Residues
import KiwiLean.Wave3_7Pivot
import KiwiLean.Wave3_7Divisors

/-! Packages of actual wedge counts with opposite top divisor coordinates. -/
namespace KiwiLean.Wave3_7
open Finset Polynomial ArithmeticFunction
open scoped Moebius
noncomputable section

/-- The fixed dimension is n+i+2. The count uses n+1 horizontal simplex coordinates,
one height, and i integral fibers. -/
structure CapPackage (n i p : ℕ) where
  a : ℕ
  U : ℕ
  scales : List ℕ
  a_pos : 0<a
  U_pos : 0<U
  scales_pos : ∀ m ∈ scales, 0<m
  ordinary : ℚ[X]
  H : ℕ → ℕ → ℚ
  count_eq : ∀ k, (scales.map fun m =>
    (Nat.card (Wedge (n+1) a p U (m*k) (fun _ : Fin i => 1) (fun _ => 1)) : ℚ)).sum =
    ordinary.eval (k:ℚ) + ∑ j ∈ range (i+1), (k:ℚ)^j*H j (k.gcd p)

private def primitivePoly (n : ℕ) (P : ℚ) (Y : ℚ[X]) : ℚ[X] :=
  ∑ j ∈ range (n+1), C ((preHilbertPoly ℚ n 0).coeff j * P^j / (j+1)) *
    (Polynomial.bernoulli (j+1)).comp Y

private theorem eval_primitivePoly (n : ℕ) (P : ℚ) (Y : ℚ[X]) (k : ℚ) :
    (primitivePoly n P Y).eval k = primitiveValue n P (Y.eval k) := by
  simp [primitivePoly,primitiveValue,eval_finsetSum,eval_comp]

private theorem cap_polynomials (n p U : ℕ) (hp : 2≤p) (hU : 0<U) :
    (∃ Q : ℚ[X], ∀ k, (Nat.card (Cap (n+1) 1 p U k):ℚ) =
      Q.eval (k:ℚ) + capResiduePlus n (p*U) ((k%p:ℕ)/(p:ℚ))) ∧
    (∃ Q : ℚ[X], ∀ k, (Nat.card (Cap (n+1) (p*U-1) p U k):ℚ) =
      Q.eval (k:ℚ) + capResidueMinus n (p*U) ((k%p:ℕ)/(p:ℚ))) := by
  let Y : ℚ[X] := 1 + C ((p:ℚ)⁻¹)*X
  have ey (k : ℕ) : Y.eval (k:ℚ) = 1+(k:ℚ)/p := by simp [Y,div_eq_inv_mul]
  let T := (preHilbertPoly ℚ (n+2) 0).comp (C (U:ℚ)*X)
  have et (k : ℕ) : T.eval (k:ℚ) = ((U*k+(n+2)).choose (n+2):ℚ) := by
    dsimp only [T]
    rw [eval_comp,eval_mul,eval_C,eval_X,← Nat.cast_mul,preHilbertPoly_eq_choose_add_sub ℚ _ (Nat.zero_le _),Nat.sub_zero]
  have hP : 2≤p*U := by nlinarith
  constructor
  · refine ⟨primitivePoly (n+1) (p*U) Y,?_⟩
    intro k
    rw [eval_primitivePoly,ey,positive_cap_formula (n+1) p U k (by omega) hU]
    exact sub_eq_add_neg .. 
  · refine ⟨T+primitivePoly n (p*U) Y-primitivePoly (n+1) (p*U) Y,?_⟩
    intro k
    rw [eval_sub,eval_add,et,eval_primitivePoly,eval_primitivePoly,ey,
      complementary_cap_formula n p U k (by omega) hU hP]
    rfl

private theorem makePackage (n i p a U : ℕ) [NeZero p] (ha : 0<a) (hU : 0<U)
    (Q : ℚ[X]) (f : ℚ → ℚ)
    (hq : ∀ k, (Nat.card (Cap (n+1) a p U k):ℚ) = Q.eval (k:ℚ)+f ((k%p:ℕ)/(p:ℚ))) :
    ∃ (B : CapPackage n i p) (c : ℚ), 0<c ∧ B.U=U ∧ B.a=a ∧
      divisorCoeff p (B.H i) p = c*gridPivot p f := by
  obtain ⟨M,S,H,c,hM,hc,he,hg⟩ := package_grid_coefficients p (n+1) a U i ha hU Q f hq
  refine ⟨⟨a,U,M,ha,hU,hM,S,H,he⟩,c,hc,rfl,rfl,?_⟩
  simp only [divisorCoeff,dvd_refl,ite_true,gridPivot,mul_sum]
  apply sum_congr rfl
  intro q hq'
  rw [hg q hq']
  dsimp only [gridMean]
  ring

/-- The *same* divisor-basis coefficient of the two literal packages has opposite
sign. Both use a common positive U; their cap parameters are exactly 1 and pU−1. -/
theorem signed_cap_packages (n i p : ℕ) (hp : 2≤p) :
    ∃ B₁ B₂ : CapPackage n i p, B₁.U=B₂.U ∧ B₁.a=1 ∧ B₂.a=p*B₁.U-1 ∧
      divisorCoeff p (B₁.H i) p * divisorCoeff p (B₂.H i) p < 0 := by
  let : NeZero p := ⟨by omega⟩
  obtain ⟨U,hU,hs⟩ := cap_opposite_pivots n p hp
  obtain ⟨⟨Q,hQ⟩,⟨R,hR⟩⟩ := cap_polynomials n p U hp hU
  obtain ⟨B,c,hc,hBU,hBa,hB⟩ := makePackage n i p 1 U (by decide) hU Q _ hQ
  have hP : 2≤p*U := by nlinarith
  obtain ⟨D,e,he,hDU,hDa,hD⟩ := makePackage n i p (p*U-1) U (by omega) hU R _ hR
  refine ⟨B,D,hBU.trans hDU.symm,hBa,hBU ▸ hDa,?_⟩
  rw [hB,hD,mul_mul_mul_comm]
  exact mul_neg_of_pos_of_neg (mul_pos hc he) hs

#print axioms signed_cap_packages
end
end KiwiLean.Wave3_7
