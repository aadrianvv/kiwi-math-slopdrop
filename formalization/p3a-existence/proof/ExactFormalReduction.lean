import ZeroFreeAnalyticQuotient
namespace KiwiLean.P3a
open Polynomial
open scoped BigOperators

/-- Evaluate a specified formal numerator, without replacing it by another
witness, so the analytic and integral power-series reductions use the same polynomial. -/
theorem analytic_product_of_given_series {ι : Type*} [Fintype ι] {w : ι → ℕ}
    (hw : ∀ i, 0 < w i) (A : Set ℕ) {Q : ℤ[X]}
    (hP : (1-PowerSeries.X)*(∏ i,PowerSeries.expand (w i) (hw i).ne'
      (characteristicSeries A)) = (Q : PowerSeries ℤ)) :
    ∀ z : ℂ, ‖z‖<1 →
      (1-z)*(∏ i,evalAbsSeries (characteristicSeries A) (z^(w i))) =
        Q.eval₂ (Int.castRingHom ℂ) z := by
  intro z hz
  let P (i : ι) := PowerSeries.expand (w i) (hw i).ne' (characteristicSeries A)
  have H := evalAbsSeries_prod P Finset.univ z
    (fun i _=>evalTerm_expand_characteristic_summable A (w i) (hw i).ne' z hz)
  have B := evalAbsSeries_poly ((1-Polynomial.X):Polynomial ℤ) z
  have eq : (((1-Polynomial.X):Polynomial ℤ):PowerSeries ℤ)=1-PowerSeries.X := by simp
  rw [eq] at B
  have B' : evalAbsSeries (1-PowerSeries.X) z=1-z := by simpa using B.2
  have L := (evalAbsSeries_mul (1-PowerSeries.X) (∏ i,P i) z B.1 H.1).2
  change (1-PowerSeries.X)*(∏ i,P i)=(Q:PowerSeries ℤ) at hP
  rw [hP,(evalAbsSeries_poly Q z).2,B',H.2] at L
  simp only [P,evalAbsSeries_expand] at L
  exact L.symm

theorem poly_coe_expand (U : ℤ[X]) {k : ℕ} (hk : k ≠ 0) :
    PowerSeries.expand k hk (U : PowerSeries ℤ) = ((U.comp (X^k) : ℤ[X]) : PowerSeries ℤ) := by
  induction U using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp,hp,hq]
  | monomial n a =>
    rw [Polynomial.coe_monomial, PowerSeries.expand_monomial, monomial_comp, ← pow_mul,
      C_mul_X_pow_eq_monomial, Polynomial.coe_monomial]

theorem normalized_integral_formal_quotient {ι : Type*} [Fintype ι]
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) (A : Set ℕ) (hA : 0 ∈ A)
    (U Q R : ℤ[X]) (hU : U.coeff 0 = 1)
    (hQ : Q = (∏ i, U.comp (X^w i)) * R)
    (hseries : (1-PowerSeries.X)*(∏ i, PowerSeries.expand (w i) (hw i).ne'
      (characteristicSeries A)) = (Q : PowerSeries ℤ)) :
    ∃ B : PowerSeries ℤ, PowerSeries.constantCoeff B = 1 ∧
      characteristicSeries A = (U : PowerSeries ℤ) * B ∧
      (1-PowerSeries.X)*(∏ i, PowerSeries.expand (w i) (hw i).ne' B) = (R : PowerSeries ℤ) := by
  let V := PowerSeries.invOfUnit (U : PowerSeries ℤ) 1
  let B := V * characteristicSeries A
  have hV : (U : PowerSeries ℤ) * V = 1 := PowerSeries.mul_invOfUnit _ _
    (by simpa only [Polynomial.constantCoeff_coe, Units.val_one] using hU)
  have he : characteristicSeries A = (U : PowerSeries ℤ) * B := by rw [show B = V * _ by rfl, ← mul_assoc, hV, one_mul]
  have hca : PowerSeries.constantCoeff (characteristicSeries A) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    classical
    simp [characteristicSeries,hA]
  have hbc : PowerSeries.constantCoeff B = 1 := by
    have H := congrArg PowerSeries.constantCoeff he
    simpa only [hca, map_mul, Polynomial.constantCoeff_coe, hU, one_mul] using H.symm
  refine ⟨B,hbc,he,?_⟩
  let D : PowerSeries ℤ := ∏ i, PowerSeries.expand (w i) (hw i).ne' (U : PowerSeries ℤ)
  have hd : D ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _ H
    have E := congrArg PowerSeries.constantCoeff H
    simp only [PowerSeries.constantCoeff_expand, Polynomial.constantCoeff_coe, hU, map_zero] at E
    exact one_ne_zero E
  have hdp : D = ((∏ i, U.comp (X^w i) : ℤ[X]) : PowerSeries ℤ) := by
    change D = (Polynomial.coeToPowerSeries.ringHom (R:=ℤ)) (∏ i, U.comp (X^w i))
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ => poly_coe_expand U (hw i).ne'
  rw [hQ, Polynomial.coe_mul, ← hdp] at hseries
  have hh : (∏ i, PowerSeries.expand (w i) (hw i).ne' (characteristicSeries A)) =
    D * ∏ i, PowerSeries.expand (w i) (hw i).ne' B := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← map_mul, ← he]
  rw [hh] at hseries
  apply mul_left_cancel₀ hd
  rw [← hseries]
  ring

#print axioms normalized_integral_formal_quotient
end KiwiLean.P3a
