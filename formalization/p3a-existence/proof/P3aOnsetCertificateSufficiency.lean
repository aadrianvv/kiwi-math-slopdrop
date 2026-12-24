import MahlerRatioUniqueness
import Mathlib.Algebra.Polynomial.Expand

namespace KiwiLean.P3a
open PowerSeries Polynomial
open scoped BigOperators

private theorem coe_poly_expand_series (Q : ℤ[X]) {k : ℕ} (hk : k ≠ 0) :
    ((Polynomial.expand ℤ k Q : ℤ[X]):ℤ⟦X⟧) = PowerSeries.expand k hk (Q:ℤ⟦X⟧) := by
  ext n
  rw [Polynomial.coeff_coe,Polynomial.coeff_expand (Nat.pos_of_ne_zero hk),
    PowerSeries.coeff_expand,Polynomial.coeff_coe]

private theorem commute_expand_series {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (G : ℤ⟦X⟧) :
    PowerSeries.expand a ha (PowerSeries.expand b hb G) =
      PowerSeries.expand b hb (PowerSeries.expand a ha G) := by
  rw [←PowerSeries.expand_mul a ha b hb,←PowerSeries.expand_mul b hb a ha]
  simp only [Nat.mul_comm]

/-- The finite polynomial cross equation is sufficient as well as necessary:
a constant-one Mahler presentation satisfying it has the proposed numerator. -/
theorem weighted_mahler_polynomial_cross_sufficient {ι : Type*} [Fintype ι]
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) {β : ℕ} (hβ : 1 < β)
    (F G : ℤ⟦X⟧) (M K Q : ℤ[X]) (hM0 : M.coeff 0=1) (hQ0 : Q.coeff 0=1)
    (hG0 : PowerSeries.constantCoeff G=1)
    (hF : F=(M:ℤ⟦X⟧)*G) (hG : G=(K:ℤ⟦X⟧)*PowerSeries.expand β (by omega) G)
    (hcross : (1-Polynomial.X^β)*Q*(∏ i,Polynomial.expand ℤ (w i) (Polynomial.expand ℤ β M)) =
      (1-Polynomial.X)*Polynomial.expand ℤ β Q*(∏ i,Polynomial.expand ℤ (w i) (M*K))) :
    (1-PowerSeries.X)*(∏ i,PowerSeries.expand (w i) (hw i).ne' F)=(Q:ℤ⟦X⟧) := by
  let hb : β ≠ 0 := by omega
  let B : ℤ⟦X⟧ := ∏ i, PowerSeries.expand (w i) (hw i).ne' (PowerSeries.expand β hb G)
  let U : ℤ⟦X⟧ := ∏ i, PowerSeries.expand (w i) (hw i).ne' ((M*K:ℤ[X]):ℤ⟦X⟧)
  let V : ℤ⟦X⟧ := ∏ i, PowerSeries.expand (w i) (hw i).ne' (PowerSeries.expand β hb (M:ℤ⟦X⟧))
  let R : ℤ⟦X⟧ := (1-PowerSeries.X)*(∏ i,PowerSeries.expand (w i) (hw i).ne' F)
  let L : ℤ⟦X⟧ := (1-PowerSeries.X^β)*V
  let J : ℤ⟦X⟧ := (1-PowerSeries.X)*U
  have E1 : R = J*B := by
    unfold R J
    rw [hF]
    have he (i : ι) :
        PowerSeries.expand (w i) (hw i).ne' ((M:ℤ⟦X⟧)*G) =
        PowerSeries.expand (w i) (hw i).ne' ((M*K:ℤ[X]):ℤ⟦X⟧) *
          PowerSeries.expand (w i) (hw i).ne' (PowerSeries.expand β hb G) := by
      conv_lhs => arg 2; arg 2; rw [hG]
      rw [←mul_assoc, ←Polynomial.coe_mul, map_mul]
    simp_rw [he,Finset.prod_mul_distrib]
    change (1-PowerSeries.X)*(U*B) = _
    ring
  have E2 : PowerSeries.expand β hb R = L*B := by
    unfold R L
    rw [map_mul,map_sub,map_one,PowerSeries.expand_X,map_prod,hF]
    have he (i : ι) :
        PowerSeries.expand β hb (PowerSeries.expand (w i) (hw i).ne' ((M:ℤ⟦X⟧)*G)) =
        PowerSeries.expand (w i) (hw i).ne' (PowerSeries.expand β hb (M:ℤ⟦X⟧)) *
          PowerSeries.expand (w i) (hw i).ne' (PowerSeries.expand β hb G) := by
      rw [commute_expand_series hb (hw i).ne',map_mul,map_mul]
    simp_rw [he,Finset.prod_mul_distrib]
    change (1-PowerSeries.X^β)*(V*B) = _
    ring
  have hc : L*(Q:ℤ⟦X⟧) = J*PowerSeries.expand β hb (Q:ℤ⟦X⟧) := by
    have H := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℤ)) hcross
    have Hcoe (i : ι) (P : ℤ[X]) :
        ((Polynomial.expand ℤ (w i) P : ℤ[X]):ℤ⟦X⟧) = PowerSeries.expand (w i) (hw i).ne' (P:ℤ⟦X⟧) :=
      coe_poly_expand_series P (hw i).ne'
    simp only [map_mul,map_sub,map_one,map_pow,map_prod,Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_X,Hcoe,coe_poly_expand_series _ hb] at H
    have HX : (1-PowerSeries.X^β)*(Q:ℤ⟦X⟧)*V =
      (1-PowerSeries.X)*PowerSeries.expand β hb (Q:ℤ⟦X⟧)*U := by
      simpa only [V,U,Polynomial.coe_mul,map_mul] using H
    unfold L J
    convert HX using 1 <;> ring
  have hR0 : PowerSeries.constantCoeff R=1 := by
    simp [R,hF,hG0,hM0]
  have hQc : PowerSeries.constantCoeff (Q:ℤ⟦X⟧)=1 := by
    simpa [←PowerSeries.coeff_zero_eq_constantCoeff,Polynomial.coeff_coe] using hQ0
  change R=(Q:ℤ⟦X⟧)
  apply equal_mahler_cross_ratio hβ R (Q:ℤ⟦X⟧) hR0 hQc
  rw [E2,E1]
  calc
    _ = (J*PowerSeries.expand β hb (Q:ℤ⟦X⟧))*B := by ring
    _ = (Q:ℤ⟦X⟧)*(L*B) := by rw [←hc]; ring

#print axioms weighted_mahler_polynomial_cross_sufficient
end KiwiLean.P3a
