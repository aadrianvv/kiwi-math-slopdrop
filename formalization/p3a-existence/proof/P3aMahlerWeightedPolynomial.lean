import ExactFormalReduction
import Mathlib.Algebra.Polynomial.Expand

namespace KiwiLean.P3a
open PowerSeries Polynomial
open scoped BigOperators Classical

theorem powerSeries_expand_comm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (G : ℤ⟦X⟧) :
    PowerSeries.expand a ha (PowerSeries.expand b hb G) =
      PowerSeries.expand b hb (PowerSeries.expand a ha G) := by
  rw [←PowerSeries.expand_mul a ha b hb,←PowerSeries.expand_mul b hb a ha]
  simp only [Nat.mul_comm]

/-- Cancel the common formal-series factor to recover the exact polynomial
form of the weighted ratio, without passing to a limit. -/
theorem weighted_mahler_polynomial_cross {ι : Type*} [Fintype ι]
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) {β : ℕ} (hβ : β ≠ 0)
    (F G : ℤ⟦X⟧) (M K Q : ℤ[X]) (hG0 : PowerSeries.constantCoeff G = 1)
    (hF : F=(M:ℤ⟦X⟧)*G) (hG : G=(K:ℤ⟦X⟧)*PowerSeries.expand β hβ G)
    (hQ : (1-PowerSeries.X)*(∏ i,PowerSeries.expand (w i) (hw i).ne' F)=(Q:ℤ⟦X⟧)) :
    (1-Polynomial.X^β)*Q*(∏ i,Polynomial.expand ℤ (w i) (Polynomial.expand ℤ β M)) =
      (1-Polynomial.X)*Polynomial.expand ℤ β Q*(∏ i,Polynomial.expand ℤ (w i) (M*K)) := by
  let B : ℤ⟦X⟧ := ∏ i, PowerSeries.expand (w i) (hw i).ne' (PowerSeries.expand β hβ G)
  let U : ℤ⟦X⟧ := ∏ i, PowerSeries.expand (w i) (hw i).ne' ((M*K:ℤ[X]):ℤ⟦X⟧)
  let V : ℤ⟦X⟧ := ∏ i, PowerSeries.expand (w i) (hw i).ne' (PowerSeries.expand β hβ (M:ℤ⟦X⟧))
  have nB : B ≠ 0 := by
    intro he
    have H := congrArg (PowerSeries.constantCoeff (R := ℤ)) he
    simp [B,hG0] at H
  have E1 : (Q:ℤ⟦X⟧) = (1-PowerSeries.X)*U*B := by
    rw [←hQ,hF]
    have he (i : ι) :
        PowerSeries.expand (w i) (hw i).ne' ((M:ℤ⟦X⟧)*G) =
        PowerSeries.expand (w i) (hw i).ne' ((M*K:ℤ[X]):ℤ⟦X⟧) *
          PowerSeries.expand (w i) (hw i).ne' (PowerSeries.expand β hβ G) := by
      conv_lhs => arg 2; arg 2; rw [hG]
      rw [←mul_assoc, ←Polynomial.coe_mul, map_mul]
    simp_rw [he,Finset.prod_mul_distrib]
    change (1-PowerSeries.X)*(U*B) = _
    ring
  have E2 : PowerSeries.expand β hβ (Q:ℤ⟦X⟧) = (1-PowerSeries.X^β)*V*B := by
    rw [←hQ,map_mul,map_sub,map_one,PowerSeries.expand_X,map_prod,hF]
    have he (i : ι) :
        PowerSeries.expand β hβ (PowerSeries.expand (w i) (hw i).ne' ((M:ℤ⟦X⟧)*G)) =
        PowerSeries.expand (w i) (hw i).ne' (PowerSeries.expand β hβ (M:ℤ⟦X⟧)) *
          PowerSeries.expand (w i) (hw i).ne' (PowerSeries.expand β hβ G) := by
      rw [powerSeries_expand_comm hβ (hw i).ne',map_mul,map_mul]
    simp_rw [he,Finset.prod_mul_distrib]
    change (1-PowerSeries.X^β)*(V*B) = _
    ring
  have C : (1-PowerSeries.X^β)*(Q:ℤ⟦X⟧)*V =
      (1-PowerSeries.X)*PowerSeries.expand β hβ (Q:ℤ⟦X⟧)*U := by
    apply mul_right_cancel₀ nB
    rw [E2,E1]
    ring
  apply Polynomial.coe_injective
  change Polynomial.coeToPowerSeries.ringHom _ = Polynomial.coeToPowerSeries.ringHom _
  simp only [map_mul,map_sub,map_one,map_pow,map_prod,Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_X,Polynomial.expand_eq_comp_X_pow]
  have H (i : ι) (P : ℤ[X]) :
      ((P.comp (Polynomial.X^(w i)) : ℤ[X]):ℤ⟦X⟧) = PowerSeries.expand (w i) (hw i).ne' (P:ℤ⟦X⟧) :=
    (poly_coe_expand P (hw i).ne').symm
  simp only [H,←poly_coe_expand _ hβ]
  simpa only [V,U,Polynomial.coe_mul,map_mul] using C

#print axioms weighted_mahler_polynomial_cross
end KiwiLean.P3a
