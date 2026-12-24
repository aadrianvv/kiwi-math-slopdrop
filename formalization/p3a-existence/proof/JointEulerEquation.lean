import ExactEulerEquation
import JointEulerNumerator
namespace KiwiLean.P3a
open PowerSeries Polynomial ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius

theorem formal_unit_dirichlet_reduction {ι : Type*} [Fintype ι]
    (w : ι → ℕ) (hw : ∀ i, 0<w i) (R : ℤ[X]) (hR : R.coeff 0=1)
    (B : PowerSeries ℤ) (hB : PowerSeries.constantCoeff B=1)
    (E : Multiset (ℕ×ℤ)) (hE : ∀ a∈E, 0<a.1)
    (hprod : (E.map formalEulerFactor).prod = polyFormalUnit R hR / binomialFormalUnit 1)
    (hF : (1-PowerSeries.X)*(∏ i, PowerSeries.expand (w i) (hw i).ne' B) = (R : PowerSeries ℤ)) :
      (∑ i, divisorDelta (w i) (hw i).ne' (w i)) *
        (logArithmetic (formalUnitOfSeries B hB) * μ) =
          (E.attach.map (fun a => (a.val.2 : ℤ) •
            divisorDelta a.val.1 (hE a.val a.2).ne' (-(a.val.1 : ℤ)))).sum := by
  apply weighted_log_dirichlet w hw _ E hE
  rw [hprod]
  apply (mul_right_injective (binomialFormalUnit 1))
  dsimp only
  rw [mul_comm (binomialFormalUnit 1) (polyFormalUnit R hR / binomialFormalUnit 1), div_mul_cancel]
  apply Units.ext
  rw [Units.val_mul, Units.coe_prod]
  simp only [Units.coe_map, coe_formalUnitOfSeries,
    coe_polyFormalUnit, binomialFormalUnit_val 1 Nat.one_pos, pow_one]
  exact hF

theorem formal_unit_Euler_equation {ι : Type*} [Fintype ι]
    (w : ι → ℕ) (hw : ∀ i, 0<w i) (R : ℤ[X]) (hR : R.coeff 0=1)
    (B : PowerSeries ℤ) (hB : PowerSeries.constantCoeff B=1)
    (E : Multiset (ℕ×ℤ)) (hE : ∀ a∈E, 0<a.1)
    (hprod : (E.map formalEulerFactor).prod = polyFormalUnit R hR / binomialFormalUnit 1)
    (hF : (1-PowerSeries.X)*(∏ i, PowerSeries.expand (w i) (hw i).ne' B) = (R : PowerSeries ℤ)) :
      (∑ i, divisorDelta (w i) (hw i).ne' 1) * integralEulerExponent (formalUnitOfSeries B hB) =
        (E.attach.map (fun a =>
          divisorDelta a.val.1 (hE a.val a.2).ne' a.val.2)).sum := by
  have H := formal_unit_dirichlet_reduction w hw R hR B hB E hE hprod hF
  let u := formalUnitOfSeries B hB
  have hu : PowerSeries.constantCoeff (u : PowerSeries ℤ) = 1 := by rw [coe_formalUnitOfSeries,hB]
  apply scaleArithmetic_injective
  rw [scaleArithmetic_mul, scale_integralEulerExponent u hu]
  have hL : scaleArithmetic (∑ i, divisorDelta (w i) (hw i).ne' 1) =
      ∑ i, divisorDelta (w i) (hw i).ne' (w i) := by
    change scaleArithmeticAddHom _ = _
    rw [map_sum]
    simp only [scaleArithmeticAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, scale_divisorDelta, mul_one]
  rw [hL,mul_neg,H]
  change -((E.attach.map _).sum) = scaleArithmeticAddHom _
  rw [map_multiset_sum, ← Multiset.sum_map_neg,Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro a _
  change -(a.val.2 • divisorDelta a.val.1 (hE a.val a.2).ne' (-(a.val.1:ℤ))) =
    scaleArithmetic (divisorDelta a.val.1 (hE a.val a.2).ne' a.val.2)
  rw [delta_zsmul,delta_neg, scale_divisorDelta]
  congr 2
  ring

#print axioms formal_unit_Euler_equation
end KiwiLean.P3a
