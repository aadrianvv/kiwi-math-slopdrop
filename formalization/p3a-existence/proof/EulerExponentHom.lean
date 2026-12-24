import BoundedActualEuler

namespace KiwiLean.P3a
open PowerSeries ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta
set_option maxHeartbeats 1300000

theorem normalized_unit_div_constant (u v : (PowerSeries ℤ)ˣ)
    (hu : PowerSeries.constantCoeff (u:PowerSeries ℤ)=1)
    (hv : PowerSeries.constantCoeff (v:PowerSeries ℤ)=1) :
    PowerSeries.constantCoeff (↑(u/v):PowerSeries ℤ)=1 := by
  have H := congrArg (PowerSeries.constantCoeff (R:=ℤ))
    (show (v:PowerSeries ℤ)*((v⁻¹:(PowerSeries ℤ)ˣ):PowerSeries ℤ)=1 from v.mul_inv)
  rw [map_mul,hv,one_mul,map_one] at H
  rw [div_eq_mul_inv,Units.val_mul,map_mul,hu,H,mul_one]

theorem normalized_euler_exponent_div (u v : (PowerSeries ℤ)ˣ)
    (hu : PowerSeries.constantCoeff (u:PowerSeries ℤ)=1)
    (hv : PowerSeries.constantCoeff (v:PowerSeries ℤ)=1) :
    integralEulerExponent (u/v) = integralEulerExponent u - integralEulerExponent v := by
  apply scaleArithmetic_injective
  change _ = scaleArithmeticAddHom (integralEulerExponent u - integralEulerExponent v)
  rw [map_sub]
  change _ = scaleArithmetic (integralEulerExponent u) - scaleArithmetic (integralEulerExponent v)
  rw [scale_integralEulerExponent _ (normalized_unit_div_constant u v hu hv),
    scale_integralEulerExponent _ hu,scale_integralEulerExponent _ hv]
  have H := congrArg Multiplicative.toAdd (map_div logArithmeticHom u v)
  change logArithmetic (u/v)=logArithmetic u-logArithmetic v at H
  rw [H,sub_mul]
  abel

theorem normalized_euler_exponent_expand (u : (PowerSeries ℤ)ˣ)
    (hu : PowerSeries.constantCoeff (u:PowerSeries ℤ)=1) (k : ℕ) (hk : k≠0) :
    integralEulerExponent (Units.map (PowerSeries.expand k hk (R:=ℤ)).toMonoidHom u) =
      divisorDelta k hk 1 * integralEulerExponent u := by
  have H : PowerSeries.constantCoeff (↑(Units.map (PowerSeries.expand k hk (R:=ℤ)).toMonoidHom u):PowerSeries ℤ)=1 := by
    change PowerSeries.constantCoeff (PowerSeries.expand k hk (u:PowerSeries ℤ)) = 1
    rwa [PowerSeries.constantCoeff_expand]
  apply scaleArithmetic_injective
  rw [scale_integralEulerExponent _ H,logArithmetic_expand,scaleArithmetic_mul,
    scale_divisorDelta,mul_one,scale_integralEulerExponent _ hu,mul_neg,mul_assoc]

theorem normalized_euler_exponent_injective (u v : (PowerSeries ℤ)ˣ)
    (hu : PowerSeries.constantCoeff (u:PowerSeries ℤ)=1)
    (hv : PowerSeries.constantCoeff (v:PowerSeries ℤ)=1)
    (h : integralEulerExponent u = integralEulerExponent v) : u=v := by
  have H := congrArg scaleArithmetic h
  rw [scale_integralEulerExponent _ hu,scale_integralEulerExponent _ hv] at H
  have H' := congrArg (fun a : ArithmeticFunction ℤ => a * (ζ : ArithmeticFunction ℤ))
    (neg_injective H)
  simp only [mul_assoc,moebius_mul_coe_zeta,mul_one] at H'
  let a := u/v
  have hL : logArithmetic a=0 := by
    have H := congrArg Multiplicative.toAdd (map_div logArithmeticHom u v)
    change logArithmetic a=logArithmetic u-logArithmetic v at H
    rw [H,H',sub_self]
  have hder : formalLogDerivative a=0 := by
    ext n
    exact DFunLike.congr_fun hL n
  unfold formalLogDerivative at hder
  have hX : (X:PowerSeries ℤ)≠0 := X_ne_zero
  have h0 := (mul_eq_zero.mp hder).resolve_right (Units.ne_zero a⁻¹)
  have hz : derivative (a:PowerSeries ℤ)=0 := (mul_eq_zero.mp h0).resolve_left hX
  have ha : a=1 := by
    apply Units.ext
    ext n
    cases n with
    | zero => simpa [PowerSeries.coeff_zero_eq_constantCoeff,a] using normalized_unit_div_constant u v hu hv
    | succ n =>
      have H := congrArg (PowerSeries.coeff (R:=ℤ) n) hz
      rw [coeff_derivative,_root_.map_zero] at H
      have hN : ((n:ℤ)+1) ≠ 0 := by positivity
      have he := (mul_eq_zero.mp H).resolve_right hN
      simpa only [Units.val_one,PowerSeries.coeff_one,ite_eq_right (Nat.succ_ne_zero n)] using he
  exact div_eq_one.mp ha

theorem normalized_euler_exponents_of_finite_product
    (E : Multiset (ℕ×ℤ)) (hE : ∀ a∈E,0<a.1)
    (hP : PowerSeries.constantCoeff (↑(E.map formalEulerFactor).prod : PowerSeries ℤ) = 1) :
    integralEulerExponent (E.map formalEulerFactor).prod = eulerPacket E hE := by
  apply scaleArithmetic_injective
  rw [scale_integralEulerExponent _ hP,logMobius_packet E hE]
  change -((E.attach.map _).sum) = scaleArithmeticAddHom _
  rw [eulerPacket,map_multiset_sum,←Multiset.sum_map_neg,Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro a _
  change -(a.val.2 • divisorDelta a.val.1 (hE a.val a.2).ne' (-(a.val.1:ℤ))) =
    scaleArithmetic (divisorDelta a.val.1 (hE a.val a.2).ne' a.val.2)
  rw [delta_zsmul,delta_neg,scale_divisorDelta]
  congr 2
  ring

#print axioms normalized_euler_exponent_injective
#print axioms normalized_euler_exponent_expand
end KiwiLean.P3a
