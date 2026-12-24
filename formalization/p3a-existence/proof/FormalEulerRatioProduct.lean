import EulerRatioFinitePacket
import EulerExponentHom

namespace KiwiLean.P3a
open PowerSeries Polynomial ArithmeticFunction
open scoped BigOperators Classical
set_option maxHeartbeats 1300000

theorem finite_euler_product_constant_one (L : Multiset (ℕ×ℤ))
    (hL : ∀ a∈L,0<a.1) :
    PowerSeries.constantCoeff (↑(L.map formalEulerFactor).prod : PowerSeries ℤ)=1 := by
  let f := Units.map (PowerSeries.constantCoeff (R:=ℤ)).toMonoidHom
  have H (a : ℕ×ℤ) (ha : a∈L) : f (formalEulerFactor a)=1 := by
    have Hb : f (binomialFormalUnit a.1)=1 := by
      apply Units.ext
      change PowerSeries.constantCoeff (binomialFormalUnit a.1:PowerSeries ℤ)=1
      rw [binomialFormalUnit_val _ (hL a ha),map_sub,map_one,map_pow,constantCoeff_X,zero_pow (hL a ha).ne',sub_zero]
    rw [formalEulerFactor,map_zpow,Hb,one_zpow]
  have h : f (L.map formalEulerFactor).prod = 1 := by
    rw [map_multiset_prod,Multiset.map_map]
    apply Multiset.prod_eq_one
    intro b hb
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hb
    exact H a ha
  exact congrArg Units.val h

theorem quotient_unit_eq_finite_euler_product (B : PowerSeries ℤ)
    (hB : PowerSeries.constantCoeff B=1) (k : ℕ) (hk : k≠0)
    (L : Multiset (ℕ×ℤ)) (hL : ∀ a∈L,0<a.1)
    (h : let e:=integralEulerExponent (formalUnitOfSeries B hB)
      e-divisorDelta k hk 1*e=eulerPacket L hL) :
    B = (↑(L.map formalEulerFactor).prod : PowerSeries ℤ) * PowerSeries.expand k hk B := by
  let u := formalUnitOfSeries B hB
  let v := Units.map (PowerSeries.expand k hk (R:=ℤ)).toMonoidHom u
  have hu : PowerSeries.constantCoeff (u:PowerSeries ℤ)=1 := by
    change PowerSeries.constantCoeff (formalUnitOfSeries B hB:PowerSeries ℤ)=1
    rwa [coe_formalUnitOfSeries]
  have hv : PowerSeries.constantCoeff (v:PowerSeries ℤ)=1 := by
    change PowerSeries.constantCoeff (PowerSeries.expand k hk (u:PowerSeries ℤ))=1
    rwa [PowerSeries.constantCoeff_expand]
  let P := (L.map formalEulerFactor).prod
  have hP : PowerSeries.constantCoeff (P:PowerSeries ℤ)=1 := finite_euler_product_constant_one L hL
  have H : u/v=P := by
    apply normalized_euler_exponent_injective _ _ (normalized_unit_div_constant _ _ hu hv) hP
    rw [normalized_euler_exponent_div _ _ hu hv,normalized_euler_exponent_expand u hu k hk]
    exact h.trans (normalized_euler_exponents_of_finite_product L hL hP).symm
  have HE : u=P*v := by simpa using congrArg (· * v) H
  have HH := congrArg (fun a : (PowerSeries ℤ)ˣ => (a:PowerSeries ℤ)) HE
  change (u:PowerSeries ℤ)=(P:PowerSeries ℤ)*PowerSeries.expand k hk (u:PowerSeries ℤ) at HH
  simpa only [u,coe_formalUnitOfSeries] using HH

theorem formal_packetFactor_cross (a : ℕ×ℤ) (ha : 0<a.1) :
    (↑(packetPolynomial a true):PowerSeries ℤ)*(formalEulerFactor a:PowerSeries ℤ) =
      (packetPolynomial a false:PowerSeries ℤ) := by
  have hz : a.2 = (a.2.toNat:ℤ)-((-a.2).toNat:ℤ) := by omega
  let u := binomialFormalUnit a.1
  have H (n : ℕ) : ((u^n:(PowerSeries ℤ)ˣ):PowerSeries ℤ) = ((1-Polynomial.X^a.1)^n : ℤ[X]) := by
    rw [Units.val_pow_eq_pow_val,show (u:PowerSeries ℤ)=(1-Polynomial.X^a.1:ℤ[X]) from coe_binomialFormalUnit _ ha,
      Polynomial.coe_pow]
  have he : u^((-a.2).toNat) * formalEulerFactor a = u^(a.2.toNat) := by
    change u^((-a.2).toNat) * u^a.2 = _
    rw [←zpow_natCast,←zpow_add,←zpow_natCast]
    have hsum : ((-a.2).toNat:ℤ)+a.2 = (a.2.toNat:ℤ) := by omega
    rw [hsum]
  have he' := congrArg (fun a : (PowerSeries ℤ)ˣ => (a:PowerSeries ℤ)) he
  rw [Units.val_mul,H,H] at he'
  simpa [packetPolynomial] using he'

theorem formal_packet_cross (L : Multiset (ℕ×ℤ)) (hL : ∀ a∈L,0<a.1) :
    ((L.map (packetPolynomial · true)).prod:ℤ[X]) *
      (↑(L.map formalEulerFactor).prod:PowerSeries ℤ) =
      ((L.map (packetPolynomial · false)).prod:ℤ[X]) := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons a L ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.coe_mul, Units.val_mul]
    rw [←formal_packetFactor_cross a (hL a (Multiset.mem_cons_self _ _)),
      ←ih (fun b hb => hL b (Multiset.mem_cons_of_mem hb))]
    ring

#print axioms quotient_unit_eq_finite_euler_product
#print axioms formal_packet_cross
end KiwiLean.P3a
