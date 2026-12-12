import FormalEulerNumerator
import Mathlib.RingTheory.PowerSeries.Derivative
namespace KiwiLean.P3a
open PowerSeries
open scoped BigOperators

noncomputable def formalLogDerivative (u : (PowerSeries ℤ)ˣ) : PowerSeries ℤ :=
  X * derivative (u : PowerSeries ℤ) * (↑u⁻¹ : PowerSeries ℤ)

theorem formalLogDerivative_mul (u v : (PowerSeries ℤ)ˣ) :
    formalLogDerivative (u*v) = formalLogDerivative u + formalLogDerivative v := by
  simp only [formalLogDerivative, mul_inv_rev, Units.val_mul, Derivation.leibniz, smul_eq_mul]
  calc
    X * ((u : PowerSeries ℤ) * derivative (v : PowerSeries ℤ) +
      (v : PowerSeries ℤ) * derivative (u : PowerSeries ℤ)) * ((↑v⁻¹ : PowerSeries ℤ) * ↑u⁻¹)
        = X * derivative (u : PowerSeries ℤ) * ↑u⁻¹ * ((v : PowerSeries ℤ) * ↑v⁻¹) +
          X * derivative (v : PowerSeries ℤ) * ↑v⁻¹ * ((u : PowerSeries ℤ) * ↑u⁻¹) := by ring
    _ = _ := by simp

noncomputable def formalLogDerivativeHom : (PowerSeries ℤ)ˣ →* Multiplicative (PowerSeries ℤ) where
  toFun := fun u => Multiplicative.ofAdd (formalLogDerivative u)
  map_one' := by simp [formalLogDerivative]
  map_mul' := fun u v => congrArg Multiplicative.ofAdd (formalLogDerivative_mul u v)

noncomputable def formalGeometric : PowerSeries ℤ := PowerSeries.mk (fun _ => 1)

theorem one_sub_X_mul_formalGeometric :
    (1-X)*formalGeometric = (1 : PowerSeries ℤ) := by
  ext n
  cases n with
  | zero => simp [formalGeometric]
  | succ n => simp [sub_mul, coeff_succ_X_mul, formalGeometric]

theorem binomialFormalUnit_val (n : ℕ) (hn : 0 < n) :
    (binomialFormalUnit n : PowerSeries ℤ) = 1-X^n := by
  rw [coe_binomialFormalUnit n hn, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_pow,Polynomial.coe_X]

theorem binomialFormalUnit_inv (n : ℕ) (hn : 0 < n) :
    (↑(binomialFormalUnit n)⁻¹ : PowerSeries ℤ) = expand n hn.ne' formalGeometric := by
  have E := congrArg (expand n hn.ne' (R:=ℤ)) one_sub_X_mul_formalGeometric
  rw [map_mul,map_sub,map_one,expand_X] at E
  let u := binomialFormalUnit n
  have h : (u : PowerSeries ℤ) * expand n hn.ne' formalGeometric = 1 := by
    rwa [binomialFormalUnit_val n hn]
  apply mul_left_cancel₀ (Units.ne_zero u)
  rwa [Units.mul_inv, eq_comm]

theorem formalLogDerivative_binomial {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    PowerSeries.coeff d (formalLogDerivative (binomialFormalUnit n)) =
      if n ∣ d then -(n : ℤ) else 0 := by
  have E : formalLogDerivative (binomialFormalUnit n) =
      -(n : ℤ) • (X^n * expand n hn.ne' formalGeometric) := by
    rw [formalLogDerivative, binomialFormalUnit_val n hn, binomialFormalUnit_inv n hn,
      map_sub, derivative_one, zero_sub, Derivation.leibniz_pow, derivative_X, smul_eq_mul, mul_one,
      nsmul_eq_mul, zsmul_eq_mul, ← show X * X ^ (n-1) = (X : PowerSeries ℤ)^n by
        rw [← pow_succ', Nat.sub_add_cancel hn]]
    push_cast
    ring
  rw [E, map_smul]
  have F : (X^n * expand n hn.ne' formalGeometric : PowerSeries ℤ) =
      expand n hn.ne' (X * formalGeometric) := by rw [map_mul, expand_X]
  rw [F, coeff_expand]
  split_ifs with h
  · have H : 0 < d/n := Nat.div_pos (Nat.le_of_dvd hd h) hn
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le H
    rw [hj,add_comm 1 j,coeff_succ_X_mul]
    simp [formalGeometric]
  · simp

theorem formalLogDerivative_zpow (u : (PowerSeries ℤ)ˣ) (z : ℤ) :
    formalLogDerivative (u^z) = z • formalLogDerivative u := by
  have H := congrArg Multiplicative.toAdd (map_zpow formalLogDerivativeHom u z)
  exact H

/-- Under a k-fold expansion the log derivative acquires the factor k.
Consequently weighted products give Dirichlet convolution at the coefficient
level, without using any analytic interchange. -/
theorem formalLogDerivative_expand {k : ℕ} (hk : k ≠ 0) (u : (PowerSeries ℤ)ˣ) :
    formalLogDerivative (Units.map (expand k hk (R:=ℤ)).toMonoidHom u) =
      k • expand k hk (formalLogDerivative u) := by
  have hDeriv (p : PowerSeries ℤ) : derivative (expand k hk p) =
      expand k hk (derivative p) * derivative (X^k) := by
    simpa only [expand_apply] using
      (PowerSeries.derivative_subst (f:=p) (HasSubst.X_pow hk))
  change X * derivative (expand k hk (u : PowerSeries ℤ)) * expand k hk (↑u⁻¹ : PowerSeries ℤ)
    = k • expand k hk (X * derivative (u : PowerSeries ℤ) * (↑u⁻¹ : PowerSeries ℤ))
  rw [hDeriv,map_mul,map_mul,expand_X]
  simp only [Derivation.leibniz_pow,derivative_X,smul_eq_mul,mul_one]
  rw [nsmul_eq_mul]
  have hpow : (X : PowerSeries ℤ) * X^(k-1) = X^k := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)]
  rw [← hpow]
  ring

theorem formalLogDerivative_packets (E : Multiset (ℕ × ℤ)) (hE : ∀ a ∈ E, 0 < a.1)
    {d : ℕ} (hd : 0 < d) :
    PowerSeries.coeff d (formalLogDerivative (E.map formalEulerFactor).prod) =
      (E.map fun a => if a.1 ∣ d then -(a.1 : ℤ)*a.2 else 0).sum := by
  classical
  induction E using Multiset.induction_on with
  | empty => simp [formalLogDerivative]
  | cons p E ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,formalLogDerivative_mul,map_add,Multiset.map_cons,
      Multiset.sum_cons,ih (fun a ha => hE a (Multiset.mem_cons_of_mem ha)),formalEulerFactor,
      formalLogDerivative_zpow,map_smul,formalLogDerivative_binomial (hE p (Multiset.mem_cons_self _ _)) hd]
    split_ifs <;> simp [mul_comm]

#print axioms formalLogDerivative_packets
#print axioms formalLogDerivative_expand
#print axioms formalLogDerivative_binomial
end KiwiLean.P3a
