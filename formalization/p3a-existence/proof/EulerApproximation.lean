import EulerFiltration
namespace KiwiLean.P3a
open PowerSeries ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius

/-- Eliminate each coefficient by a single binomial factor without changing
any lower coefficient. Every normalized formal unit therefore admits an
integral Euler approximation to any finite order. -/
theorem finite_euler_approximation (u : (PowerSeries ℤ)ˣ)
    (hu : PowerSeries.constantCoeff (u : PowerSeries ℤ) = 1) (n : ℕ) :
    ∃ E : Multiset (ℕ × ℤ), (∀ a ∈ E, 0 < a.1) ∧
      u / (E.map formalEulerFactor).prod ∈ eulerFiltration (n+1) := by
  induction n with
  | zero =>
    refine ⟨0, by simp,?_⟩
    change (X : PowerSeries ℤ)^1 ∣ (↑(u / 1) : PowerSeries ℤ)-1
    rw [div_one,pow_one,PowerSeries.X_dvd_iff,map_sub,hu,map_one,sub_self]
  | succ n ih =>
    obtain ⟨E,hE,hs⟩ := ih
    let P := (E.map formalEulerFactor).prod
    let v : eulerFiltration (n+1) := ⟨u / P, hs⟩
    let z := PowerSeries.coeff (n+1) ((v : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
    let b : eulerFiltration (n+1) :=
      ⟨binomialFormalUnit (n+1),binomialFormalUnit_mem_eulerFiltration _ (Nat.succ_pos n)⟩
    let v' := v * b^z
    have hz : PowerSeries.coeff (n+1) ((v' : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 0 := by
      rw [show v' = v*b^z by rfl, filtration_coeff_mul (Nat.succ_pos n)]
      change z + PowerSeries.coeff (n+1) (↑((binomialFormalUnit (n+1))^z) : PowerSeries ℤ) = 0
      rw [filtration_coeff_binomial_zpow (Nat.succ_pos n),add_neg_cancel]
    refine ⟨(n+1,-z) ::ₘ E, ?_, ?_⟩
    · intro a ha
      rcases Multiset.mem_cons.mp ha with rfl | ha
      · exact Nat.succ_pos n
      · exact hE a ha
    · have hEq : u / (((n+1,-z) ::ₘ E).map formalEulerFactor).prod = v'.val := by
        rw [Multiset.map_cons, Multiset.prod_cons]
        change u / ((binomialFormalUnit (n+1)) ^ (-z) * P) =
          u / P * (binomialFormalUnit (n+1)) ^ z
        rw [div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv,zpow_neg,inv_inv,mul_assoc]
      rw [hEq]
      change (X : PowerSeries ℤ)^(n+1+1) ∣ (v'.val : PowerSeries ℤ)-1
      refine PowerSeries.X_pow_dvd_iff.mpr fun j hj => ?_
      rw [map_sub,PowerSeries.coeff_one,sub_eq_zero]
      by_cases he : j = n+1
      · subst j
        rw [hz,ite_eq_right (Nat.succ_ne_zero n)]
      · exact eulerFiltration_zero_below (n+1) v' (by omega)

theorem logDerivative_filtration {n : ℕ} (u : eulerFiltration (n+1)) :
    (X : PowerSeries ℤ)^(n+1) ∣ formalLogDerivative u.val := by
  obtain ⟨p,hp⟩ := u.2
  have H : (u.val : PowerSeries ℤ) = 1+X^(n+1)*p := by
    change (u.val : PowerSeries ℤ)-1 = X^(n+1)*p at hp
    rw [← hp]; ring
  unfold formalLogDerivative
  rw [H,map_add,derivative_one,zero_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
    Derivation.leibniz_pow,derivative_X,smul_eq_mul,mul_one,nsmul_eq_mul,
    Nat.add_sub_cancel]
  refine ⟨(X * derivative p + p * (↑(n+1) : PowerSeries ℤ)) * (↑u.val⁻¹ : PowerSeries ℤ),?_⟩
  rw [pow_succ']
  push_cast
  ring

theorem logArithmetic_finite_approx {n : ℕ}
    (u : (PowerSeries ℤ)ˣ) (hu : PowerSeries.constantCoeff (u : PowerSeries ℤ) = 1) :
    ∃ E : Multiset (ℕ × ℤ), (∀ a ∈ E, 0 < a.1) ∧
      ∀ d ≤ n, logArithmetic u d = logArithmetic (E.map formalEulerFactor).prod d := by
  obtain ⟨E,hE,hf⟩ := finite_euler_approximation u hu n
  let P := (E.map formalEulerFactor).prod
  have h := logDerivative_filtration (⟨u/P,hf⟩ : eulerFiltration (n+1))
  refine ⟨E,hE,fun d hd => ?_⟩
  have H := PowerSeries.X_pow_dvd_iff.mp h d (by omega)
  change PowerSeries.coeff d (formalLogDerivative (u/P)) = 0 at H
  rw [div_eq_mul_inv, formalLogDerivative_mul, ← zpow_neg_one, formalLogDerivative_zpow, map_add,
    map_smul] at H
  change PowerSeries.coeff d (formalLogDerivative u) + (-1 : ℤ) •
    PowerSeries.coeff d (formalLogDerivative P) = 0 at H
  change PowerSeries.coeff d (formalLogDerivative u) = PowerSeries.coeff d (formalLogDerivative P)
  simpa only [neg_smul,one_smul,← sub_eq_add_neg,sub_eq_zero] using H

#print axioms logArithmetic_finite_approx
end KiwiLean.P3a
