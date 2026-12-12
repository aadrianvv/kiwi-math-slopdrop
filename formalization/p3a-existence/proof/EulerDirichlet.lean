import EulerLogDerivative
namespace KiwiLean.P3a
open PowerSeries Polynomial ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable def logArithmetic (u : (PowerSeries ℤ)ˣ) : ArithmeticFunction ℤ :=
  ⟨fun n => PowerSeries.coeff n (formalLogDerivative u), by
    rw [formalLogDerivative,mul_assoc,PowerSeries.coeff_zero_X_mul]⟩

noncomputable def logArithmeticHom : (PowerSeries ℤ)ˣ →* Multiplicative (ArithmeticFunction ℤ) where
  toFun := fun u => Multiplicative.ofAdd (logArithmetic u)
  map_one' := by
    change logArithmetic 1 = 0
    ext n
    simp [logArithmetic,formalLogDerivative]
  map_mul' := fun u v => by
    change logArithmetic (u*v) = logArithmetic u + logArithmetic v
    ext n
    change PowerSeries.coeff n (formalLogDerivative (u*v)) =
      PowerSeries.coeff n (formalLogDerivative u) + PowerSeries.coeff n (formalLogDerivative v)
    rw [formalLogDerivative_mul,map_add]

def divisorDelta (k : ℕ) (hk : k ≠ 0) (c : ℤ) : ArithmeticFunction ℤ :=
  ⟨fun n => if n=k then c else 0, ite_eq_right hk.symm⟩

theorem divisorDelta_mul (k : ℕ) (hk : k ≠ 0) (c : ℤ) (f : ArithmeticFunction ℤ) (n : ℕ) :
    (divisorDelta k hk c * f) n = if k ∣ n then c * f (n/k) else 0 := by
  classical
  by_cases hn : n = 0
  · subst n
    simp
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f:=fun a b => divisorDelta k hk c a * f b)]
  change (∑ i ∈ n.divisors, (if i=k then c else 0) * f (n/i)) = _
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq']
  by_cases hd : k ∣ n
  · rw [ite_eq_left hd, ite_eq_left (Nat.mem_divisors.mpr ⟨hd,hn⟩)]
  · rw [ite_eq_right hd, ite_eq_right (fun h => hd (Nat.mem_divisors.mp h).1)]

theorem logArithmetic_expand (k : ℕ) (hk : k ≠ 0) (u : (PowerSeries ℤ)ˣ) :
    logArithmetic (Units.map (PowerSeries.expand k hk (R:=ℤ)).toMonoidHom u) =
      divisorDelta k hk k * logArithmetic u := by
  ext n
  rw [divisorDelta_mul]
  change PowerSeries.coeff n (formalLogDerivative _) = _
  rw [formalLogDerivative_expand, map_nsmul, PowerSeries.coeff_expand]
  split_ifs with h
  · exact nsmul_eq_mul _ _
  · simp

theorem logArithmetic_binomial (k : ℕ) (hk : k ≠ 0) :
    logArithmetic (binomialFormalUnit k) = divisorDelta k hk (-k) * (ζ : ArithmeticFunction ℤ) := by
  ext n
  rw [divisorDelta_mul]
  by_cases hn : n = 0
  · simp [hn]
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  change PowerSeries.coeff n (formalLogDerivative _) = _
  rw [formalLogDerivative_binomial (Nat.pos_of_ne_zero hk) hn']
  split_ifs with hd
  · have H : 0 < n/k := Nat.div_pos (Nat.le_of_dvd hn' hd) (Nat.pos_of_ne_zero hk)
    simp [zeta_apply_ne H.ne']
  · rfl

/-- Weighting the log coefficients by dilations and undoing the divisor
sum is an exact integral Dirichlet-convolution equation. The right side
is supported on the finite Euler numerator packet. -/
theorem weighted_log_dirichlet {ι : Type*} [Fintype ι] (w : ι → ℕ) (hw : ∀ i, 0 < w i)
    (u : (PowerSeries ℤ)ˣ) (E : Multiset (ℕ × ℤ)) (hE : ∀ a ∈ E, 0 < a.1)
    (hprod : (∏ i, Units.map (PowerSeries.expand (w i) (hw i).ne' (R:=ℤ)).toMonoidHom u) =
      (E.map formalEulerFactor).prod) :
    (∑ i, divisorDelta (w i) (hw i).ne' (w i)) * (logArithmetic u * μ) =
      (E.attach.map (fun a => (a.val.2 : ℤ) •
        divisorDelta a.val.1 (hE a.val a.2).ne' (-(a.val.1 : ℤ)))).sum := by
  classical
  have HL := congrArg (fun x => (logArithmeticHom x).toAdd) hprod
  rw [map_prod, map_multiset_prod, Multiset.map_map] at HL
  change (∑ i, logArithmetic (Units.map (PowerSeries.expand (w i) (hw i).ne'
    (R:=ℤ)).toMonoidHom u)) =
    (E.map (fun a => logArithmetic (formalEulerFactor a))).sum at HL
  simp_rw [logArithmetic_expand] at HL
  have hpt (a : {x // x ∈ E}) : logArithmetic (formalEulerFactor a.val) =
      (a.val.2 : ℤ) • (divisorDelta a.val.1 (hE a.val a.2).ne' (-(a.val.1 : ℤ)) *
        (ζ : ArithmeticFunction ℤ)) := by
    have H := congrArg Multiplicative.toAdd
        (map_zpow logArithmeticHom (binomialFormalUnit a.val.1) a.val.2)
    change logArithmetic (formalEulerFactor a.val) = a.val.2 • logArithmetic (binomialFormalUnit a.val.1) at H
    rw [H,logArithmetic_binomial]
  have hR : (E.map (fun a => logArithmetic (formalEulerFactor a))).sum =
      (E.attach.map (fun a => (a.val.2 : ℤ) •
        divisorDelta a.val.1 (hE a.val a.2).ne' (-(a.val.1 : ℤ)))).sum *
        (ζ : ArithmeticFunction ℤ) := by
    rw [← Multiset.attach_map_val' E, ← Multiset.sum_map_mul_right]
    congr 1
    apply Multiset.map_congr rfl
    intro a _
    exact (hpt a).trans (smul_mul_assoc _ _ _).symm
  rw [hR, ← Finset.sum_mul] at HL
  exact (by
    rw [← mul_assoc, HL, mul_assoc,coe_zeta_mul_moebius,mul_one])

#print axioms weighted_log_dirichlet
end KiwiLean.P3a
