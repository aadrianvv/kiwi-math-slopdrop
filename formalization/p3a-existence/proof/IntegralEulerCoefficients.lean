import EulerApproximation
namespace KiwiLean.P3a
open PowerSeries ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius

theorem arithmetic_zsmul_apply (c : ℤ) (f : ArithmeticFunction ℤ) (n : ℕ) :
    (c • f) n = c * f n := by
  let ev : ArithmeticFunction ℤ →+ ℤ :=
    { toFun := fun g => g n, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact (ev.map_zsmul c f).trans (zsmul_eq_mul _ _)

theorem logMobius_packet (E : Multiset (ℕ × ℤ)) (hE : ∀ a ∈ E, 0 < a.1) :
    logArithmetic (E.map formalEulerFactor).prod * μ =
      (E.attach.map (fun a => (a.val.2 : ℤ) •
        divisorDelta a.val.1 (hE a.val a.2).ne' (-(a.val.1 : ℤ)))).sum := by
  let u := (E.map formalEulerFactor).prod
  have H := weighted_log_dirichlet (ι:=Unit) (fun _ => 1) (fun _ => Nat.one_pos) u E hE (by
    simp [PowerSeries.expand_one,u])
  have he : divisorDelta 1 Nat.one_ne_zero 1 = 1 := by
    ext n
    exact (one_apply (x:=n)).symm
  simpa only [Finset.univ_unique,Finset.prod_const, Finset.sum_const,Finset.card_singleton,
    Nat.cast_one,one_nsmul,he,one_mul,u] using H

/-- Möbius inversion of the integral formal log derivative is divisible
by its index. This is the integrality of the formal Euler exponents. -/
theorem idx_dvd_logMobius (u : (PowerSeries ℤ)ˣ)
    (hu : PowerSeries.constantCoeff (u : PowerSeries ℤ) = 1) (n : ℕ) :
    (n : ℤ) ∣ (logArithmetic u * μ) n := by
  classical
  by_cases hn : n=0
  · subst n
    simp
  obtain ⟨E,hE,happrox⟩ := logArithmetic_finite_approx (n:=n) u hu
  have hEq : (logArithmetic u * μ) n =
      (logArithmetic (E.map formalEulerFactor).prod * μ) n := by
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
    apply Finset.sum_congr rfl
    intro a ha
    rw [happrox _ (Nat.divisor_le (Nat.fst_mem_divisors_of_mem_antidiagonal ha))]
  rw [hEq, logMobius_packet E hE]
  have hM : ∀ T : Multiset (ArithmeticFunction ℤ), (∀ a ∈ T, (n : ℤ) ∣ a n) → (n : ℤ) ∣ T.sum n := by
    classical
    intro T
    induction T using Multiset.induction_on with
    | empty => intro; simp
    | cons a T ih =>
      intro h
      rw [Multiset.sum_cons, ArithmeticFunction.add_apply]
      exact dvd_add (h a (Multiset.mem_cons_self _ _))
        (ih fun b hb => h b (Multiset.mem_cons_of_mem hb))
  apply hM
  intro q hq
  obtain ⟨a,_,rfl⟩ := Multiset.mem_map.mp hq
  rw [arithmetic_zsmul_apply]
  change (n : ℤ) ∣ a.val.2 * (if n=a.val.1 then -(a.val.1 : ℤ) else 0)
  by_cases h : n=a.val.1
  · rw [ite_eq_left h, ← h]
    exact dvd_mul_of_dvd_right (dvd_neg.mpr dvd_rfl) _
  · rw [ite_eq_right h,mul_zero]
    exact dvd_zero _

noncomputable def integralEulerExponent (u : (PowerSeries ℤ)ˣ) : ArithmeticFunction ℤ :=
  ⟨fun n => -((logArithmetic u * μ) n) / (n:ℤ), by simp⟩

/-- The arithmetic function that multiplies each coefficient by its
positive index. The index zero is already zero for arithmetic functions. -/
def scaleArithmetic (f : ArithmeticFunction ℤ) : ArithmeticFunction ℤ :=
  ⟨fun n => (n : ℤ) * f n, by simp⟩

theorem scaleArithmetic_injective : Function.Injective scaleArithmetic := by
  intro f g h
  ext n
  by_cases hn : n=0
  · subst n; simp
  have H := congrArg (fun a : ArithmeticFunction ℤ => a n) h
  exact mul_left_cancel₀ (by exact_mod_cast hn : (n : ℤ) ≠ 0) H

theorem scaleArithmetic_mul (f g : ArithmeticFunction ℤ) :
    scaleArithmetic (f*g) = scaleArithmetic f * scaleArithmetic g := by
  ext n
  change (n : ℤ) * (f*g) n = _
  rw [ArithmeticFunction.mul_apply,Finset.mul_sum,ArithmeticFunction.mul_apply]
  apply Finset.sum_congr rfl
  intro a ha
  have hh : a.1*a.2=n := (Nat.mem_divisorsAntidiagonal.mp ha).1
  change (n : ℤ) * (f a.1 * g a.2) = ((a.1 : ℤ)*f a.1)*((a.2 : ℤ)*g a.2)
  rw [← hh,Nat.cast_mul]
  ring

theorem scale_integralEulerExponent (u : (PowerSeries ℤ)ˣ)
    (hu : PowerSeries.constantCoeff (u : PowerSeries ℤ) = 1) :
    scaleArithmetic (integralEulerExponent u) = -(logArithmetic u * μ) := by
  ext n
  change (n : ℤ) * (-((logArithmetic u * μ) n) / (n : ℤ)) = -((logArithmetic u * μ) n)
  have H := Int.ediv_mul_cancel (dvd_neg.mpr (idx_dvd_logMobius u hu n))
  simpa only [mul_comm] using H

#print axioms idx_dvd_logMobius
#print axioms scale_integralEulerExponent
end KiwiLean.P3a
