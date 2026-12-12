import DiscEulerLog
import DiscLogL2Bound
namespace KiwiLean.P3a
open ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable def reciprocalTwist : ArithmeticFunction ℂ →+* ArithmeticFunction ℂ where
  toFun e := ⟨fun n => e n*(n:ℂ)⁻¹, by simp⟩
  map_zero' := by ext n; simp
  map_one' := by
    ext n
    change (if n=1 then 1 else 0 : ℂ)*(n:ℂ)⁻¹ = (if n=1 then 1 else 0)
    split_ifs with h <;> simp [h]
  map_add' e f := by
    ext n
    change (e n+f n)*(n:ℂ)⁻¹ = e n*(n:ℂ)⁻¹+f n*(n:ℂ)⁻¹
    exact add_mul _ _ _
  map_mul' e f := by
    ext n
    let e' : ArithmeticFunction ℂ := ⟨fun m => e m*(m:ℂ)⁻¹,by simp⟩
    let f' : ArithmeticFunction ℂ := ⟨fun m => f m*(m:ℂ)⁻¹,by simp⟩
    change (e*f) n*(n:ℂ)⁻¹ = (e'*f') n
    rw [ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    have H := (Nat.mem_divisorsAntidiagonal.mp hx).1
    change e x.1*f x.2*(n:ℂ)⁻¹ =
      (e x.1*(x.1:ℂ)⁻¹)*(f x.2*(x.2:ℂ)⁻¹)
    rw [←H,Nat.cast_mul,mul_inv_rev]
    ring

@[simp] theorem reciprocalTwist_apply (e : ArithmeticFunction ℂ) (n : ℕ) :
    reciprocalTwist e n = e n*(n:ℂ)⁻¹ := rfl

theorem reciprocalTwist_zeta :
    reciprocalTwist (complexArithmetic (ζ : ArithmeticFunction ℤ)) = reciprocalIndex := by
  ext n
  by_cases hn : n=0
  · simp [hn]
  · simp [zeta_apply_ne hn,reciprocalIndex]

noncomputable def reciprocalMobius : ArithmeticFunction ℂ := reciprocalTwist (complexArithmetic μ)

theorem reciprocalIndex_mul_mobius : reciprocalIndex * reciprocalMobius = 1 := by
  rw [← reciprocalTwist_zeta,reciprocalMobius,←map_mul,←map_mul,coe_zeta_mul_moebius,map_one,map_one]

theorem euler_mobius_inverts_log (e : ArithmeticFunction ℤ) :
    (complexArithmetic e*reciprocalIndex)*reciprocalMobius = complexArithmetic e := by
  rw [mul_assoc,reciprocalIndex_mul_mobius,mul_one]

theorem reciprocalMobius_norm (n : ℕ) : ‖reciprocalMobius n‖≤1 := by
  unfold reciprocalMobius
  rw [reciprocalTwist_apply,complexArithmetic_apply]
  by_cases hn : μ n=0
  · simp [hn]
  · have hs := moebius_ne_zero_iff_squarefree.mp hn
    obtain (h|h) := moebius_ne_zero_iff_eq_or.mp hn
    all_goals
      rw [h]
      simp only [Int.cast_one,Int.cast_neg,norm_mul,norm_neg,norm_one,norm_inv,Complex.norm_natCast,one_mul]
      apply (inv_le_one₀ (by exact_mod_cast (Nat.pos_of_ne_zero hs.ne_zero))).mpr
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hs.ne_zero)

theorem reciprocalMobius_eq_zero_of_not_squarefree {n : ℕ} (h : ¬Squarefree n) :
    reciprocalMobius n=0 := by
  simp [reciprocalMobius,moebius_eq_zero_of_not_squarefree h]

#print axioms euler_mobius_inverts_log
end KiwiLean.P3a
