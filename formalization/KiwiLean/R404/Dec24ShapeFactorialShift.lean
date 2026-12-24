import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! A fixed number of volume-mark tests does not destroy a factorial moment
budget; the new exponential scale is independent of the moment index. -/
noncomputable section
namespace KiwiLean.R404.Shape
theorem shifted_factorial_budget (m : ℕ) {B C : ℝ} (b : 0 ≤ B) (c : 0 < C) :
    ∃ C' > 0, ∀ k : ℕ, B*(C^(m+(k+1))*((m+(k+1)).factorial:ℝ)) ≤
      C'^(k+1)*((k+1).factorial:ℝ) := by
  let T := 2*C
  let U := max 1 (B*T^m*(m.factorial:ℝ))
  have t : 0<T := mul_pos (by norm_num) c
  have u : 1≤U := le_max_left _ _
  refine ⟨U*T,mul_pos (zero_lt_one.trans_le u) t,?_⟩
  intro k
  let j := k+1
  have fact : ((m+j).factorial:ℝ) ≤ 2^(m+j)*(m.factorial:ℝ)*(j.factorial:ℝ) := by
    exact_mod_cast (show (m+j).factorial ≤ 2^(m+j)*m.factorial*j.factorial by
      rw [← Nat.add_choose_mul_factorial_mul_factorial m j]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow (m+j) j)))
  have u' : U ≤ U^j := by
    simpa only [pow_one] using (pow_le_pow_right₀ u (show 1≤j by dsimp [j]; omega))
  change B*(C^(m+j)*_)≤(U*T)^j*(j.factorial:ℝ)
  calc
    _ ≤ B*(C^(m+j)*(2^(m+j)*(m.factorial:ℝ)*(j.factorial:ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left fact (pow_nonneg c.le _)) b
    _ = (B*T^m*(m.factorial:ℝ))*(T^j*(j.factorial:ℝ)) := by
      dsimp [T]; rw [pow_add,pow_add,mul_pow,mul_pow]; ring
    _ ≤ U^j*(T^j*(j.factorial:ℝ)) :=
      mul_le_mul_of_nonneg_right ((le_max_right _ _).trans u') (by positivity)
    _ = _ := by rw [mul_pow]; ring
#print axioms shifted_factorial_budget
end KiwiLean.R404.Shape
end
