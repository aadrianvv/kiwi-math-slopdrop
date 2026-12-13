import KiwiLean.P5e.SmallBranching
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Joining the sparse time count and the penalized spatial count.
Polynomial multiplicities do not erase a strict exponent gap. -/
namespace KiwiLean.P5e.Branching
open Filter Real
open scoped Topology
variable {a b d A B : ℝ} {k : ℕ}

theorem absorb_polynomial (ha : a < d) (hb : b < d) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ c < d, ∀ᶠ n : ℕ in atTop,
      A * exp (a*n) + B * n^k * exp (b*n) ≤ (A+B) * exp (c*n) := by
  let c := (max a b + d)/2
  have hm : max a b < d := max_lt_iff.mpr ⟨ha,hb⟩
  have hac : a < c := (le_max_left a b).trans_lt (by dsimp [c]; linarith)
  have hbc : b < c := (le_max_right a b).trans_lt (by dsimp [c]; linarith)
  refine ⟨c,by dsimp [c]; linarith,?_⟩
  have H := (isLittleO_pow_exp_pos_mul_atTop k (sub_pos.mpr hbc)).bound zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually H] with n hn
  have hx : (n:ℝ)^k ≤ exp ((c-b)*n) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (n:ℝ)^k by positivity),
      abs_of_pos (exp_pos _), one_mul] using hn
  have he : exp (a*n) ≤ exp (c*n) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right hac.le (Nat.cast_nonneg n))
  have hs : (n:ℝ)^k * exp (b*n) ≤ exp (c*n) := by
    refine (mul_le_mul_of_nonneg_right hx (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring
  rw [mul_assoc,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left he hA) (mul_le_mul_of_nonneg_left hs hB)

#print axioms absorb_polynomial
end KiwiLean.P5e.Branching
