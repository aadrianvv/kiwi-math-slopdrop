module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform depth and time cutoffs for the simple walk comparison. -/

@[expose] public section

namespace KiwiLean.P5a

/-- First choose the depth multiplier, then the time multiplier. Each
exceptional probability is at most one eighth of the gain constant. -/
theorem simple_parameters (b : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ J L : ℕ, 0 < L ∧ ∀ w : ℕ, 0 < w →
      ((b*w : ℕ) : ℝ) / (1 + (↑(w + J*w : ℕ) : ℝ)) +
      2 * ((b*w : ℕ) : ℝ) * ((↑(w + J*w : ℕ) : ℝ) + 1) / (↑(L*w^2 : ℕ) : ℝ) ≤ c/4 := by
  obtain ⟨J, hJ⟩ := exists_nat_gt (8 * (b : ℝ) / c)
  obtain ⟨L, hL⟩ := exists_nat_gt (16 * (b : ℝ) * (J + 2) / c)
  have hLp : 0 < (L : ℝ) := lt_of_le_of_lt (by positivity) hL
  refine ⟨J, L, Nat.cast_pos.mp hLp, ?_⟩
  intro w hw
  have hw' : 1 ≤ (w : ℝ) := by exact_mod_cast hw
  have hwp : 0 < (w : ℝ) := by positivity
  rw [div_lt_iff₀ hc] at hJ hL
  push_cast
  have h₁ : (b : ℝ)*w / (1 + (w + J*w : ℝ)) ≤ c/8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hJ.le hwp.le, hc, mul_pos hc hwp]
  have h₂ : 2 * ((b : ℝ)*w) * ((w + J*w : ℝ) + 1) / (L * (w : ℝ)^2) ≤ c/8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hL.le (sq_nonneg (w : ℝ)),
      mul_le_mul_of_nonneg_left hw' (show 0 ≤ (b : ℝ) * w by positivity)]
  linarith only [h₁, h₂]

/-- Absorb the contribution of exceptional paths using the deterministic cap. -/
theorem simple_absorb {c W U M E p : ℝ} (hc : 0 < c) (hW : 0 ≤ W) (hU : 0 ≤ U)
    (hp : p ≤ c/4) (he : c*U*W ≤ E) (hm : E ≤ 2*M + W*(2*U)*p) :
    c/4*W*U ≤ M := by
  linarith only [he, hm, mul_le_mul hp le_rfl (mul_nonneg hW hU)
    (div_nonneg hc.le (by norm_num))]

end KiwiLean.P5a
