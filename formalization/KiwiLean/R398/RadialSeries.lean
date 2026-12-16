import KiwiLean.R398.ArmResidue
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Hypergeometric coefficients for the radial eigenfunction

Use the symmetric parameters A+B=2/3, AB=4s/3. The lower parameter
is 5/6+j. A shift in that parameter gives the contiguous relation
needed to evaluate the endpoint without assuming a summation formula.
-/

namespace KiwiLean.R398.Arm.Transform.Radial

open KiwiLean.R404.Triangular Complex Set Filter
open scoped Real Topology
noncomputable section

def lower (j : ℕ) : ℝ := j + 5/6

def quad (s : ℂ) (n : ℕ) : ℂ := (n:ℂ)^2 + (2/3)*n + (4/3)*s

def coeff (s : ℂ) (j : ℕ) : ℕ → ℂ
  | 0 => 1
  | n+1 => quad s n * coeff s j n / (((n:ℂ)+1) * (lower j + n))

theorem lower_pos (j : ℕ) : 0 < lower j := by unfold lower;positivity

theorem lower_succ (j : ℕ) : lower (j+1) = lower j + 1 := by unfold lower;push_cast;ring

theorem lower_ne (j n : ℕ) : (lower j : ℂ) + n ≠ 0 := by
  have p := lower_pos j
  exact_mod_cast (by positivity : lower j + (n:ℝ) ≠ 0)

theorem index_ne (n : ℕ) : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (by positivity : n+1 ≠ 0)

theorem coeff_succ (s : ℂ) (j n : ℕ) :
    ((n:ℂ)+1) * (lower j + n) * coeff s j (n+1) = quad s n * coeff s j n := by
  rw [coeff,mul_div_cancel₀ _ (mul_ne_zero (index_ne n) (lower_ne j n))]

theorem coeff_norm (s : ℂ) (j n : ℕ) :
    ((n:ℝ)+1) * (lower j + n) * ‖coeff s j (n+1)‖ = ‖quad s n‖ * ‖coeff s j n‖ := by
  have hp := lower_pos j
  have eq := congrArg norm (coeff_succ s j n)
  have a : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by
    rw [← Nat.cast_one,← Nat.cast_add,Complex.norm_natCast];simp
  have b : ‖(lower j:ℂ)+n‖ = lower j + (n:ℝ) := by
    rw [← ofReal_natCast,← ofReal_add,norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  simpa only [norm_mul,a,b] using eq

theorem coeff_shift (s : ℂ) (j n : ℕ) :
    ((lower j:ℂ)+n) * coeff s (j+1) n = lower j * coeff s j n := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    apply mul_left_cancel₀ (index_ne n)
    rw [Nat.cast_succ,← add_assoc,add_right_comm _ (n:ℂ) 1,← ofReal_one,
      ← ofReal_add,← lower_succ]
    push_cast
    rw [← mul_assoc,coeff_succ]
    apply mul_left_cancel₀ (lower_ne j n)
    linear_combination quad s n * ih - (lower j:ℂ) * (coeff_succ s j n)

theorem coeff_shift_norm (s : ℂ) (j n : ℕ) :
    (lower j + (n:ℝ)) * ‖coeff s (j+1) n‖ = lower j * ‖coeff s j n‖ := by
  have p := lower_pos j
  have h := congrArg norm (coeff_shift s j n)
  rw [norm_mul,norm_mul,← ofReal_natCast,← ofReal_add,norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity),norm_real,Real.norm_eq_abs,abs_of_pos p] at h
  exact h

theorem coeff_anti (s : ℂ) (n : ℕ) : Antitone (fun j => ‖coeff s j n‖) := by
  apply antitone_nat_of_succ_le
  intro j
  change ‖coeff s (j+1) n‖ ≤ ‖coeff s j n‖
  apply le_of_mul_le_mul_left _ (lower_pos j)
  linarith only [coeff_shift_norm s j n,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (norm_nonneg (coeff s (j+1) n))]

theorem quad_bound (s : ℂ) (n : ℕ) :
    ‖quad s n‖ ≤ (n:ℝ)^2 + (2/3)*n + ‖(4/3:ℂ)*s‖ := by
  apply (norm_add_le _ _).trans
  apply add_le_add_left
  have eq : (n:ℂ)^2 + 2/3*n = (((n:ℝ)^2 + 2/3*n:ℝ) : ℂ) := by push_cast;rfl
  rw [eq,norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]

end
end KiwiLean.R398.Arm.Transform.Radial
