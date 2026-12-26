import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Real

def sparseTime (n : ℕ) (i : Fin n) : ℕ := 8*n*i.val

theorem sparse_times_far {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    8*(n:ℝ)≤|(sparseTime n j:ℝ)-(sparseTime n i:ℝ)| := by
  have E : ((sparseTime n j:ℝ)-(sparseTime n i:ℝ)) = 8*(n:ℝ)*((j.val:ℝ)-(i.val:ℝ)) := by simp [sparseTime];ring
  rw [E,abs_mul,abs_of_nonneg (by positivity : 0≤8*(n:ℝ))]
  apply le_mul_of_one_le_right (by positivity)
  rcases lt_or_gt_of_ne h with h|h
  · have d : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
    rw [abs_of_nonneg (by linarith : 0 ≤ (j.val:ℝ)-(i.val:ℝ))];linarith
  · have d : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val from h)
    rw [abs_of_nonpos (by linarith : (j.val:ℝ)-(i.val:ℝ) ≤ 0)];linarith
#print axioms sparse_times_far
end KiwiLean.R007.Gaussian
