import KiwiLean.R007.OrdinaryLinearAllowance
import KiwiLean.R007.OrdinarySeamScale

/-! A physical slope of order √M per rank costs one bounded shift of
the decaying wall, uniformly over all cuts. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Real Set

theorem physical_slope_bound {m k : ℕ} (kp : 0 < k) (km : k ≤ m)
    {R M η : ℝ} (rn : 0 ≤ R) (lim : (m:ℝ) ≤ M) (hn : 0 ≤ η) (hu : η ≤ 1/2) :
    R*k*sqrt M ≤ 2*M*(sqrt (k:ℝ)*R*exp (-η*endDepth (log ((m:ℝ)+1)) (log k))) := by
  have pos : 0 < (k:ℝ) := by exact_mod_cast kp
  have le : (k:ℝ) ≤ m := by exact_mod_cast km
  have mp := (pos.trans_le le).trans_le lim
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast kp.trans_le km
  have up : sqrt ((m:ℝ)+1) ≤ 2*sqrt M :=
    calc _ ≤ sqrt (4*M) := sqrt_le_sqrt (by linarith)
         _ = _ := by rw [sqrt_mul (by norm_num : 0 ≤ (4:ℝ))]; norm_num
  have h := terminal_slope_decay hn hu pos (le.trans (le_add_of_nonneg_right zero_le_one))
  let s := exp (-η*endDepth (log ((m:ℝ)+1)) (log k))
  have side : sqrt (k:ℝ) ≤ s*(2*sqrt M) :=
    ((div_le_iff₀ (by positivity : 0 < sqrt ((m:ℝ)+1))).mp h).trans
      (mul_le_mul_of_nonneg_left up (exp_pos _).le)
  calc
    _ = sqrt (k:ℝ) * (sqrt (k:ℝ)*R*sqrt M) := by
      rw [← mul_assoc, ← mul_assoc, Real.mul_self_sqrt pos.le]; ring
    _ ≤ s*(2*sqrt M) * (sqrt (k:ℝ)*R*sqrt M) := mul_le_mul_of_nonneg_right side (by positivity)
    _ = 2*(sqrt M)^2*(sqrt (k:ℝ)*R*s) := by ring
    _ = _ := by rw [Real.sq_sqrt mp.le]

#print axioms physical_slope_bound
end KiwiLean.R007.Gaussian
