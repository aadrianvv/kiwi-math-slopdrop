import KiwiLean.R007.LogCellTail

/-! # Dyadic scales for a prescribed logarithmic accuracy

The K through H cuts cover N octaves per unit m. One more octave per
unit is reserved at each end for coupling and conditioning.
-/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low.Rate
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier
open scoped ENNReal NNReal Classical Topology

def time (m : ℕ) := (m:ℝ)*log 2
def stop (N m : ℕ) : ℕ := 2^((N+1)*m)
def span (N m : ℕ) := (N+2)*m
def slope (N : ℕ) (x : ℝ) := exp (-((N:ℝ)/2+3/4)*x)
def width (x : ℝ) := exp (x/384)
def inset (x : ℝ) := exp (-x/4)

theorem log_two_pos : 0 < log 2 := log_pos (by norm_num)
theorem time_nonneg (m : ℕ) : 0 ≤ time m := mul_nonneg (by positivity) log_two_pos.le
theorem time_large : Tendsto time atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_const log_two_pos

theorem exp_time (m : ℕ) : exp (time m) = 2^m := by
  rw [time,exp_nat_mul,exp_log (by norm_num)]

theorem stop_eq (N m : ℕ) : (stop N m:ℝ) = exp (((N:ℝ)+1)*time m) := by
  unfold stop time
  push_cast
  rw [← mul_assoc,← Nat.cast_one (R:=ℝ),← Nat.cast_add,← Nat.cast_mul,exp_nat_mul,exp_log
    (by norm_num)]

theorem span_eq (N m : ℕ) : (2:ℝ)^span N m = exp (((N:ℝ)+2)*time m) := by
  rw [span,time,←mul_assoc,show ((N:ℝ)+2)*m = ↑((N+2)*m) by push_cast; ring,
    exp_nat_mul,exp_log (by norm_num)]

theorem span_real (N m : ℕ) : (span N m:ℝ) = ((N:ℝ)+2)/log 2 * time m := by
  have := log_two_pos
  rw [time,span]
  push_cast
  field_simp

theorem cuts (N m : ℕ) : 2^m ≤ stop N m ∧ stop N m ≤ 2^span N m := by
  unfold stop span
  exact ⟨Nat.pow_le_pow_right (by decide)
    (by simpa using Nat.mul_le_mul_right m (show 1 ≤ N+1 by omega)),
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right m (by omega))⟩

theorem log_times (N m : ℕ) :
    log ((2^m:ℕ):ℝ) = time m ∧ time m + N*time m = log (stop N m) := by
  constructor
  · push_cast
    rw [←exp_time,log_exp]
  · rw [stop_eq,log_exp]; ring

theorem ratio_eq (N m : ℕ) :
    ratio (2^m) (stop N m) (2^span N m) = 3*exp (-time m) := by
  rw [ratio,stop_eq]
  push_cast
  rw [span_eq,←exp_time,one_div,←exp_neg,mul_div_assoc,←exp_sub,
    show ((N:ℝ)+1)*time m - (N+2)*time m = -time m by ring]
  ring

theorem error_exp (N m : ℕ) :
    exp (-(inset (time m)^2/(2*ratio (2^m) (stop N m) (2^span N m)))) =
      exp (-(1/6)*exp (time m/2)) := by
  rw [ratio_eq,inset,←exp_nat_mul]
  congr 1
  push_cast
  rw [show (2:ℝ)*(-time m/4) = time m/2 + -time m by ring,exp_add]
  field_simp; ring

theorem slope_exp (N m : ℕ) :
    exp (-(slope N (time m)^2 * 2^span N m)) = exp (-exp (time m/2)) := by
  rw [span_eq,slope,←exp_nat_mul,←exp_add]
  push_cast
  ring_nf

theorem dyadic_rate {b : ℝ} (hb : 0 < b) (he : b^2 = (2:ℝ)^(-(1:ℝ))) (m : ℕ) :
    b^m = exp (-time m/2) := by
  apply (sq_eq_sq₀ (by positivity) (exp_pos _).le).mp
  rw [←pow_mul,mul_comm m,pow_mul,he,Real.rpow_neg (by norm_num),Real.rpow_one,inv_pow,
    ←exp_nat_mul]
  push_cast
  rw [show 2*(-time m/2) = -time m by ring,exp_neg,exp_time]

theorem barrier_eq (N m : ℕ) :
    barrier (span N m) (2^m) (stop N m) (slope N (time m)) (width (time m)) =
      cost * exp (-(1/4)*time m) +
        4*(((N:ℝ)+2)/log 2 * time m + 1) * exp (-(1/384)*time m) := by
  rw [barrier,slope,width,stop_eq,span_real,Real.sqrt_eq_rpow,←exp_mul]
  push_cast
  rw [←exp_time,←exp_mul,mul_assoc cost,←exp_add,
    show -(N/2+3/4:ℝ)*time m + (N+1)*time m*(1/2) = -(1/4)*time m by ring,
    mul_assoc (2:ℝ) _ (exp _),mul_assoc _ (2*exp _) (exp _),
    mul_assoc (2:ℝ) (exp _) (exp _),←exp_add,
    show time m / 384 + time m * -(1/192) = -(1/384)*time m by ring]
  ring

#print axioms barrier_eq
end KiwiLean.R007.Switch.Low.Rate
