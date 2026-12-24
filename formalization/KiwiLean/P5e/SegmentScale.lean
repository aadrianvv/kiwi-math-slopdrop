import KiwiLean.P5e.HeatGauge
import Mathlib.Analysis.SpecificLimits.Basic

/-! A polynomially fine grid with a superpolynomial ordered-hit
loss. We use m⁴ steps, radius m⁻⁶ and coordinate precision m⁻⁷. -/
namespace KiwiLean.P5e
open Filter Real
noncomputable section

def cell (m : ℕ) := (1:ℝ)/(m:ℝ)^12
def rate (m : ℕ) := 1 - drop / budget (cell m)

theorem cell_pos {m : ℕ} (hm : 0 < m) : 0 < cell m := by unfold cell; positivity

theorem cell_small {m : ℕ} (hm : 1 ≤ m) : cell m ≤ 1 :=
  div_le_one_of_le₀ (one_le_pow₀ (by exact_mod_cast hm)) (by positivity)

theorem budget_scale {m : ℕ} (hm : 1 ≤ m) : budget (cell m) ≤ 27*m := by
  have hp := cell_pos hm
  have hr : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hh := log_le_sub_one_of_pos (show 0 < cell m+1 by positivity)
  have he : log (cell m) = -12*log (m:ℝ) := by
    rw [cell,log_div one_ne_zero (by positivity),log_one,log_pow]
    norm_num
  rw [budget,he]
  linarith only [hr,hh,cell_small hm,log_le_sub_one_of_pos (show 0 < (m:ℝ) by positivity)]

theorem rate_nonneg {m : ℕ} (hm : 1 ≤ m) : 0 ≤ rate m := by
  have hp := cell_pos hm
  have hh : exp (-1) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
  have hu : exp (-(1:ℝ)/2) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
  have hd : drop ≤ 1 := by
    unfold drop
    linarith only [hh,mul_le_mul_of_nonneg_left hu (exp_pos (-1)).le,sq_nonneg (exp (-1))]
  have hl : 1 ≤ budget (cell m) := by
    have hc := log_le_log hp (show cell m ≤ cell m+1 by linarith)
    unfold budget
    linarith
  exact sub_nonneg.mpr (div_le_one_of_le₀ (hd.trans hl) (zero_le_one.trans hl))

theorem rate_bound {m : ℕ} (hm : 1 ≤ m) :
    rate m ^ (m^4) ≤ exp (-(drop/27)*(m:ℝ)^3) := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hb : 0 < budget (cell m) := by
    have hc := log_le_log (cell_pos hm) (show cell m ≤ cell m+1 by linarith)
    unfold budget
    linarith
  have hh : rate m ≤ exp (-(drop / (27*m))) := by
    have hc := div_le_div_of_nonneg_left drop_pos.le hb (budget_scale hm)
    unfold rate
    linarith only [hc,add_one_le_exp (-(drop / (27*m)))]
  refine (pow_le_pow_left₀ (rate_nonneg hm) hh (m^4)).trans_eq ?_
  rw [← exp_nat_mul,Nat.cast_pow]
  congr 1
  field_simp

theorem absorb_grid :
    ∀ᶠ m : ℕ in atTop,
      (2*(m:ℝ)^8+1)^4 * (exp 1 * rate m ^ (m^4)) ≤ exp (-(m:ℝ)) := by
  have hd : 0 < drop/27 := by have := drop_pos; positivity
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (50/(drop/27)))] with m hm hbig
  have hr : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hc : 2*(m:ℝ)^8+1 ≤ 3*(m:ℝ)^8 := by
    linarith only [one_le_pow₀ hr (n := 8)]
  have he : 3*(m:ℝ)^8 ≤ exp (2+8*m) := by
    have hu : (m:ℝ) ≤ exp (m:ℝ) := by linarith only [add_one_le_exp (m:ℝ)]
    rw [exp_add,show 8*(m:ℝ) = ((8:ℕ):ℝ)*m by norm_num,exp_nat_mul]
    exact mul_le_mul (by linarith only [add_one_le_exp 2])
      (pow_le_pow_left₀ (by positivity) hu _) (by positivity) (exp_pos _).le
  have h₁ := pow_le_pow_left₀ (by positivity) (hc.trans he) 4
  have h₂ := mul_le_mul_of_nonneg_left (rate_bound hm) (exp_pos 1).le
  refine (mul_le_mul h₁ h₂ (mul_nonneg (exp_pos _).le
    (pow_nonneg (rate_nonneg hm) _)) (by positivity)).trans ?_
  rw [← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
  rw [div_le_iff₀ hd] at hbig
  norm_num
  linarith only [mul_le_mul_of_nonneg_right hbig (sq_nonneg (m:ℝ)),hr,
    mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) m)]

#print axioms absorb_grid
end
end KiwiLean.P5e