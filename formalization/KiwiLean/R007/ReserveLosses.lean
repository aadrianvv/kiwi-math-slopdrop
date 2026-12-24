import KiwiLean.R007.ReserveScales

/-! # Fourier, exceptional charge and energy losses on the scale of the exact size price -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Finset
open scoped ENNReal NNReal Classical Topology

def tol := min (reservePrice/(16*smoothC*stockRatio^3)) (reservePrice/(4*stockPrice))
def amp := 1 + 384*stockPrice*maxSide/reservePrice

theorem tol_pos : 0 < tol := by
  have := reserve_pos
  have := ratio_pos
  have := smooth_pos
  have := stockPrice_pos
  unfold tol
  positivity

theorem amp_one : 1 ≤ amp := by
  have := reserve_pos
  have := maxSide_pos
  have := stockPrice_pos
  exact le_add_of_nonneg_right (by positivity)

theorem amp_pos : 0 < amp := zero_lt_one.trans_le amp_one

variable {n m w : ℕ} {R p : ℝ}

theorem smooth_loss (h : temperature n ≤ stockRatio*(stock n:ℝ))
    (hr : R * √(m:ℝ) ≤ tol * √(temperature n)) :
    originalScale n * (smoothC * (temperature n*√(m:ℝ)*(4*R)) / (stock n:ℝ)^3) ≤
      reservePrice/4 := by
  have hm := temperature_pos n
  have ha := ratio_pos
  have hc := smooth_pos
  have hn : 0 < (stock n:ℝ) := pos_of_mul_pos_right (hm.trans_le h) ha.le
  have ht := tol_pos
  have he := (le_div_iff₀ (by positivity : 0 < 16*smoothC*stockRatio^3)).mp
    (show tol ≤ reservePrice/(16*smoothC*stockRatio^3) from min_le_left ..)
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  calc
    _ = 4*smoothC*(temperature n)^2*√(temperature n) * (R*√(m:ℝ)) := by unfold originalScale; ring
    _ ≤ 4*smoothC*(temperature n)^2*√(temperature n) * (tol*√(temperature n)) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ = 4*smoothC*tol*(temperature n)^3 := by
      rw [←show √(temperature n)^2 = temperature n from sq_sqrt hm.le]
      rw [sqrt_sq (sqrt_nonneg _)]
      ring
    _ ≤ 4*smoothC*tol*(stockRatio*(stock n:ℝ))^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le h 3) (by positivity)
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (stock n:ℝ)^3)]

theorem charge_loss (h : temperature n ≤ stockRatio*(stock n:ℝ)) (hp : p ≤ tol) :
    originalScale n * (ticketCap (stock n) * p) ≤ reservePrice/4 := by
  have hp' := stockPrice_pos
  have he := (le_div_iff₀ (by positivity : 0 < 4*stockPrice)).mp
    (show tol ≤ reservePrice/(4*stockPrice) from min_le_right ..)
  rw [←mul_assoc]
  apply (mul_le_mul_of_nonneg_left hp
    (mul_nonneg (scale_pos_of_integer _).le (ticketCap_nonneg _))).trans
  exact (mul_le_mul_of_nonneg_right (stock_cap h) tol_pos.le).trans (by linarith)

theorem energy_loss (h : temperature n ≤ stockRatio*(stock n:ℝ))
    (hw : (w:ℝ) ≤ maxSide * temperature n) :
    originalScale n * (2*(ticketCap (stock n) *
      (48*(temperature n)^2*w / (amp*originalScale n)^2))) ≤ reservePrice/4 := by
  have hm := temperature_pos n
  have hs := scale_pos_of_integer n
  have ht := ticketCap_nonneg (stock n)
  have hc := reserve_pos
  have ha := amp_pos
  have hp := stockPrice_pos
  have he : 384*stockPrice*maxSide ≤ reservePrice*amp^2 := by
    have hh : 384*stockPrice*maxSide ≤ amp*reservePrice := by
      rw [amp,add_mul,div_mul_cancel₀ _ hc.ne']
      linarith
    rw [mul_comm reservePrice]
    exact hh.trans (mul_le_mul_of_nonneg_right (show amp ≤ amp^2 by nlinarith [amp_one]) hc.le)
  have hh : originalScale n ^ 2 = temperature n ^ 3 := by
    rw [originalScale,mul_pow,sq_sqrt hm.le]
    ring
  calc
    _ = (originalScale n * ticketCap (stock n)) *
        (96*(temperature n)^2*w / (amp*originalScale n)^2) := by ring
    _ ≤ stockPrice*(96*(temperature n)^2*w / (amp*originalScale n)^2) :=
      mul_le_mul_of_nonneg_right (stock_cap h) (by positivity)
    _ ≤ _ := by
      rw [←mul_div_assoc,div_le_iff₀ (by positivity),mul_pow amp,hh]
      nlinarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (temperature n)^3),
        mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 96*stockPrice*(temperature n)^2)]

#print axioms smooth_loss
#print axioms energy_loss
end KiwiLean.R007.Switch.Low
