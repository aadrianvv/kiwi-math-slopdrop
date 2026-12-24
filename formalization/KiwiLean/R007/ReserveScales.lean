import KiwiLean.R007.LowerMixture
import KiwiLean.R007.HighCuts

/-! # A common packet width for every side with appreciable conditional area mass -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Finset
open scoped ENNReal NNReal Classical Topology

def maxSide := √(continuumArea b)
def stockRatio := 8/sideCut
def stockPrice := reservationConstant 1 * stockRatio^2
def stock (n : ℕ) := ⌊sideCut*temperature n/4⌋₊

theorem maxSide_pos : 0 < maxSide := sqrt_pos.mpr continuum_area_at_center_pos
theorem ratio_one : 1 ≤ stockRatio := by
  apply (le_div_iff₀ cut_pos).mpr
  linarith [cut_le_one]

theorem ratio_pos : 0 < stockRatio := zero_lt_one.trans_le ratio_one
theorem stockPrice_pos : 0 < stockPrice :=
  mul_pos (reservationConstant_pos _) (pow_pos ratio_pos _)

theorem stock_large : Tendsto stock atTop atTop :=
  tendsto_nat_floor_atTop.comp ((temperature_large.const_mul_atTop cut_pos).atTop_div_const
    (by norm_num : (0:ℝ) < 4))

theorem side_large :
    ∀ᶠ n : ℕ in atTop, ∀ d, reservePrice ≤ fibreWeight n d →
      sideCut * temperature n < d ∧ (d:ℝ) ≤ maxSide * temperature n := by
  have hh : Tendsto shortCost atTop (𝓝 0) := by simpa using Rate.short_loss 0
  filter_upwards [hh.eventually (gt_mem_nhds reserve_pos),eventually_gt_atTop (0:ℕ)] with n hn hp
  intro d hd
  constructor
  · by_contra! h
    exact hn.not_ge (hd.trans (mul_le_mul_of_nonneg_left (low_fibre_exp n d hp h)
      (scale_pos_of_integer _).le))
  have hs : (sizeFiber n d).Nonempty := by
    by_contra! hs
    rw [fibreWeight,hs,measureReal_empty,mul_zero] at hd
    exact reserve_pos.not_ge hd
  obtain ⟨v,hv⟩ := hs
  have hl : (d:ℝ)^2 ≤ (n:ℝ) := by
    change d^2 + arrayMass v.1 + arrayMass v.2 = n at hv
    exact_mod_cast (show d^2 ≤ n by omega)
  have he : (maxSide * temperature n)^2 = (n:ℝ) := by
    rw [mul_pow,maxSide,sq_sqrt continuum_area_at_center_pos.le,mul_comm,temperature_size n hp]
  exact le_of_sq_le_sq (hl.trans_eq he.symm) (mul_pos maxSide_pos (temperature_pos n)).le

theorem stock_fit {n m : ℕ} (hm : (m:ℝ) ≤ Rate.available n) :
    ((m+2*stock n:ℕ):ℝ) ≤ sideCut * temperature n := by
  have ep := cut_pos
  have hp := temperature_pos n
  have L : (stock n:ℝ) ≤ sideCut*temperature n/4 := Nat.floor_le (by positivity)
  unfold Rate.available at hm
  push_cast
  linarith

theorem stock_cover :
    ∀ᶠ n : ℕ in atTop, temperature n ≤ stockRatio*(stock n:ℝ) := by
  filter_upwards [temperature_large.eventually_ge_atTop stockRatio] with n hn
  have ep := cut_pos
  have hh : sideCut*temperature n/4 < (stock n:ℝ)+1 := Nat.lt_floor_add_one _
  have he := (div_le_iff₀ ep).mp hn
  unfold stockRatio
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ ep).mpr
  linarith

theorem stock_cap {n : ℕ} (h : temperature n ≤ stockRatio*(stock n:ℝ)) :
    originalScale n * ticketCap (stock n) ≤ stockPrice := by
  have hp := temperature_pos n
  have ha := ratio_pos
  have hn : 0 < (stock n:ℝ) := pos_of_mul_pos_right (hp.trans_le h) ha.le
  have hs : √(temperature n) ≤ stockRatio*√(stock n:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow,Real.sq_sqrt hn.le]
    exact ⟨by positivity,h.trans (mul_le_mul_of_nonneg_right
      (by nlinarith [ratio_one]) hn.le)⟩
  unfold ticketCap stockPrice originalScale
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  have hl := mul_le_mul h hs (sqrt_nonneg _) (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_right hl (reservationConstant_pos 1).le]

#print axioms side_large
#print axioms stock_cap
end KiwiLean.R007.Switch.Low
