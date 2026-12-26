import KiwiLean.R007.RatePrice

/-! # The largest admissible dyadic scale and conversion to area powers -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low.Rate
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier
open scoped ENNReal NNReal Classical Topology

def available (n : ℕ) := sideCut*temperature n/2
def chosen (N n : ℕ) := ⌊log (available n) / (((N:ℝ)+2)*log 2)⌋₊

theorem available_pos (n : ℕ) : 0 < available n :=
  div_pos (mul_pos cut_pos (temperature_pos n)) (by norm_num)
theorem available_large : Tendsto available atTop atTop :=
  (temperature_large.const_mul_atTop cut_pos).atTop_div_const (by norm_num : (0:ℝ) < 2)
theorem chosen_large (N : ℕ) : Tendsto (chosen N) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((Real.tendsto_log_atTop.comp available_large).atTop_div_const
    (mul_pos (by positivity : 0 < (N:ℝ)+2) log_two_pos))

theorem fit (N : ℕ) : ∀ᶠ n : ℕ in atTop, (2:ℝ)^span N (chosen N n) ≤ available n := by
  filter_upwards [available_large.eventually (eventually_ge_atTop (1:ℝ))] with n hn
  have hp := mul_pos (by positivity : 0 < (N:ℝ)+2) log_two_pos
  have h := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg (log_nonneg hn) hp.le))
  rw [span_eq,← le_log_iff_exp_le (available_pos n),time,chosen]
  exact le_trans (le_of_eq (by ring)) h

theorem temperature_cover (N n : ℕ) :
    temperature n ≤ (2/sideCut * exp (((N:ℝ)+2)*log 2)) *
      exp (((N:ℝ)+2)*time (chosen N n)) := by
  have hp := mul_pos (by positivity : 0 < (N:ℝ)+2) log_two_pos
  have h := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (log (available n) / (((N:ℝ)+2)*log 2)))
  have ht : available n ≤ exp (((N:ℝ)+2)*log 2 + ((N:ℝ)+2)*time (chosen N n)) := by
    rw [←log_le_iff_le_exp (available_pos n),time,chosen]
    exact h.le.trans_eq (by ring)
  rw [mul_assoc,←exp_add]
  have h1 := mul_le_mul_of_nonneg_left ht (div_nonneg (by norm_num : (0:ℝ) ≤ 2) cut_pos.le)
  exact le_trans (le_of_eq (by unfold available; have := cut_pos; field_simp)) h1

theorem power_cover (N : ℕ) {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (n:ℝ)^σ ≤ C*exp ((2*σ*((N:ℝ)+2))*time (chosen N n)) := by
  let A := 2/sideCut*exp (((N:ℝ)+2)*log 2)
  have he := continuum_area_at_center_pos
  have ha : 0 < A := mul_pos (div_pos (by norm_num) cut_pos) (exp_pos _)
  refine ⟨(A^2*continuumArea b)^σ,by positivity,?_⟩
  intro n hn
  have ht := temperature_pos n
  have h : (n:ℝ) ≤ A^2*continuumArea b * exp (((N:ℝ)+2)*time (chosen N n))^2 := by
    rw [←temperature_size n hn,mul_right_comm (A^2),← mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le (temperature_cover N n) 2) he.le
  apply (Real.rpow_le_rpow (by positivity) h hσ).trans_eq
  rw [Real.mul_rpow (by positivity) (by positivity),←exp_nat_mul,←exp_mul]
  push_cast
  ring_nf

theorem short_loss (σ : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)^σ * shortCost n) atTop (𝓝 0) := by
  have he := continuum_area_at_center_pos
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2*σ+1+1/2)
    (continuumArea b/4) (by positivity)).comp temperature_large).const_mul ((continuumArea b)^σ)
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp := temperature_pos n
  simp only [Function.comp_apply,shortCost,originalScale]
  rw [←temperature_size n hn,Real.mul_rpow (by positivity) he.le,
    Real.rpow_add hp,Real.rpow_add hp,Real.rpow_one,←Real.sqrt_eq_rpow,
    Real.rpow_mul hp.le,Real.rpow_two]
  ring

#print axioms power_cover
#print axioms short_loss
end KiwiLean.R007.Switch.Low.Rate
