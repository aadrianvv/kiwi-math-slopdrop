module

public import KiwiLean.P5a.TinyCut
public import KiwiLean.P5a.TinyGap
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
namespace KiwiLean.P5a.Tiny
open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology ComplexConjugate

set_option maxHeartbeats 1000000
noncomputable section


/-- Retain exactly two factors for the energy estimate. -/
def tailWeight (μ : Measure ℝ) (n : ℕ) (h t : ℝ) : ℝ :=
  bell (h*t) * ‖charFun μ ((√n)⁻¹*t)‖^2

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {D : ℝ≥0∞}
variable {δ σ ρ h : ℝ} {n : ℕ}

theorem weight_int (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) (hh : 0 < h) :
    Integrable (tailWeight μ n h) := by
  refine (bell_int hh).mono' (by unfold tailWeight; fun_prop) (ae_of_all _ fun t => ?_)
  unfold tailWeight
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (bell_pos _).le (sq_nonneg _))]
  exact mul_le_of_le_one_right (bell_pos _).le
    (pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one _))

theorem weight_bound (hμ : μ ≤ D • volume) (hD : D ≠ ∞)
    (hn : 0 < n) (hh : 0 < h) :
    (∫ t, tailWeight μ n h t) ≤ n * (D.toReal * Z^2) := by
  have hs : 0 < (√n:ℝ) := by positivity
  have he (t : ℝ) : tailWeight μ n h t =
      bell ((h*√n)*((√n)⁻¹*t)) * ‖charFun μ ((√n)⁻¹*t)‖^2 := by
    rw [tailWeight,mul_assoc,mul_inv_cancel_left₀ hs.ne']
  simp_rw [he]
  rw [Measure.integral_comp_inv_mul_left
    (fun u => bell ((h*√n)*u) * ‖charFun μ u‖^2) (√n),
    abs_of_pos hs,smul_eq_mul]
  have hns : (√n:ℝ) ≤ n := Real.sqrt_le_self_iff.mpr
    (Or.inr (by exact_mod_cast (show 1 ≤ n from hn)))
  exact (mul_le_mul_of_nonneg_left (energy hμ hD (mul_pos hh hs)) hs.le).trans
    (mul_le_mul_of_nonneg_right hns (by positivity))

omit [IsProbabilityMeasure μ] in
theorem tail_point (hρ : 0 < ρ) (hg : ∀ t : ℝ, δ ≤ |t| → ‖charFun μ t‖ ≤ ρ)
    (hn : 2 ≤ n) (h t : ℝ) :
    bell (h*t) * ‖freq μ n t - cut μ δ n t‖ ≤ (ρ^n/ρ^2) * tailWeight μ n h t := by
  unfold cut tailWeight
  split
  next =>
    rw [sub_self,norm_zero,mul_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (bell_pos _).le (sq_nonneg _))
  next hlarge =>
    rw [sub_zero,freq,norm_pow]
    have hl := hg _ (le_of_not_ge hlarge)
    calc
      _ = bell (h*t) * (‖charFun μ ((√n)⁻¹*t)‖^(n-2) * ‖charFun μ ((√n)⁻¹*t)‖^2) := by
        rw [← pow_add,Nat.sub_add_cancel hn]
      _ ≤ bell (h*t) * (ρ^(n-2) * ‖charFun μ ((√n)⁻¹*t)‖^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) hl _) (sq_nonneg _)) (bell_pos _).le
      _ = _ := by rw [pow_sub₀ _ hρ.ne' hn]; ring

theorem freq_int (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ)
    (hh : 0 < h) (z : ℝ) :
    Integrable (fun t => (bell (h*t):ℂ) * (wave t (-z) * freq μ n t)) := by
  refine (bell_int hh).mono' (by unfold wave freq; fun_prop) (ae_of_all _ fun t => ?_)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (bell_pos _),
    norm_wave,one_mul,← char_norm]
  exact mul_le_of_le_one_right (bell_pos _).le (norm_charFun_le_one _)

theorem ref_int (hh : 0 < h) (σ z : ℝ) :
    Integrable (fun t => (bell (h*t):ℂ) * (wave t (-z) * (bell (σ*t):ℂ))) := by
  refine (bell_int hh).mono' (by unfold wave; fun_prop) (ae_of_all _ fun t => ?_)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (bell_pos _),
    norm_wave,one_mul]
  exact mul_le_of_le_one_right (bell_pos _).le (bell_le _)

theorem freq_error (hμ : μ ≤ D • volume) (hD : D ≠ ∞)
    (hσ : 0 < σ) (hρ : 0 < ρ)
    (hg : ∀ t : ℝ, δ ≤ |t| → ‖charFun μ t‖ ≤ ρ)
    (hc : ∀ u : ℝ, |u| ≤ δ → ‖charFun μ u‖ ≤ exp (-(σ*u)^2/4))
    (hn : 2 ≤ n) (hh : 0 < h) (z : ℝ) :
    ‖(∫ t, (bell (h*t):ℂ) * (wave t (-z) * freq μ n t)) -
      (∫ t, (bell (h*t):ℂ) * (wave t (-z) * (bell (σ*t):ℂ)))‖ ≤
      (∫ t, coreErr μ δ σ n t) + n * ρ^n * (D.toReal * Z^2 / ρ^2) := by
  have hp : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) hn
  have hi := err_int hσ hc hp
  have hj := (weight_int μ n hh).const_mul (ρ^n/ρ^2)
  rw [← integral_sub (freq_int μ n hh z) (ref_int hh σ z)]
  refine (norm_integral_le_of_norm_le (hi.add hj) (ae_of_all _ fun t => ?_)).trans ?_
  · change ‖(bell (h*t):ℂ) * (wave t (-z) * freq μ n t) -
        (bell (h*t):ℂ) * (wave t (-z) * (bell (σ*t):ℂ))‖ ≤
      coreErr μ δ σ n t + (ρ^n/ρ^2) * tailWeight μ n h t
    rw [← mul_sub,← mul_sub,norm_mul,norm_mul,norm_wave,one_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (bell_pos _),add_comm]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _
      (cut μ δ n t) _) (bell_pos _).le).trans ?_
    rw [mul_add]
    exact add_le_add (tail_point hρ hg hn h t)
      (mul_le_of_le_one_left (norm_nonneg _) (bell_le _))
  · simp only [Pi.add_apply]
    rw [integral_add hi hj,integral_const_mul]
    refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left (weight_bound hμ hD hp hh)
      (show 0 ≤ ρ^n/ρ^2 by positivity)).trans_eq ?_)
    ring

theorem approx (hμ : μ ≤ D • volume) (hD : D ≠ ∞)
    (hσ : 0 < σ) (hm : (∫ x, x ∂μ) = 0) (hv : (∫ x, x^2 ∂μ) = σ^2) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ h : ℝ, 0 < h → ∀ z : ℝ,
      ‖(∫ t, (bell (h*t):ℂ) * (wave t (-z) * freq μ n t)) -
        (∫ t, (bell (h*t):ℂ) * (wave t (-z) * (bell (σ*t):ℂ)))‖ ≤ e n := by
  obtain ⟨δ,hδ,hc⟩ := local_gauss hσ hm hv
  obtain ⟨ρ,hρ,hρ',hg⟩ := gap (Measure.absolutelyContinuous_of_le_smul hμ) hδ
  refine ⟨fun n => (∫ t, coreErr μ δ σ n t) + n * ρ^n * (D.toReal * Z^2 / ρ^2),?_,?_⟩
  · have H := (coreErr_zero hσ hm hv hδ hc).add
      ((tendsto_self_mul_const_pow_of_lt_one hρ.le hρ').mul_const (D.toReal * Z^2 / ρ^2))
    rw [zero_mul,add_zero] at H
    exact H
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact fun _ hh z => freq_error hμ hD hσ hρ hg hc hn hh z

end
end KiwiLean.P5a.Tiny
