module

public import KiwiLean.P5a.TinyEnergy
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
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


/-- Characteristic functions of the variance-stabilized sums. -/
def freq (μ : Measure ℝ) (n : ℕ) (t : ℝ) : ℂ := charFun μ ((√n)⁻¹*t)^n

def normLaw (μ : Measure ℝ) (n : ℕ) : Measure ℝ :=
  (sumLaw μ n).map ((√n)⁻¹ * ·)

instance normLaw_prob (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (normLaw μ n) := by
  unfold normLaw
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem char_norm (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) (t : ℝ) :
    charFun (normLaw μ n) t = freq μ n t := by
  rw [normLaw,charFun_map_mul,char_sum,freq]

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {σ : ℝ}

omit [IsProbabilityMeasure μ] in
private theorem normalized (hσ : 0 < σ) (hm : (∫ x, x ∂μ) = 0)
    (hv : (∫ x, x^2 ∂μ) = σ^2) :
    (∫ x, σ⁻¹ * x ∂μ) = 0 ∧ (∫ x, ((σ⁻¹ * ·) ^ 2 : ℝ → ℝ) x ∂μ) = 1 := by
  constructor
  · rw [integral_const_mul,hm,mul_zero]
  · simp only [Pi.pow_apply,mul_pow,integral_const_mul,hv]
    field_simp

theorem freq_tendsto (hσ : 0 < σ) (hm : (∫ x, x ∂μ) = 0)
    (hv : (∫ x, x^2 ∂μ) = σ^2) (t : ℝ) :
    Tendsto (fun n => freq μ n t) atTop (𝓝 (bell (σ*t):ℂ)) := by
  obtain ⟨h0,h1⟩ := normalized hσ hm hv
  have H := tendsto_charFun_inv_sqrt_mul_pow (X := (σ⁻¹ * ·)) (P := μ)
    (by fun_prop) h0 h1 (σ*t)
  have he (n : ℕ) : σ⁻¹ * ((√n)⁻¹ * (σ*t)) = (√n)⁻¹ * t := by
    rw [mul_left_comm _ ((√n)⁻¹),inv_mul_cancel_left₀ hσ.ne']
  simp_rw [charFun_map_mul,he] at H
  rw [bell,Complex.ofReal_exp]
  push_cast
  rw [Complex.ofReal_mul] at H
  exact H

/-- Uniform local Gaussian domination from just two moments. -/
theorem local_gauss (hσ : 0 < σ) (hm : (∫ x, x ∂μ) = 0)
    (hv : (∫ x, x^2 ∂μ) = σ^2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, |u| ≤ δ → ‖charFun μ u‖ ≤ exp (-(σ*u)^2/4) := by
  obtain ⟨h0,h1⟩ := normalized hσ hm hv
  have H := taylor_charFun_two (X := (σ⁻¹ * ·)) (P := μ) (by fun_prop) h0 h1
  have ht : Tendsto (fun u : ℝ => σ*u) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero,id_eq] using (tendsto_const_nhds (x := σ)).mul
      (tendsto_id (x := 𝓝 (0:ℝ)))
  have hsmall : ∀ᶠ u in 𝓝 (0:ℝ), (σ*u)^2 < 1 := by
    have h := ht.pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at h
    exact h.eventually (gt_mem_nhds zero_lt_one)
  have hbound := ht.eventually (H.bound (show (0:ℝ) < 1/4 by norm_num))
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp (hsmall.and hbound)
  refine ⟨δ/2,by positivity,fun u hu => ?_⟩
  have hu' : u ∈ Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    linarith
  obtain ⟨ha,hb⟩ := hs hu'
  change (σ*u)^2 < 1 at ha
  change ‖charFun (μ.map (σ⁻¹ * ·)) (σ*u) - (1 - (↑(σ*u):ℂ)^2/2)‖ ≤
    1/4 * ‖(σ*u)^2‖ at hb
  rw [charFun_map_mul,inv_mul_cancel_left₀ hσ.ne',Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)] at hb
  have he : ‖(1 - (↑(σ*u):ℂ)^2/2)‖ = 1 - (σ*u)^2/2 := by
    rw [show (1 - (↑(σ*u):ℂ)^2/2) = ((1 - (σ*u)^2/2:ℝ):ℂ) by simp,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  have hn := norm_le_norm_sub_add (charFun μ u) (1 - (↑(σ*u):ℂ)^2/2)
  rw [he] at hn
  linarith [Real.add_one_le_exp (-(σ*u)^2/4)]

end
end KiwiLean.P5a.Tiny
