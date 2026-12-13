import KiwiLean.P4a.StrictMix

/-! Deterministic triangular structure of each slow-fast block.
The residual pulse is the slow channel after orthogonal projection off
the contemporaneous fast coordinate. The strict one-channel energy bound
will make the infinite Schur complement strictly positive. -/
namespace KiwiLean.P4a
open Set MeasureTheory Real
noncomputable section

def residualPulse (a l b u : ℝ) :=
  b * response a l u - b/(a+l) * impulse l u

def rowCoeff (a l b t : ℝ) := b * (2*l/(a+l)) * overlap a l t

variable {a b l t : ℝ}

theorem impulse_shift (l t u : ℝ) :
    impulse l (u+t) = exp (-l*t) * impulse l u := by
  simp only [impulse,mul_add,exp_add]
  ring

theorem residualPulse_shift (ha : 0 < a) (hl : a < l) (b t u : ℝ) :
    residualPulse a l b (u+t) = exp (-a*t) * residualPulse a l b u +
      rowCoeff a l b t * impulse l u := by
  have hp := ha.trans hl
  have hg := sub_pos.mpr hl
  unfold residualPulse rowCoeff response impulse overlap
  rw [mul_add (-a) u t,mul_add (-l) u t,exp_add,exp_add]
  field_simp
  ring

theorem residualPulse_orthogonal (ha : 0 < a) (hl : a < l) (b : ℝ) :
    (∫ u in Ioi (0 : ℝ), residualPulse a l b u * impulse l u) = 0 := by
  have hp := ha.trans hl
  have h₁ : IntegrableOn (fun u ↦ response a l u * impulse l u) (Ioi (0 : ℝ)) := by
    have hh := response_lag_integrable ha hl hp 0
    simp only [add_zero] at hh
    simp_rw [impulse,mul_left_comm (response a l _)]
    exact hh.const_mul _
  have h₂ : IntegrableOn (fun u ↦ impulse l u * impulse l u) (Ioi (0 : ℝ)) := by
    have hh := lag_integrable hp hp 0
    simp only [add_zero] at hh
    simp_rw [impulse,mul_mul_mul_comm (√(2*l)) _ (√(2*l))]
    exact hh.const_mul _
  have hunit := impulse_integral hp 0
  simp only [add_zero,mul_zero,exp_zero] at hunit
  simp_rw [residualPulse,sub_mul,mul_assoc]
  rw [integral_sub (h₁.const_mul _) (h₂.const_mul _),integral_const_mul,
    integral_const_mul,impulse_response_cross ha hl,hunit,mul_one,mul_one_div,sub_self]

theorem row_strict (ha : 0 < a) (hl : a < l) (hb : 0 < b) (ht : 0 < t) :
    (rowCoeff a l b t)^2 / (1 - exp (-l*t)^2) <
      (1 - exp (-a*t)^2) * (b^2*l/(a*(a+l)^2)) := by
  have hp := ha.trans hl
  have hd := decay_gap hp ht
  have hh := strict_mix ha hl ht
  rw [mass,mass,div_mul_div_comm,lt_div_iff₀ (by positivity)] at hh
  rw [div_lt_iff₀ hd]
  unfold rowCoeff
  field_simp
  simp only [neg_mul] at hh
  linarith only [hh]

#print axioms residualPulse_shift
#print axioms residualPulse_orthogonal
#print axioms row_strict
end
end KiwiLean.P4a
