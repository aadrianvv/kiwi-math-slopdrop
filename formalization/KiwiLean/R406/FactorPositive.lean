import KiwiLean.R406.FactorOrigin
import KiwiLean.R406.FactorRays

/-! A positive real value on a rotated ray forces a zero on the original ray. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace PositiveProduct
variable {g : ℂ → ℂ} {E : ℕ → ℝ} (P : PositiveProduct g E) (h : Pentagon g)
include P h

theorem far_norm {t : ℝ} (ht : 0 ≤ t) : 1 < ‖g (ω^2 * t)‖ := by
  have one : 1 < ‖g 0‖ := by
    rw [P.origin_value h,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (by
      have := Real.sqrt_nonneg 5; linarith)]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5), Real.sqrt_nonneg 5]
  have neg : (ω^2).re ≤ 0 := by
    have trig := Real.sin_sq_add_cos_sq α
    have cos : Real.cos α ≤ Real.cos (π/3) := Real.cos_le_cos_of_nonneg_of_le_pi
      (by positivity) (by linarith [α_lt,pi_pos]) (by unfold α;linarith [pi_pos])
    rw [Real.cos_pi_div_three] at cos
    rw [sq,Complex.mul_re,re_ω,im_ω]
    nlinarith [α_cos]
  have b : 1 ≤ ‖g (ω^2 * t) / g 0‖ := by
    refine ge_of_tendsto (P.prod _).norm (Eventually.of_forall (fun s => Finset.one_le_prod₀ ?_))
    intro i _
    refine le_trans ?_ (Complex.re_le_norm _)
    simp only [Complex.sub_re,Complex.one_re,Complex.div_ofReal_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    linarith [div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg neg ht) (P.pos i).le]
  rw [norm_div,le_div_iff₀ (norm_pos_iff.mpr h.nonzero),one_mul] at b
  exact one.trans_le b

theorem lower_positive_iff {t : ℝ} (ht : 0 ≤ t) :
    (∃ s : ℝ, 0 < s ∧ g (conj ω * t) = s) ↔ g t = 0 := by
  constructor
  · rintro ⟨s,sp,es⟩
    have e := P.reflect h (conj ω * t)
    rw [map_mul,starRingEnd_self_apply,Complex.conj_ofReal,es,Complex.conj_ofReal] at e
    have a := h (t:ℂ)
    rw [e,es] at a
    have b := h.at_rotate (t:ℂ)
    rw [e] at b
    have c : (g (ω^2 * t) * (1 + s) - 1) * g t = 0 := by
      linear_combination (1 + (s:ℂ)) * b - a
    refine (mul_eq_zero.mp c).resolve_left fun eq => ?_
    have d := sub_eq_zero.mp eq
    apply_fun (fun z : ℂ => ‖z‖) at d
    have ns : ‖1 + (s:ℂ)‖ = 1+s := by
      rw [←Complex.ofReal_one,←Complex.ofReal_add, Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (by linarith)]
    rw [norm_mul,ns,norm_one] at d
    nlinarith [P.far_norm h ht]
  · intro gz
    exact ⟨1,one_pos,by rw [Complex.ofReal_one,h.one_iff]; left; rwa [←mul_assoc,ω_mul_conj,one_mul]⟩

end PositiveProduct
end KiwiLean.R406
