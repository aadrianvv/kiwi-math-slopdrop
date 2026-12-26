import KiwiLean.R406.FactorAngles

/-! The continuous phase lifts the principal logarithm near each one-point, and can never have zero derivative. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace PositiveProduct
variable {g : ℂ → ℂ} {E : ℕ → ℝ} (P : PositiveProduct g E) (h : Pentagon g)
include P h

omit h in
theorem angle_not_flat (x : ℝ) : ¬ HasDerivAt (angleSum E) 0 x := by
  intro d
  have hp := P.pos 0
  have pos := div_pos (div_pos α_sin (phase_den_pos (x / E 0))) hp
  have D := (hasDerivAt_phase (x / E 0)).comp x ((hasDerivAt_id' x).div_const (E 0))
  have a := (d.sub D).deriv
  have b := P.angle_sub_mono.deriv_nonneg (x := x)
  rw [show (fun t => angleSum E t - phase (t/E 0)) =
    angleSum E - (phase ∘ fun t => t/E 0) from rfl, a] at b
  rw [mul_one_div] at b
  exact pos.not_ge (sub_nonneg.mp b)

theorem log_lift {x : ℝ} (z : g x = 0) (xp : 0 ≤ x) :
    (fun t : ℝ => (Complex.log (g (conj ω * t))).im) =ᶠ[𝓝 x]
      (fun t => angleSum E t - angleSum E x) := by
  have ax := (P.root_angle h xp).mp z
  have c : Continuous (angleSum E) := continuous_phase_sum P.pos P.summable
  have D : Tendsto (fun t => angleSum E t - angleSum E x) (𝓝 x) (𝓝 0) := by
    simpa using (c.tendsto x).sub (tendsto_const_nhds (x := angleSum E x))
  filter_upwards [D.eventually (Ioo_mem_nhds (neg_lt_zero.mpr pi_pos) pi_pos)] with t ht
  let v := angleSum E t - angleSum E x
  have e : g (conj ω * t) = ↑‖g (conj ω * t)‖ * Complex.exp (↑v * Complex.I) := by
    refine (P.rotated h t).trans ?_
    unfold v
    rw [Complex.ofReal_sub,sub_mul,Complex.exp_sub,ax,div_neg,div_one,mul_neg,neg_mul]
  have im : ((v:ℂ) * Complex.I).im = v := by simp
  change (Complex.log (g (conj ω * t))).im = v
  conv_lhs => rw [e]
  rw [Complex.log_ofReal_mul (norm_pos_iff.mpr (P.lower_ne h t)) (Complex.exp_ne_zero _),
    Complex.log_exp (by rw [im];exact ht.1) (by rw [im];exact ht.2.le),
    Complex.add_im,Complex.ofReal_im,zero_add,im]

end PositiveProduct
end KiwiLean.R406
