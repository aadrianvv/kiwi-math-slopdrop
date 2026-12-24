import KiwiLean.R398.CardySCPrimitive

/-!
# Boundary phases of the fixed powers

One angular circuit crosses the branch cuts of the three prevertices
one by one. The two formulas below track the principal argument rather
than taking a fractional power of a product.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC

open Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

def τ : ℂ := direction (2*π/3)

theorem tau_unit : ‖τ‖ = 1 := unit _
theorem tau_ne : τ ≠ 1 := by
  intro eq
  have p := Real.sin_pos_of_pos_of_lt_pi (by positivity : 0 < 2*π/3) (by linarith [pi_pos])
  rw [← dir_im,← show τ = direction (2*π/3) from rfl,eq,Complex.one_im] at p
  exact p.false

theorem tau_cube : τ^3 = 1 := by
  rw [τ,pow_succ,pow_two,← dir_add,← dir_add,
    show 2*π/3+2*π/3+2*π/3 = 0+2*π by ring,periodic 0,dir_zero]

theorem tau_quad : τ^2 + τ + 1 = 0 := by
  apply (mul_left_cancel₀ (sub_ne_zero.mpr tau_ne))
  rw [mul_zero]
  linear_combination tau_cube

theorem dir_quarter : direction (π/2) = Complex.I := by
  apply Complex.ext <;> simp [dir_re,dir_im]

theorem dir_formula (t : ℝ) :
    direction t = ↑(cos t) + ↑(sin t) * Complex.I := by
  rw [formula,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]

theorem sine {t : ℝ} (p : 0 < t) (u : t < 2*π) : 0 < sin (t/2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

theorem dir_ne {a t : ℝ} (h : a < t) (h' : t < a + 2*π) :
    direction t ≠ direction a := by
  apply dist_pos.mp
  rw [chord]
  exact mul_pos (by norm_num) (abs_pos.mpr (sine (sub_pos.mpr h) (by linarith)).ne')

theorem chord_factor (t : ℝ) :
    1 - direction t = ↑(2*sin (t/2)) * direction (t/2-π/2) := by
  have c := Real.cos_two_mul (t/2)
  have s := Real.sin_two_mul (t/2)
  rw [mul_div_cancel₀ t (by norm_num : (2:ℝ) ≠ 0)] at c s
  apply Complex.ext
  · rw [Complex.sub_re,Complex.one_re,dir_re,Complex.re_ofReal_mul,dir_re,cos_sub_pi_div_two,c]
    linarith [sin_sq_add_cos_sq (t/2)]
  · rw [Complex.sub_im,Complex.one_im,dir_im,Complex.im_ofReal_mul,dir_im,sin_sub_pi_div_two,s]
    ring

theorem chord_arg {t : ℝ} (p : 0 < t) (u : t < 2*π) :
    (1 - direction t).arg = t/2 - π/2 := by
  rw [chord_factor,formula,Complex.exp_mul_I]
  exact Complex.arg_mul_cos_add_sin_mul_I (mul_pos (by norm_num) (sine p u))
    ⟨by linarith [pi_pos],by linarith [pi_pos]⟩

theorem limb_arg (a t : ℝ) : limb a (direction t) =
    ↑(‖limb a (direction t)‖) * direction ((1-direction (t-a)).arg * (-2/3)) := by
  rw [limb,Complex.norm_cpow_real,Complex.cpow_ofReal,root,← dir_add,
    show -a+t = t-a by ring,dir_formula ((1-direction (t-a)).arg * (-2/3))]

theorem limb_past {a t : ℝ} (h : a < t) (h' : t < a+2*π) : limb a (direction t) =
    ↑(‖limb a (direction t)‖) * direction ((a-t+π)/3) := by
  conv_lhs => rw [limb_arg]
  rw [chord_arg (sub_pos.mpr h) (by linarith)]
  congr 2
  ring

theorem limb_future {a t : ℝ} (h : t < a) (h' : a < t+2*π) : limb a (direction t) =
    ↑(‖limb a (direction t)‖) * direction ((a-t-π)/3) := by
  conv_lhs => rw [limb_arg]
  rw [← periodic (t-a),chord_arg (by linarith : 0 < t-a+2*π) (by linarith)]
  congr 2
  ring

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC
