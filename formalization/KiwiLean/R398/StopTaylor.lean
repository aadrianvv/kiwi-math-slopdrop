import KiwiLean.R398.StopPower

/-!
# Taylor estimates without an order assumption on the angular jump

Differentiate the Taylor polynomial with a moving center and a fixed
destination. All but the last derivative cancel. The estimate works
for a complex-valued solution, in either direction of the step.
-/

namespace KiwiLean.R398.Arm.Transform.Stop

open KiwiLean.R404.Triangular Complex Set Filter MeasureTheory Radial
open scoped Real Topology
noncomputable section

def quadratic (s : ℂ) (y t : ℝ) :=
  value s t + first s t * ((y-t:ℝ):ℂ) + second s t / 2 * ((y-t:ℝ):ℂ)^2

theorem quadratic_deriv (s : ℂ) (y : ℝ) {t : ℝ} (h : t ∈ Ioo (0:ℝ) (2*π)) :
    HasDerivAt (quadratic s y) (third s t / 2 * ((y-t:ℝ):ℂ)^2) t := by
  have p := Ioo_subset_Ico_self h
  have d := ((hasDerivAt_id' t).const_sub y).ofReal_comp
  have q := ((value_deriv s p).add ((first_deriv s p).mul d)).add
    (((second_deriv s h).div_const 2).mul (d.pow 2))
  apply q.congr_deriv
  rw [Pi.pow_apply]
  push_cast
  ring

theorem quadratic_error {x y C : ℝ} (s : ℂ) (cp : 0 ≤ C)
    (seg : uIcc x y ⊆ Ioo (0:ℝ) (2*π))
    (bound : ∀ t ∈ uIcc x y, ‖third s t‖ ≤ C) :
    ‖value s y - quadratic s y x‖ ≤ C * |y-x|^3 := by
  have step (t : ℝ) (ht : t ∈ uIcc x y) :
      ‖third s t / 2 * ((y-t:ℝ):ℂ)^2‖ ≤ C * |y-x|^2 := by
    rw [norm_mul,norm_div,norm_pow,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (by linarith only [bound t ht,cp])
      (pow_le_pow_left₀ (abs_nonneg _) (abs_sub_right_of_mem_uIcc ht) 2)
      (sq_nonneg _) cp
  have m := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (quadratic_deriv s y (seg ht)).hasDerivWithinAt) step (convex_uIcc x y)
      left_mem_uIcc right_mem_uIcc
  rw [show quadratic s y y = value s y by simp [quadratic],Real.norm_eq_abs,mul_assoc,
    ← pow_succ] at m
  exact m

theorem value_error {x y A : ℝ} (s : ℂ) (seg : uIcc x y ⊆ Ioo (0:ℝ) (2*π))
    (bound : ∀ t ∈ uIcc x y, ‖first s t‖ ≤ A) :
    ‖value s y - value s x‖ ≤ A * |y-x| := by
  rw [← Real.norm_eq_abs]
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (value_deriv s (Ioo_subset_Ico_self (seg ht))).hasDerivWithinAt) bound
      (convex_uIcc x y) left_mem_uIcc right_mem_uIcc

def linearTime (s : ℂ) (v t : ℝ) := decay s t * (1 - s * ((v-t:ℝ):ℂ))

theorem linearTime_deriv (s : ℂ) (v t : ℝ) :
    HasDerivAt (linearTime s v) (decay s t * s^2 * ((v-t:ℝ):ℂ)) t := by
  have d := ((hasDerivAt_id' t).const_sub v).ofReal_comp
  apply ((decay_deriv s t).mul ((d.const_mul s).const_sub 1)).congr_deriv
  push_cast
  ring

theorem time_error {s : ℂ} (line : s.re = 1) {t v : ℝ} (p : 0 ≤ t) (le : t ≤ v) :
    ‖decay s v - linearTime s v t‖ ≤ ‖s‖^2 * (v-t)^2 := by
  have a (x : ℝ) (h : x ∈ Ico t v) :
      ‖decay s x * s^2 * ((v-x:ℝ):ℂ)‖ ≤ ‖s‖^2 * (v-t) := by
    rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr h.2.le)]
    exact mul_le_mul (mul_le_of_le_one_left (sq_nonneg _) (decay_le line (p.trans h.1)))
      (sub_le_sub_left h.1 _) (sub_nonneg.mpr h.2.le) (sq_nonneg _)
  have m := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun x _ => (linearTime_deriv s v x).hasDerivWithinAt) a v (right_mem_Icc.mpr le)
  rw [show linearTime s v v = decay s v by simp [linearTime],mul_assoc,← sq] at m
  exact m

end
end KiwiLean.R398.Arm.Transform.Stop
