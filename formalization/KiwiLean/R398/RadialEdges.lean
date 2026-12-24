import KiwiLean.R398.RadialFlux

/-!
# Quantitative boundary agreement for the radial test

The left edge has quadratic contact with the reciprocal-cosine
transform. At the right edge, integrating the two-thirds derivative
singularity yields a one-third modulus of continuity.
-/

namespace KiwiLean.R398.Arm.Transform.Radial

open KiwiLean.R404.Triangular Complex Set Filter Metric
open scoped Real Topology
noncomputable section

theorem near_zero {s : ℂ} (lo : 0 ≤ s.re) {x : ℝ} (h : x ∈ Icc (0:ℝ) π) :
    ‖value s x - transform s‖ ≤ ‖s‖ * x^2 := by
  have step (t : ℝ) (ht : t ∈ Icc (0:ℝ) x) :
      HasDerivWithinAt (value s) (first s t) (Icc 0 x) t := by
    apply HasDerivAt.hasDerivWithinAt
    exact value_deriv s ⟨ht.1,by linarith [ht.2,h.2,Real.pi_pos]⟩
  have bound (t : ℝ) (ht : t ∈ Ico (0:ℝ) x) : ‖first s t‖ ≤ ‖s‖ * x :=
    (first_small lo ⟨ht.1,ht.2.le.trans h.2⟩).trans
      (mul_le_mul_of_nonneg_left ht.2.le (norm_nonneg _))
  have b := norm_image_sub_le_of_norm_deriv_le_segment' step bound x (right_mem_Icc.mpr h.1)
  rw [value_zero,sub_zero,mul_assoc,← pow_two] at b
  exact b

def barrier (s : ℂ) (a t : ℝ) : ℝ :=
  3 * edgeConstant * ‖s‖ * ((2*π-a)^(1/3:ℝ) - (2*π-t)^(1/3:ℝ))

theorem barrier_continuous (s : ℂ) (a : ℝ) : Continuous (barrier s a) := by
  unfold barrier
  exact continuous_const.mul (continuous_const.sub
    (Continuous.rpow_const (by fun_prop) (fun _ => Or.inr (by norm_num))))

theorem barrier_deriv (s : ℂ) (a : ℝ) {t : ℝ} (hi : t < 2*π) :
    HasDerivAt (barrier s a) (edgeConstant * ‖s‖ * (2*π-t)^(-(2/3:ℝ))) t := by
  have h := ((hasDerivAt_id' t).const_sub (2*π)).rpow_const (p := 1/3)
    (Or.inl (sub_pos.mpr hi).ne')
  apply ((h.const_sub ((2*π-a)^(1/3:ℝ))).const_mul (3 * edgeConstant * ‖s‖)).congr_deriv
  rw [show (1/3:ℝ)-1 = -(2/3:ℝ) by norm_num]
  ring

theorem near_right {s : ℂ} (lo : 0 ≤ s.re) {x : ℝ} (h : x ∈ Icc π (2*π)) :
    ‖1 - value s x‖ ≤ 3 * edgeConstant * ‖s‖ * (2*π-x)^(1/3:ℝ) := by
  let f := fun t => value s t - value s x
  have c : ContinuousOn f (Icc x (2*π)) :=
    ((value_continuous s).sub continuous_const).continuousOn
  have step (t : ℝ) (ht : t ∈ Ico x (2*π)) :
      HasDerivWithinAt f (first s t) (Ici t) t :=
    ((value_deriv s ⟨Real.pi_pos.le.trans (h.1.trans ht.1),ht.2⟩).sub_const _).hasDerivWithinAt
  have start : ‖f x‖ ≤ barrier s x x := by simp [f,barrier]
  have b := image_norm_le_of_norm_deriv_right_le_deriv_boundary' c step start
    (barrier_continuous s x).continuousOn
    (B' := fun t => edgeConstant * ‖s‖ * (2*π-t)^(-(2/3:ℝ)))
    (fun _ ht => (barrier_deriv s x ht.2).hasDerivWithinAt)
    (fun t ht => first_large lo ⟨h.1.trans ht.1,ht.2⟩) (right_mem_Icc.mpr h.2)
  simpa only [f,value_right lo,barrier,sub_self,Real.zero_rpow (by norm_num : (1/3:ℝ) ≠ 0),
    sub_zero] using b

end
end KiwiLean.R398.Arm.Transform.Radial
