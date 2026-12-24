import KiwiLean.P5e.RotMean

/-! A clipped complex Gaussian increment is a mixture of uniform
circle measures, including a possible atom at the centre. -/
namespace KiwiLean.P5e.Wedge
open MeasureTheory ProbabilityTheory Real Metric
noncomputable section

def jump (b : ℂ) (δ : ℝ) (x : Plane) : ℂ :=
  if ‖b * point x‖ ≤ δ then b * point x else 0

theorem point_meas : Measurable point := by
  have he : point = fun x ↦ (x.1 : ℂ) + (x.2 : ℂ)*Complex.I := by
    funext x
    apply Complex.ext <;> simp [point]
  rw [he]
  fun_prop

theorem jump_meas (b : ℂ) (δ : ℝ) : Measurable (jump b δ) := by
  have hm : Measurable (fun x ↦ b * point x) := measurable_const.mul point_meas
  exact Measurable.ite (measurableSet_le hm.norm measurable_const) hm measurable_const

theorem jump_le (b : ℂ) {δ : ℝ} (hd : 0 ≤ δ) (x : Plane) : ‖jump b δ x‖ ≤ δ := by
  unfold jump
  split
  · assumption
  · rwa [norm_zero]

theorem jump_turn (b : ℂ) (δ : ℝ) (x : Plane) (θ : ℝ) :
    jump b δ (turn θ x) = jump b δ x * circleMap 0 1 θ := by
  simp only [jump,point_turn,← mul_assoc, norm_mul _ (circleMap 0 1 θ),
    norm_circleMap_zero,abs_one,mul_one,ite_mul,zero_mul]

theorem jump_mean {F : ℂ → ℂ} {M δ : ℝ} {z : ℂ}
    (h : ℝ) (b : ℂ) (hd : 0 ≤ δ) (hf : Measurable F) (hb : ∀ w, ‖F w‖ ≤ M)
    (ha : ∀ w ∈ closedBall z δ, DifferentiableAt ℂ F w) :
    (∫ x, F (z + jump b δ x) ∂planar h) = F z := by
  refine rotational_mean h (hf.comp (measurable_const.add (jump_meas b δ))) (fun _ ↦ hb _) ?_
  intro x
  let G := fun w : ℂ ↦ F (z + jump b δ x * w)
  have hg : DifferentiableOn ℂ G (closure (ball 0 |(1:ℝ)|)) := by
    intro w hw
    have hu := closure_ball_subset_closedBall hw
    rw [mem_closedBall,dist_zero_right,abs_one] at hu
    have hl : z + jump b δ x * w ∈ closedBall z δ := by
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hu).trans (jump_le b hd x)
    exact ((ha _ hl).comp w (show DifferentiableAt ℂ
      (fun a : ℂ ↦ z + jump b δ x * a) w from by fun_prop)).differentiableWithinAt
  have he := DiffContOnCl.circleAverage (c := (0:ℂ)) (R := 1) hg.diffContOnCl
  simp only [jump_turn]
  simpa only [Real.circleAverage_def,G,mul_zero,add_zero] using he

#print axioms jump_mean
end
end KiwiLean.P5e.Wedge