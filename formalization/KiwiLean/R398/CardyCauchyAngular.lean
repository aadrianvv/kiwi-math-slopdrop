import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Tactic

/-! Angular averages of the area Cauchy kernel. Outside the
circle use the complex mean-value property directly. Inside,
inversion on the unit circle turns the kernel into a holomorphic
function with zero value at the center. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open Set Metric Complex MeasureTheory intervalIntegral Real
open scoped ENNReal ComplexConjugate Topology
noncomputable section

theorem circleAverage_cauchy_outside {z : ℂ} {r : ℝ} (rp : 0 < r) (ho : r < ‖z‖) :
    circleAverage (fun w : ℂ => (z-w)⁻¹) 0 r = z⁻¹ := by
  have nz (w : ℂ) (hw : w ∈ closedBall (0:ℂ) r) : z-w ≠ 0 := by
    intro eq
    have wz : z = w := sub_eq_zero.mp eq
    have wn : ‖w‖ ≤ r := by simpa only [mem_closedBall,dist_zero_right] using hw
    exact ho.not_ge (wz.symm ▸ wn)
  have diff : DiffContOnCl ℂ (fun w : ℂ => (z-w)⁻¹) (ball 0 |r|) := by
    rw [abs_of_pos rp]
    apply DiffContOnCl.mk_ball
    · exact ((differentiableOn_const z).sub differentiableOn_id).inv (fun w hw => nz w (ball_subset_closedBall hw))
    · exact ((continuous_const.sub continuous_id).continuousOn).inv₀ nz
  simpa only [sub_zero] using diff.circleAverage

theorem circleAverage_cauchy_inside {z : ℂ} {r : ℝ} (hi : ‖z‖ < r) :
    circleAverage (fun w : ℂ => (z-w)⁻¹) 0 r = 0 := by
  have rp : 0 < r := (norm_nonneg _).trans_lt hi
  let F : ℂ → ℂ := fun v => (z-((r:ℂ)*v+0))⁻¹
  let G : ℂ → ℂ := fun v => v/(z*v-r)
  have nz (v : ℂ) (hv : v ∈ closedBall (0:ℂ) 1) : z*v-(r:ℂ) ≠ 0 := by
    intro eq
    have ve : z*v = (r:ℂ) := sub_eq_zero.mp eq
    have h := congrArg norm ve
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp] at h
    have vn : ‖v‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using hv
    have le := mul_le_mul_of_nonneg_left vn (norm_nonneg z)
    linarith only [h,le,hi]
  rw [circleAverage_eq_circleAverage_zero_one]
  change circleAverage F 0 1 = 0
  rw [← circleAverage_zero_one_congr_inv (f := F)]
  calc
    _ = circleAverage G 0 1 := by
      apply circleAverage_congr_sphere
      intro v hv
      have hv' : v ∈ sphere (0:ℂ) 1 := by rwa [abs_one] at hv
      have vv : v ≠ 0 := norm_ne_zero_iff.mp
        ((show ‖v‖ = 1 by simpa only [mem_sphere,dist_zero_right] using hv').trans_ne one_ne_zero)
      change (z-((r:ℂ)*v⁻¹+0))⁻¹ = v/(z*v-r)
      rw [add_zero,show z-(r:ℂ)*v⁻¹ = (z*v-r)/v by field_simp [vv],inv_div]
    _ = G 0 := by
      have diff : DiffContOnCl ℂ G (ball 0 |(1:ℝ)|) := by
        rw [abs_one]
        apply DiffContOnCl.mk_ball
        · exact differentiableOn_id.div
            ((differentiableOn_id.const_mul z).sub_const (r:ℂ)) (fun v hv => nz v (ball_subset_closedBall hv))
        · exact continuousOn_id.div
            (((continuous_id.const_mul z).sub continuous_const).continuousOn) nz
      exact diff.circleAverage
    _ = 0 := by simp [G]

theorem angular_integral_eq_circleAverage {F : ℂ → ℂ} (r : ℝ) :
    (∫ θ in Ioo (-Real.pi) Real.pi, F (Complex.polarCoord.symm (r,θ))) =
      (2*Real.pi) • circleAverage F 0 r := by
  have eq (θ : ℝ) : Complex.polarCoord.symm (r,θ) = circleMap 0 r θ := by
    rw [Complex.polarCoord_symm_apply,circleMap,zero_add,Complex.exp_mul_I]
    simp only [← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp_rw [eq]
  have h := circleAverage_eq_integral_add (f := F) (R := r) (c := (0:ℂ)) (-Real.pi)
  rw [intervalIntegral.integral_comp_add_right (fun θ : ℝ => F (circleMap 0 r θ)) (-Real.pi)] at h
  rw [zero_add,show 2*Real.pi+(-Real.pi) = Real.pi by ring] at h
  have nn : -Real.pi ≤ Real.pi := by linarith only [Real.pi_pos]
  rw [intervalIntegral.integral_of_le nn,← restrict_Ioo_eq_restrict_Ioc] at h
  rw [h,smul_smul,mul_inv_cancel₀ (by positivity : 2*Real.pi ≠ 0),one_smul]

#print axioms circleAverage_cauchy_outside
#print axioms circleAverage_cauchy_inside
#print axioms angular_integral_eq_circleAverage

end
end KiwiLean.R398.Arm.Transform.Stop.Peel

