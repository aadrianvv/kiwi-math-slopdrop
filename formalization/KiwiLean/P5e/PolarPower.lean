import KiwiLean.P5e.PolarLine
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Second directional derivative of a radial power times a scalar
function. The calculation works for every real homogeneity degree. -/
namespace KiwiLean.P5e.Cone.Mesh.Polar
open Filter Real
open scoped Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {x : E}

def lift (q : ℝ) (f : E → ℝ) (x : E) := ‖x‖^q * f x

theorem smooth_lift (hx : x ≠ 0) (hf : ContDiffAt ℝ 2 f x) (q : ℝ) :
    ContDiffAt ℝ 2 (lift q f) x := by
  have hn : ContDiffAt ℝ 2 norm x := contDiffAt_norm ℝ hx
  exact (hn.rpow_const_of_ne (norm_pos_iff.mpr hx).ne').mul hf

private theorem power_line (hx : x ≠ 0) (v : E) (q : ℝ) :
    HasDerivAt (fun t ↦ ‖ray x v t‖^q) (q * ‖x‖^(q-2) * inner ℝ v x) 0 := by
  have hh (t : ℝ) : (‖ray x v t‖^2)^(q/2) = ‖ray x v t‖^q := by
    rw [← Real.rpow_natCast_mul (norm_nonneg _),show (↑(2:ℕ):ℝ)*(q/2)=q by push_cast; ring]
  have hr := (ray_deriv x v).norm_sq.rpow_const (p := q/2)
    (Or.inl (show ‖ray x v 0‖^2 ≠ 0 by rw [ray_zero]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr hx)))
  simp only [hh,ray_zero] at hr
  apply hr.congr_deriv
  rw [← Real.rpow_natCast_mul (norm_nonneg _),
    show (↑(2:ℕ):ℝ)*(q/2-1)=q-2 by push_cast; ring,real_inner_comm v x]
  ring

private theorem proj_line (x v : E) :
    HasDerivAt (fun t ↦ inner ℝ v (ray x v t)) (‖v‖^2) 0 := by
  have hh := HasDerivAt.inner ℝ (hasDerivAt_const (0:ℝ) v) (ray_deriv x v)
  simpa only [real_inner_self_eq_norm_sq,inner_zero_left,add_zero] using hh

theorem first_lift (hx : x ≠ 0) (hf : ContDiffAt ℝ 2 f x) (q : ℝ) (v : E) :
    first (lift q f) v x =
      q * ‖x‖^(q-2) * inner ℝ v x * f x + ‖x‖^q * first f v x := by
  have hh := (power_line hx v q).mul (first_line (hf.differentiableAt (by simp)) v)
  rw [ray_zero] at hh
  exact (first_line ((smooth_lift hx hf q).differentiableAt (by simp)) v).unique hh

theorem second_lift (hx : x ≠ 0) (hf : ContDiffAt ℝ 2 f x) (q : ℝ) (v : E) :
    second (lift q f) v x =
      ‖x‖^q * second f v x +
      (2*q*‖x‖^(q-2)) * (inner ℝ v x * first f v x) +
      (q*‖x‖^(q-2)*f x) * ‖v‖^2 +
      (q*(q-2)*‖x‖^(q-4)*f x) * (inner ℝ v x)^2 := by
  have h₁ := (((power_line hx v (q-2)).const_mul q).mul (proj_line x v)).mul
    (first_line (hf.differentiableAt (by simp)) v)
  have h₂ := (power_line hx v q).mul (second_line hf v)
  have he := h₁.add h₂
  refine (second_line (smooth_lift hx hf q) v).unique
    ((he.congr_of_eventuallyEq ?_).congr_deriv ?_)
  · filter_upwards [(ray_tendsto x v).eventually (hf.eventually (by simp)),
      (ray_tendsto x v).eventually (eventually_ne_nhds hx)] with t ht ht'
    exact first_lift ht' ht q v
  · simp only [Pi.mul_apply,ray_zero,show q-2-2=q-4 by ring]
    ring

#print axioms second_lift
end
end KiwiLean.P5e.Cone.Mesh.Polar
