import KiwiLean.R398.StopShift

/-!
# From (4), (5), (7) and the tip moments (8) to angular motion
-/

namespace KiwiLean.R398.Arm.Transform.Stop

open KiwiLean.R404.Triangular Set Filter MeasureTheory Radial Real
open scoped Topology
noncomputable section

theorem Block.scaled_diff {B : Block} {f g : Config → ℝ} {d C : ℝ} (dp : 0 ≤ d)
    (fi : IntegrableOn f B.cell (siteLaw critical)) (gi : IntegrableOn g B.cell (siteLaw critical))
    (cmp : ∀ ω ∈ B.cell, |f ω - g ω| * d ≤ C) :
    |B.total f - B.total g| * d ≤ C * B.mass := by
  have est : ‖∫ ω in B.cell, (f ω-g ω)*d ∂siteLaw critical‖ ≤ C * B.mass := by
    apply norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
    intro ω mem
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg dp]
    exact cmp ω mem
  rw [integral_mul_const,integral_sub fi gi,Real.norm_eq_abs,abs_mul,abs_of_nonneg dp] at est
  exact est

theorem Block.Testable.variance (B : Block) (test : B.Testable) :
    B.mean (Stop.variance B.start) = B.energy - 6*B.time :=
  test.difference (fun w => dx B.start w ^ 2) (dt B.start) 6

namespace Driving

variable {B : Block} {ε K A : ℝ} {w : Config → ℝ} (drv : Driving B ε K A w)
include drv

theorem dist_range (ep : 0 < ε) (kp : 1 ≤ K) (far : 2*K*mesh ε ≤ B.start.angle) :
    distEnd B.start.angle ∈ Ioo (0:ℝ) (π+1) := by
  have u := mesh_pos ep
  have k := zero_lt_one.trans_le kp
  have h : B.start.angle ∈ Ioo (0:ℝ) (2*π) :=
    ⟨lt_of_lt_of_le (by positivity) far,sub_pos.mp (ep.trans_le drv.gap)⟩
  exact ⟨distEnd_pos h,(cot_distEnd h).2.trans_lt (by linarith)⟩

theorem angle_moments (test : B.Testable) (ep : 0 < ε) (kp : 1 ≤ K) (ap : 0 ≤ A)
    (ak : A ≤ K) (thin : 2*K*mesh ε ≤ ε) : Moments B ε K (drivingD A) := by
  have up := mesh_pos ep
  have mp := B.mass_nonneg
  have pn : 0 ≤ A * mesh ε ^ 3 * B.mass := by positivity
  have h (far : 2*K*mesh ε ≤ B.start.angle) : B.start.angle ∈ Ioo (0:ℝ) (2*π) :=
    ⟨(drv.dist_range ep kp far).1.trans_le (min_le_left _ _),sub_pos.mp (ep.trans_le drv.gap)⟩
  refine ⟨drv.gap,drv.jump,?_,?_⟩
  · intro far
    have d := distEnd_pos (h far)
    have a : |B.mean (centered B.start) - B.total w| * distEnd B.start.angle^2 ≤
        2*A*mesh ε^3*B.mass :=
      Block.scaled_diff (B := B) (sq_nonneg _) (test.2.2 (centered B.start))
        drv.integrable (drv.centered_error ep ap far)
    have b := mul_le_mul drv.mean (pow_le_pow_left₀ d.le (cot_distEnd (h far)).2 2)
      (sq_nonneg _) pn
    have f := abs_sub_le (B.mean (centered B.start)) (B.total w) 0
    rw [sub_zero,sub_zero] at f
    unfold drivingD
    linarith only [a,b,mul_le_mul_of_nonneg_right f (sq_nonneg (distEnd B.start.angle)),
      show 0 ≤ (A*(1+π) + 2*(π+1)*(5+π))*mesh ε^3*B.mass by positivity]
  · intro far
    have d := distEnd_pos (h far)
    have a : |B.energy - B.total (fun ω => w ω ^ 2)| * distEnd B.start.angle ≤
        2*(π+1)*(5+π)*mesh ε^3*B.mass :=
      Block.scaled_diff (B := B) d.le (test.2.2 (fun z => dx B.start z ^ 2))
        drv.second_int (drv.variance_error ep kp ak thin far)
    have b := mul_le_mul drv.second (cot_distEnd (h far)).2 d.le pn
    have f := abs_sub_le B.energy (B.total (fun ω => w ω ^ 2)) (6*B.time)
    rw [test.variance]
    unfold drivingD
    linarith only [a,b,mul_le_mul_of_nonneg_right f d.le,
      show 0 ≤ A*(3+π^2)*mesh ε^3*B.mass by positivity]

theorem motion (test : B.Testable) (ep : 0 < ε) (small : ε ≤ 1) (kp : 1 ≤ K) (ap : 0 ≤ A)
    (ak : A ≤ K) (thin : 2*K*mesh ε ≤ ε) (tiny : A*mesh ε ≤ 1/100) :
    Motion B ε K (drivingD A) speedC := by
  refine ⟨drv.angle_moments test ep kp ap ak thin,?_,drv.floor test ap ep,
    drv.bounce test ep small tiny⟩
  have up := mesh_pos ep
  have mp := B.mass_nonneg
  unfold speedC
  linarith only [drv.clock_lower test tiny,show 0 ≤ mesh ε ^ 2 * B.mass by positivity]

end Driving

end
end KiwiLean.R398.Arm.Transform.Stop
