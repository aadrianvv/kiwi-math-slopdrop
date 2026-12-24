import KiwiLean.R398.PeelChord

/-!
# A derivative defect controls boundary displacement on average

Work with the quotient F(z)/z, holomorphic across zero. Its
real-part deficit on the boundary is nonnegative, bounds the squared
chord error and has circle mean exactly the derivative deficit.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Boundary

open Set Filter MeasureTheory Metric Real
open scoped Topology
noncomputable section

structure Move (r : ℝ) where
  F : ℂ → ℂ
  regular : DiffContOnCl ℂ F (ball 0 1)
  zero : F 0 = 0
  boundary : ∀ t, ‖F (direction t)‖ ≤ 1
  defect : 1 - (deriv F 0).re ≤ r

namespace Move

variable {r : ℝ} (M : Move r)

def g := dslope M.F 0

theorem factor (z : ℂ) : z*M.g z = M.F z := by
  simpa only [smul_eq_mul,sub_zero,M.zero,g] using sub_smul_dslope M.F 0 z

theorem smooth : DiffContOnCl ℂ M.g (ball 0 1) := by
  have b := ball_mem_nhds (0:ℂ) zero_lt_one
  exact ⟨(Complex.differentiableOn_dslope b).mpr M.regular.1,
    (continuousOn_dslope (mem_of_superset b subset_closure)).mpr
      ⟨M.regular.2,M.regular.1.differentiableAt b⟩⟩

theorem size (t : ℝ) : ‖M.g (direction t)‖ = ‖M.F (direction t)‖ := by
  rw [← M.factor,norm_mul,unit,one_mul]

theorem distance (t : ℝ) : ‖M.g (direction t)-1‖ = dist (M.F (direction t)) (direction t) := by
  rw [dist_eq_norm,← M.factor,← mul_sub_one,norm_mul,unit,one_mul]

def lack (t : ℝ) := 1 - (M.g (direction t)).re

theorem squared (t : ℝ) : dist (M.F (direction t)) (direction t) ^ 2 ≤ 2*M.lack t := by
  have le : ‖M.g (direction t)‖ ^ 2 ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) ((M.size t).trans_le (M.boundary t))
  rw [← M.distance,Complex.sq_norm,Complex.normSq_sub,Complex.normSq_one,
    map_one,mul_one,← Complex.sq_norm,lack]
  linarith only [le]

theorem nonneg (t : ℝ) : 0 ≤ M.lack t := by
  linarith only [M.squared t,sq_nonneg (dist (M.F (direction t)) (direction t))]

theorem on_circle : ContinuousOn M.g (sphere 0 1) :=
  M.smooth.2.mono (sphere_subset_closedBall.trans_eq (closure_ball _ one_ne_zero).symm)

theorem cont : Continuous M.lack := by
  have h : Continuous (M.g ∘ direction) :=
    M.on_circle.comp_continuous (by unfold direction;fun_prop) (circleMap_mem_sphere _ zero_le_one)
  exact continuous_const.sub (Complex.continuous_re.comp h)

theorem mass (s : ℝ) : (∫ t in s..s+2*π, M.lack t) ≤ 2*π*r := by
  let f := fun z => 1 - M.g z
  have hf : DiffContOnCl ℂ f (ball 0 |1|) := by
    rw [abs_one]
    exact ⟨(differentiableOn_const _).sub M.smooth.1,continuousOn_const.sub M.smooth.2⟩
  have ci : CircleIntegrable f 0 1 :=
    ContinuousOn.circleIntegrable zero_le_one (continuousOn_const.sub M.on_circle)
  have eq := Complex.reCLM.circleAverage_comp_comm ci
  rw [hf.circleAverage,circleAverage_eq_integral_add s,Complex.reCLM_apply] at eq
  change (2*π)⁻¹ * (∫ t in (0:ℝ)..2*π, M.lack (t+s)) = (1-M.g 0).re at eq
  rw [intervalIntegral.integral_comp_add_right M.lack,zero_add,add_comm (2*π) s,
    Complex.sub_re,Complex.one_re,g,dslope_same] at eq
  exact (inv_mul_le_iff₀ two_pi_pos).mp (eq.trans_le M.defect)

end Move
end
end KiwiLean.R398.Arm.Transform.Stop.Peel.Boundary
