import KiwiLean.S0003.BallAngularRead
import KiwiLean.S0003.BallRayTest
import Mathlib.MeasureTheory.Group.Integral
/-! The angular read is the genuine local Dirichlet integral including for
translated centres. No radial symmetry assumption on the test. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Metric Set
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] [Nontrivial H]

def ballDirichlet (μ:Measure H) (D:H→H→L[ℝ]ℝ) (a:H) (T:ℝ):ℝ :=
  ∫x in closedBall a T,‖D x‖^2 ∂μ

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] [Nontrivial H] in
theorem rayRead_continuous (β:ℕ) (D:H→H→L[ℝ]ℝ) (dc:Continuous D) (T:ℝ) :
    Continuous (fun θ:sphere (0:H) 1=>rayRead β D θ.val T) := by
  let f:=fun (θ:sphere (0:H) 1) (r:ℝ)=>r^(β+1)*‖D (r • θ.val)‖^2
  have ct:Continuous f.uncurry := by unfold Function.uncurry f; fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ct 0 T

theorem actual_centered_energy (μ:Measure H) [μ.IsAddHaarMeasure] (β:ℕ)
    (dim:Module.finrank ℝ H-1=β+1) (D:H→H→L[ℝ]ℝ) (dc:Continuous D) (a:H) {T:ℝ} (t0:0≤T) :
    ballDirichlet μ D a T =
      ∫θ:sphere (0:H) 1,rayRead β (fun x=>D (a+x)) θ.val T ∂μ.toSphere := by
  let g:=fun x:H=>‖D x‖^2
  let K: H→ℝ := (closedBall a T).indicator g
  have c:Continuous (fun x:H=>g (a+x)) := by unfold g; fun_prop
  have iden: (fun x:H=>K (a+x))=(closedBall (0:H) T).indicator (fun x=>g (a+x)) := by
    funext x
    have d:dist (a+x) a=dist x 0:=by simp [dist_eq_norm]
    have m:(a+x)∈closedBall a T ↔ x∈closedBall (0:H) T:=by simp only [Metric.mem_closedBall,d]
    by_cases h:x∈closedBall (0:H) T
    · simp only [K,indicator_of_mem (m.mpr h),indicator_of_mem h]
    · simp only [K,indicator_of_notMem (m.not.mpr h),indicator_of_notMem h]
  calc
    _ = ∫x,K x ∂μ := (integral_indicator measurableSet_closedBall).symm
    _ = ∫x,K (a+x) ∂μ := (integral_add_left_eq_self K a).symm
    _ = ∫x in closedBall (0:H) T,g (a+x) ∂μ := by rw [iden,integral_indicator measurableSet_closedBall]
    _ = _ := by
      rw [actual_ball_angular_read μ t0 _ (c.continuousOn.integrableOn_compact (isCompact_closedBall _ _))]
      simp only [rayRead,dim,g]

#print axioms rayRead_continuous
#print axioms actual_centered_energy
end KiwiLean.S0003
