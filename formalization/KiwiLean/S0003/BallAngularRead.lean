import KiwiLean.S0003.AngularDirichlet
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
/-! Genuine finite-ball angular Jacobian formula without radial symmetry
of the energy. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Metric Set
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] [Nontrivial H]

theorem actual_ball_angular_read (μ:Measure H) [μ.IsAddHaarMeasure] {T:ℝ} (t0:0≤T)
    (g:H→ℝ) (gi:IntegrableOn g (closedBall 0 T) μ) :
    (∫x in closedBall 0 T,g x ∂μ) =
      ∫θ:sphere (0:H) 1,(∫r in (0:ℝ)..T,r^(Module.finrank ℝ H-1)*g (r • (θ:H))) ∂μ.toSphere := by
  let K: H→ℝ := (closedBall (0:H) T).indicator g
  have ki : Integrable K μ := (integrable_indicator_iff measurableSet_closedBall).2 gi
  calc
    _ = ∫x,K x ∂μ := (integral_indicator measurableSet_closedBall).symm
    _ = _ := by
      rw [actual_angular_disintegration μ K ki]
      apply integral_congr_ae
      filter_upwards with θ
      have one:‖(θ:H)‖=1:=by simpa only [Metric.mem_sphere,dist_zero_right] using θ.property
      let f:=fun r:ℝ => r^(Module.finrank ℝ H-1)*g (r • (θ:H))
      calc
        _ = ∫r in Ioi (0:ℝ),(Iic T).indicator f r := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro r hr
          have nr:‖r • (θ:H)‖=r:=by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr.out,one,mul_one]
          by_cases le:r≤T
          · have c:r • (θ:H) ∈ closedBall (0:H) T:=by simp [Metric.mem_closedBall, nr, le]
            simp only [K,indicator_of_mem c,indicator_of_mem (show r∈Iic T from le),f]
          · have c:r • (θ:H) ∉ closedBall (0:H) T:=by simp [Metric.mem_closedBall,nr,le]
            simp only [K,indicator_of_notMem c,indicator_of_notMem (show r∉Iic T from le),mul_zero]
        _ = _ := by
          rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
            intervalIntegral.integral_of_le t0]
          have eq:Iic T ∩ Ioi (0:ℝ)=Ioc 0 T:=by ext x; exact and_comm
          rw [eq]

#print axioms actual_ball_angular_read
end KiwiLean.S0003
