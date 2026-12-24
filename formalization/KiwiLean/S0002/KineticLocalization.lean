import KiwiLean.S0002.VelocityLocalization
import KiwiLean.S0002.RoundLocalization

/-! Quantitative frame rigidity for every near-round unrestricted loop,
simultaneously at every position and in L² for true velocities. There is
no supplied reference plane and the speed may point backwards locally. -/
namespace KiwiLean.S0002.PhysicalFourier
noncomputable section
open Real MeasureTheory Set Spectral Pullback Finset
open scoped Interval InnerProductSpace

theorem round_speed_ge_one (c : RoundSpeedLoop E) : 1≤c.speed := by
  have H := round_loop_H1 c
  have A (i : Fin 3) : 0 ≤ (∫ t in (0:ℝ)..period,(deriv (residual c i) t)^2)+
      (∫ t in (0:ℝ)..period,residual c i t^2) := add_nonneg
    (intervalIntegral.integral_nonneg (by positivity) (fun _ _ ↦ sq_nonneg _))
    (intervalIntegral.integral_nonneg (by positivity) (fun _ _ ↦ sq_nonneg _))
  have pos := (Finset.sum_nonneg (fun i (_ : i∈Finset.univ) ↦ A i)).trans H
  have ex : 0≤c.speed^2-1 := nonneg_of_mul_nonneg_right pos (by positivity : 0<(5/3:ℝ)*period)
  by_contra! h
  have bad := (sq_lt_sq₀ c.pos.le (by norm_num : (0:ℝ)≤1)).mpr h
  have one : (1:ℝ)^2=1 := one_pow _
  rw [one] at bad
  linarith only [ex,bad]

def frameConstant : ℝ := 17^2*((5/12:ℝ)*period^2)

/-- A genuine orthonormal circle achieves uniform squared displacement and
true H¹-energy error proportional to s²−1 for each sufficiently low-energy
loop. The constant does not depend on the loop, normal or phase. -/
theorem round_H1_frame (c : RoundSpeedLoop E)
    (close : (5/12:ℝ)*period^2*(c.speed^2-1)≤(1/100:ℝ)^2) :
    ∃ e g : E,‖e‖=1 ∧ ‖g‖=1 ∧ ⟪e,g⟫_ℝ=0 ∧
      (∀t∈Icc 0 period,‖c.curve t-orbitPoint e g t‖^2≤frameConstant*(c.speed^2-1)) ∧
      ((∫ t in (0:ℝ)..period,‖c.curve t-orbitPoint e g t‖^2)+
        (∫ t in (0:ℝ)..period,‖deriv c.curve t-orbitVelocity e g t‖^2))≤
        period*(1+2*frameConstant)*(c.speed^2-1) := by
  let D := (5/12:ℝ)*period^2*(c.speed^2-1)
  have st := round_speed_ge_one c
  have x0 : 0≤c.speed^2-1 := by nlinarith only [st,sq_nonneg (c.speed-1)]
  have d0 : 0≤D := mul_nonneg (by positivity) x0
  let d := Real.sqrt D
  have hd : 0≤d := Real.sqrt_nonneg _
  have small : d≤1/100 := (Real.sqrt_le_left (by norm_num)).2 close
  have sqd : d^2=D := Real.sq_sqrt d0
  obtain ⟨e,g,he,hg,ortho,_,_,U⟩ := round_loop_near_true_circle c hd small (le_of_eq sqd.symm)
  have p := (by positivity : (0:ℝ)≤period)
  have H (t : ℝ) (ht : t∈Icc 0 period) : ‖c.curve t-orbitPoint e g t‖^2≤frameConstant*(c.speed^2-1) := by
    have V : ‖c.curve t-orbitPoint e g t‖≤17*d := U t ht
    calc
      _ ≤ (17*d)^2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 V
      _ = _ := by rw [mul_pow,sqd];dsimp [frameConstant,D];ring
  refine ⟨e,g,he,hg,ortho,H,?_⟩
  let A (t : ℝ) := ‖c.curve t-orbitPoint e g t‖^2
  have J : IntervalIntegrable A volume 0 period := ((c.ac.continuousOn.sub
    (show Continuous (orbitPoint e g) by unfold orbitPoint;fun_prop).continuousOn).norm.pow 2).intervalIntegrable
  have L := intervalIntegral.integral_mono_on (μ:=volume) p J
      (intervalIntegrable_const (c:=frameConstant*(c.speed^2-1))) H
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at L
  rw [round_velocity_energy c e g he hg ortho]
  change (∫ t in (0:ℝ)..period,A t)+(period*(c.speed^2-1)+(∫ t in (0:ℝ)..period,A t))≤_
  linarith only [L]

#print axioms round_speed_ge_one
#print axioms round_H1_frame
end
end KiwiLean.S0002.PhysicalFourier
