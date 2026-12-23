import KiwiLean.S0002.EuclideanOrbit
import KiwiLean.S0002.MovingFrameEnergy
import KiwiLean.S0002.RadialPullback

/-! Exact upgrade of uniform localization to integrated velocity control.
There is no C¹ or pointwise forward-velocity assumption in this identity. -/
namespace KiwiLean.S0002.PhysicalFourier
noncomputable section
open Real MeasureTheory Set Spectral Pullback
open scoped InnerProductSpace Interval

/-- Energy error for the arbitrary unrestricted AC curve vs a genuine
unit great circle. This holds for *every* reference orthonormal pair,
before any frame selection or smallness argument. -/
theorem round_velocity_energy (c : RoundSpeedLoop E) (e g : E)
    (he : ‖e‖=1) (hg : ‖g‖=1) (hor : ⟪e,g⟫_ℝ=0) :
    (∫ t in (0:ℝ)..period, ‖deriv c.curve t-orbitVelocity e g t‖^2)=
      period*(c.speed^2-1)+(∫ t in (0:ℝ)..period, ‖c.curve t-orbitPoint e g t‖^2) := by
  let w (t : ℝ) := c.curve t-orbitPoint e g t
  let b (t : ℝ) := ⟪w t,orbitVelocity e g t⟫_ℝ
  have pc : ContDiff ℝ 1 (orbitPoint e g) := by unfold orbitPoint;fun_prop
  have wac : AbsolutelyContinuousOnInterval w 0 period := c.ac.sub pc.contDiffOn.absolutelyContinuousOnInterval
  have fix' (n : E) : AbsolutelyContinuousOnInterval (fun t ↦ ⟪w t,n⟫_ℝ) 0 period := by
    have C := (innerSL ℝ n).lipschitzWith.comp_absolutelyContinuousOnInterval wac
    have ac0 : AbsolutelyContinuousOnInterval (fun t ↦ ⟪n,w t⟫_ℝ) 0 period := C
    convert ac0 using 1
    funext t;exact real_inner_comm _ _
  have AC : AbsolutelyContinuousOnInterval b 0 period := by
    have S : ContDiff ℝ 1 (fun t : ℝ ↦ -sin t) := by fun_prop
    have C : ContDiff ℝ 1 Real.cos := by fun_prop
    have H := (S.contDiffOn.absolutelyContinuousOnInterval.mul (fix' e)).add
        (C.contDiffOn.absolutelyContinuousOnInterval.mul (fix' g))
    convert H using 1
    funext t;unfold b orbitVelocity
    simp [inner_add_right,real_inner_smul_right]
  have C0 : c.curve period=c.curve 0 := by simpa [period] using c.anti.periodic_two_mul 0
  have B0 : b period=b 0 := by simp [b,w,C0,orbitPoint,orbitVelocity,period]
  have Bi : (∫ t in (0:ℝ)..period,deriv b t)=0 := by rw [AC.integral_deriv_eq_sub,B0,sub_self]
  have W : IntervalIntegrable (fun t ↦ ‖w t‖^2) volume 0 period := (wac.continuousOn.norm.pow 2).intervalIntegrable
  have QE : (fun t ↦ ‖deriv c.curve t-orbitVelocity e g t‖^2) =ᵐ[dμ]
        fun t ↦ (c.speed^2-1+‖w t‖^2)-2*deriv b t := by
    filter_upwards [c.speed_ae] with t ht
    have nv : deriv c.curve t≠0 := by intro z;rw [z,norm_zero] at ht;exact c.pos.ne ht
    have vd := (differentiableAt_of_deriv_ne_zero nv).hasDerivAt
    have A := sphere_tangential_deriv (u:=c.curve) (e:=orbitPoint e g) (du:=deriv c.curve) (de:=orbitVelocity e g)
      vd (deriv_point _ _ t) (deriv_velocity _ _ t) (orbit_unit _ _ he hg hor t).2
    have R := sphere_radial_coordinate (e:=orbitPoint e g t) (u:=c.curve t)
      (orbit_unit _ _ he hg hor t).1 (c.unit t)
    change 2*(deriv b t+⟪w t,orbitPoint e g t⟫_ℝ)=_ at A
    change ⟪w t,orbitPoint e g t⟫_ℝ= -(‖w t‖^2)/2 at R
    rw [ht,R] at A;linarith
  calc
    _ = ∫ t in (0:ℝ)..period,(c.speed^2-1+‖w t‖^2)-2*deriv b t := by
      apply intervalIntegral.integral_congr_ae_restrict
      simpa only [uIoc_of_le (show 0≤period by positivity)] using QE
    _ = _ := by
      rw [intervalIntegral.integral_sub (intervalIntegrable_const.add W) (AC.intervalIntegrable_deriv.const_mul _),
        intervalIntegral.integral_add intervalIntegrable_const W,intervalIntegral.integral_const_mul,
        Bi,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_zero,sub_zero]

#print axioms round_velocity_energy
end
end KiwiLean.S0002.PhysicalFourier
