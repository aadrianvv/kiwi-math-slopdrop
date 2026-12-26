import KiwiLean.S0003.BallAngularRead
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
/-! Genuine positive Euclidean fundamental-solution mollifier, not an
assumed heat kernel. The mass in any physical coordinate ball is exact.
It comes from the regularized radial potential (‖x‖²+ε²)^((2-d)/2);
the factor d-2 is factored out so the total mass tends to the area of
the unit sphere. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Metric MeasureTheory Real Set Filter
open scoped ENNReal Interval Topology

def newtonMollifier (d:ℕ) (s r:ℝ):ℝ:=(d:ℝ)*s^2*(r^2+s^2)^(-(d:ℝ)/2-1)

def newtonMassFraction (d:ℕ) (s r:ℝ):ℝ:=r^d*(r^2+s^2)^(-(d:ℝ)/2)

theorem newton_mass_fraction_derivative {d:ℕ} (dp:0<d) {s:ℝ} (sp:0<s) (r:ℝ):
    HasDerivAt (newtonMassFraction d s) (r^(d-1)*newtonMollifier d s r) r:=by
  let q:ℝ:=-(d:ℝ)/2
  have pos:0<r^2+s^2:=by positivity
  have a:HasDerivAt (fun x:ℝ=>x^2+s^2) (2*r) r:=by
    convert (hasDerivAt_pow 2 r).add_const (s^2) using 1;norm_num
  have b:= (Real.hasDerivAt_rpow_const (p:=q) (Or.inl pos.ne')).comp r a
  have fac:(r^2+s^2)^q=(r^2+s^2)^(q-1)*(r^2+s^2):=by
    rw [←Real.rpow_add_one pos.ne']
    congr 1;ring
  have rd:r^d=r^(d-1)*r:=by
    conv_lhs=>rw [show d=(d-1)+1 by omega,pow_succ]
  have deriv := (hasDerivAt_pow d r).mul b
  apply deriv.congr_deriv
  symm
  dsimp only [newtonMollifier,Function.comp_apply]
  rw [fac,rd]
  dsimp only [q]
  ring

theorem newton_mollifier_continuous (d:ℕ) {s:ℝ} (sp:0<s):Continuous (newtonMollifier d s):=by
  let G:=fun r:ℝ=>r^2+s^2
  have gc:Continuous G:=(continuous_id.pow 2).add continuous_const
  have pp:(∀r:ℝ,G r≠0 ∨ 0≤(-(d:ℝ)/2-1)):=by intro r;left;exact ne_of_gt (show 0<r^2+s^2 by positivity)
  exact continuous_const.mul (gc.rpow_const pp)

theorem newton_mollifier_nonneg (d:ℕ) (s r:ℝ):0≤newtonMollifier d s r:=by
  unfold newtonMollifier;positivity

variable {H:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] [Nontrivial H]

theorem actual_newton_mollifier_ball (μ:Measure H) [μ.IsAddHaarMeasure] {s R:ℝ} (sp:0<s) (rr:0≤R):
    let d:=Module.finrank ℝ H
    (∫x in closedBall (0:H) R,newtonMollifier d s ‖x‖ ∂μ)=μ.toSphere.real univ*newtonMassFraction d s R:=by
  intro d
  have dp:0<d:=Module.finrank_pos
  have cd:=newton_mollifier_continuous d sp
  have gi:= (cd.comp continuous_norm).continuousOn.integrableOn_compact (μ:=μ) (isCompact_closedBall (0:H) R)
  rw [actual_ball_angular_read μ rr (fun x:H=>newtonMollifier d s ‖x‖) gi]
  have calcRay (θ:sphere (0:H) 1):
      (∫r in (0:ℝ)..R,r^(d-1)*newtonMollifier d s ‖r • (θ:H)‖)=newtonMassFraction d s R:=by
    have one:‖(θ:H)‖=1:=by simpa only [mem_sphere,dist_zero_right] using θ.property
    have equ:(∫r in (0:ℝ)..R,r^(d-1)*newtonMollifier d s ‖r • (θ:H)‖)=∫r in (0:ℝ)..R,r^(d-1)*newtonMollifier d s r:=by
      rw [intervalIntegral.integral_of_le rr,intervalIntegral.integral_of_le rr]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      change r^(d-1)*newtonMollifier d s ‖r • (θ:H)‖=r^(d-1)*newtonMollifier d s r
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr.1,one,mul_one]
    rw [equ,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _=>newton_mass_fraction_derivative dp sp r)
      (((continuous_id.pow _).mul cd).intervalIntegrable ..)]
    simp only [newtonMassFraction,zero_pow dp.ne',zero_mul,sub_zero]
  change (∫θ:sphere (0:H) 1,(∫r in (0:ℝ)..R,r^(d-1)*newtonMollifier d s ‖r • (θ:H)‖) ∂μ.toSphere)=_
  simp only [calcRay,integral_const,smul_eq_mul]

theorem newton_mass_fraction_limit {d:ℕ} {R:ℝ} (rp:0<R):
    Tendsto (fun s:ℝ=>newtonMassFraction d s R) (𝓝 0) (𝓝 1):=by
  let q:ℝ:=-(d:ℝ)/2
  have c:Continuous (fun s:ℝ=>R^d*(R^2+s^2)^q):=
    continuous_const.mul ((continuous_const.add (continuous_id.pow 2)).rpow_const
      (fun x=>Or.inl (ne_of_gt (show 0<R^2+x^2 by positivity))))
  have v:(R^2)^q=(R^d)⁻¹:=calc
    _ = (R^(2:ℝ))^q := by rw [Real.rpow_two]
    _ = R^((2:ℝ)*q) := (Real.rpow_mul rp.le ..).symm
    _ = R^(-(d:ℝ)) := by rw [show (2:ℝ)*q=-(d:ℝ) by dsimp only [q];ring]
    _ = _ := by rw [Real.rpow_neg rp.le,Real.rpow_natCast]
  have e:R^d*(R^2+(0:ℝ)^2)^q=1:=by rw [zero_pow (by decide : (2:ℕ)≠0),add_zero,v,mul_inv_cancel₀ (pow_ne_zero _ rp.ne')]
  have h:=c.tendsto (0:ℝ)
  change Tendsto (fun s:ℝ=>R^d*(R^2+s^2)^q) (𝓝 0) (𝓝 (R^d*(R^2+(0:ℝ)^2)^q)) at h
  rw [e] at h
  exact h

#print axioms newton_mass_fraction_derivative
#print axioms actual_newton_mollifier_ball
#print axioms newton_mass_fraction_limit
end KiwiLean.S0003
