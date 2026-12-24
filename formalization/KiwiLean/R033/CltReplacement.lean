import KiwiLean.R033.CltSpline
import Mathlib.MeasureTheory.Integral.Bochner.Basic
/-! Genuine scalar Lindeberg replacement under arbitrary laws: only the
first two moments cancel. The third absolute moment controls the residual
even for an atom at a knot of the one-sided cutoff. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal
def stepFirst (x:ℝ):ℝ:=thirdDiff posFirst x/6
def stepSecond (x:ℝ):ℝ:=thirdDiff posSecond x/6
theorem smoothStep_remainder (x h:ℝ):
    |smoothStep (x+h)-smoothStep x-stepFirst x*h-stepSecond x*h^2|≤(4/3:ℝ)*|h|^3:=by
  let r:=fun u=>posCube (u+h)-posCube u-posFirst u*h-posSecond u*h^2
  have B(u:ℝ): -|h|^3≤r u ∧ r u≤|h|^3:=abs_le.mp (posCube_remainder u h)
  have J:smoothStep (x+h)-smoothStep x-stepFirst x*h-stepSecond x*h^2=
      (r x-3*r (x-1)+3*r (x-2)-r (x-3))/6:=by
    unfold r smoothStep stepFirst stepSecond thirdDiff
    rw [show x+h-1=x-1+h by ring, show x+h-2=x-2+h by ring,show x+h-3=x-3+h by ring]
    ring
  rw [J,abs_le]
  constructor <;>linarith only [(B x).1,(B x).2,(B (x-1)).1,(B (x-1)).2,
    (B (x-2)).1,(B (x-2)).2,(B (x-3)).1,(B (x-3)).2]

theorem smoothStep_continuous:Continuous smoothStep:=by unfold smoothStep thirdDiff posCube;fun_prop

theorem smoothStep_expectation (μ:Measure ℝ) [IsProbabilityMeasure μ] {x v:ℝ}
    (i1:Integrable (fun z:ℝ=>z) μ) (i2:Integrable (fun z:ℝ=>z^2) μ)
    (i3:Integrable (fun z:ℝ=>|z|^3) μ):
    |(∫z,smoothStep (x+v*z) ∂μ)-
      (smoothStep x+(stepFirst x*v)*(∫z,z ∂μ)+(stepSecond x*v^2)*(∫z,z^2 ∂μ))|≤
      ((4/3:ℝ)*|v|^3)*(∫z,|z|^3 ∂μ):=by
  let f:=fun z:ℝ=>smoothStep (x+v*z)
  let c:=stepFirst x*v
  let d:=stepSecond x*v^2
  let p:=fun z:ℝ=>smoothStep x+c*z+d*z^2
  let k:ℝ:=(4/3)*|v|^3
  have im:Integrable f μ:=Integrable.mono' (integrable_const 1)
    (by dsimp only [f];exact (smoothStep_continuous.comp (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable)
    (ae_of_all _ (fun z=>by rw [Real.norm_eq_abs,abs_of_nonneg (smoothStep_bounds _).1];exact (smoothStep_bounds _).2))
  have ip:Integrable p μ:=((integrable_const _).add (i1.const_mul c)).add (i2.const_mul d)
  have intp:(∫z,p z ∂μ)=smoothStep x+c*(∫z,z ∂μ)+d*(∫z,z^2 ∂μ):=by
    dsimp only [p]
    have ic:Integrable (fun z:ℝ=>smoothStep x+c*z) μ:=(integrable_const _).add (i1.const_mul c)
    rw [integral_add ic (i2.const_mul d),
      integral_add (integrable_const (smoothStep x)) (i1.const_mul c),integral_const_mul,integral_const_mul,integral_const,probReal_univ,one_smul]
  have bd(z:ℝ):|f z-p z|≤k*|z|^3:=by
    calc
      _=|smoothStep (x+v*z)-smoothStep x-stepFirst x*(v*z)-stepSecond x*(v*z)^2|:=by
        dsimp only [f,p,c,d];congr 1;ring
      _≤_:=smoothStep_remainder x (v*z)
      _=k*|z|^3:=by rw [abs_mul,mul_pow];unfold k;ring
  change |(∫z,f z ∂μ)-(smoothStep x+c*(∫z,z ∂μ)+d*(∫z,z^2 ∂μ))|≤k*_
  rw [←intp,←integral_sub im ip,←integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  exact integral_mono (im.sub ip).abs (i3.const_mul k) bd

theorem one_lindeberg_step (μ ν:Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (x v:ℝ) (i1:Integrable (fun z:ℝ=>z) μ) (i2:Integrable (fun z:ℝ=>z^2) μ)
    (i3:Integrable (fun z:ℝ=>|z|^3) μ) (j1:Integrable (fun z:ℝ=>z) ν)
    (j2:Integrable (fun z:ℝ=>z^2) ν) (j3:Integrable (fun z:ℝ=>|z|^3) ν)
    (m1:(∫z,z ∂μ)=∫z,z ∂ν) (m2:(∫z,z^2 ∂μ)=∫z,z^2 ∂ν):
    |(∫z,smoothStep (x+v*z) ∂μ)-(∫z,smoothStep (x+v*z) ∂ν)|≤
      ((4/3:ℝ)*|v|^3)*((∫z,|z|^3 ∂μ)+(∫z,|z|^3 ∂ν)):=by
  have H:=abs_le.mp (smoothStep_expectation μ (x:=x) (v:=v) i1 i2 i3)
  have J:=abs_le.mp (smoothStep_expectation ν (x:=x) (v:=v) j1 j2 j3)
  rw [m1,m2] at H
  rw [mul_add,abs_le]
  constructor <;>linarith only [H.1,H.2,J.1,J.2]
#print axioms one_lindeberg_step
end KiwiLean.R033
