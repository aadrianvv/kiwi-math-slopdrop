import KiwiLean.R007.ExactMacroReserveSD
import KiwiLean.R007.ExactMarkedGaussianSlice
/-! Compute the area/path cross covariance in the true two-wing limit
and identify the result of the signed Fourier inversion with Gaussian
regression. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set
open scoped ENNReal Topology Interval

def areaCoeff(a b:ℝ):ℝ:=2*∫x in a..b,x^2*wingDensity x
def crossCoeff(a b:ℝ)(f g:ℝ→ℝ):ℝ:=∫x in a..b,(x*(f x+g x))*wingDensity x
def markCoeff(a b:ℝ)(f g:ℝ→ℝ):ℝ:=∫x in a..b,(f x^2+g x^2)*wingDensity x

theorem areaCoeff_pos {a b:ℝ}(ap:0<a)(ab:a<b):0<areaCoeff a b:=by
  obtain H:=area_sd_positive ap ab
  change 0<sqrt _ at H;exact mul_pos (by norm_num) (sqrt_pos.mp H)

theorem physical_coefficient_gram {a b:ℝ}(ap:0<a)(ab:a≤b)(f g:ℝ→ℝ)(fc:Continuous f)(gc:Continuous g)(t:ℝ):
    (∫x in a..b,(f x+t*x)^2*wingDensity x)+(∫x in a..b,(g x+t*x)^2*wingDensity x)=
        areaCoeff a b*t^2+2*crossCoeff a b f g*t+markCoeff a b f g:=by
  let H:=wingDensity
  have hc:ContinuousOn H (Icc a b):=by
    apply (clip_density_continuous ap).continuousOn.congr;intro y hy
    dsimp[H,lowerClipDensity];rw[max_eq_right hy.1]
  have F:ContinuousOn (fun x=>(f x+t*x)^2*H x) (Icc a b):=((fc.add (continuous_const.mul continuous_id)).continuousOn.pow 2).mul hc
  have G:ContinuousOn (fun x=>(g x+t*x)^2*H x) (Icc a b):=((gc.add (continuous_const.mul continuous_id)).continuousOn.pow 2).mul hc
  have A:ContinuousOn (fun x:ℝ=>x^2*H x) (Icc a b):=(continuousOn_id.pow 2).mul hc
  have B:ContinuousOn (fun x:ℝ=>(x*(f x+g x))*H x) (Icc a b):=(continuousOn_id.mul (fc.add gc).continuousOn).mul hc
  have C:ContinuousOn (fun x:ℝ=>(f x^2+g x^2)*H x) (Icc a b):=((fc.pow 2).add (gc.pow 2)).continuousOn.mul hc
  let aa:=fun x:ℝ=>x^2*H x
  let bb:=fun x:ℝ=>(x*(f x+g x))*H x
  let cc:=fun x:ℝ=>(f x^2+g x^2)*H x
  have AI:IntervalIntegrable (fun x=>(2*t^2)*aa x) volume a b:=(A.intervalIntegrable_of_Icc ab).const_mul _
  have BI:IntervalIntegrable (fun x=>(2*t)*bb x) volume a b:=(B.intervalIntegrable_of_Icc ab).const_mul _
  have CI:IntervalIntegrable cc volume a b:=C.intervalIntegrable_of_Icc ab
  calc _=∫x in a..b,((f x+t*x)^2*H x+(g x+t*x)^2*H x):=(intervalIntegral.integral_add (F.intervalIntegrable_of_Icc ab)
       (G.intervalIntegrable_of_Icc ab)).symm
       _=∫x in a..b,(2*t^2)*aa x+(2*t)*bb x+cc x:=by apply intervalIntegral.integral_congr;intro _ _;dsimp only [aa,bb,cc];ring
       _=_:=by
         rw [intervalIntegral.integral_add (AI.add BI) CI,intervalIntegral.integral_add AI BI,
             intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
         dsimp [areaCoeff,crossCoeff,markCoeff,aa,bb,cc,H];ring

theorem genuine_pair_profile {a b:ℝ}(ap:0<a)(ab:a≤b)(f g:ℝ→ℝ)(fc:Continuous f)(gc:Continuous g)(ξ t:ℝ):
    phase (ξ*t)*((exp (-(∫x in a..b,(f x+t*x)^2*wingDensity x)/2):ℂ)*
                     (exp (-(∫x in a..b,(g x+t*x)^2*wingDensity x)/2):ℂ))=
    markedProfile (areaCoeff a b) (crossCoeff a b f g) (markCoeff a b f g) ξ t:=by
  unfold markedProfile
  rw [←Complex.ofReal_mul,←exp_add]
  have E:(-(∫x in a..b,(f x+t*x)^2*wingDensity x)/2+ (-(∫x in a..b,(g x+t*x)^2*wingDensity x)/2))=
      -(areaCoeff a b*t^2+2*crossCoeff a b f g*t+markCoeff a b f g)/2:=by
    linarith only[physical_coefficient_gram ap ab f g fc gc t]
  rw[E]

#print axioms genuine_pair_profile
end KiwiLean.R007.BlockFourier.MacroBridge
