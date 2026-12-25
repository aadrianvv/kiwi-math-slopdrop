import KiwiLean.R007.ExactFourWingRegression
import KiwiLean.R007.ExactConditionedTerminalCF
/-! Identifies the physical Fourier area bridge with a single common
isonormal family carrying the four original noises, *not* just matching
one-dimensional Gaussian upper/lower bounds. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set Matrix
open scoped ENNReal RealInnerProductSpace
variable {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}

theorem projected_phase_mean {E:Type}[NormedAddCommGroup E][InnerProductSpace ℝ E]
    (J:E→ₗᵢ[ℝ]Lp ℝ 2 P)(law:∀v,HasLaw ⇑(J v) (gaussianReal 0 (‖v‖₊^2)) P)(u:E)(d:ℝ):
    (∫w,phase (J u w+d) ∂P)=(exp (-(‖u‖^2)/2):ℝ)*phase d:=by
  have B(x:ℝ):phase (x+d)=phase x*phase d:=by unfold phase;push_cast;rw[add_mul,Complex.exp_add]
  simp_rw [B];rw [integral_mul_const];congr 1
  have c:=charFun_gaussianReal (μ:=0) (v:=‖u‖₊^2) 1
  rw [←(law u).map_eq,charFun_apply_real,integral_map (law u).aemeasurable (by fun_prop)] at c
  simp only [Complex.ofReal_one,one_mul,one_pow,mul_one,Complex.ofReal_zero,mul_zero,zero_mul,zero_sub] at c
  change (∫w,phase (J u w) ∂P)=_
  rw [show (∫w,phase (J u w) ∂P)=_ from c]
  rw[Complex.ofReal_exp];congr 1;push_cast;ring

theorem single_shape_isonormal_slice {a b:ℝ}(ap:0<a)(ab:a<b)(s:Bool)
    (J:FourWing a b→ₗᵢ[ℝ]Lp ℝ 2 P)(law:∀v,HasLaw ⇑(J v) (gaussianReal 0 (‖v‖₊^2)) P)
    (f g:ℝ→ℝ)(fc:Continuous f)(gc:Continuous g)(t:Bool→ℝ):
    let V:=pairLoad s (wing ap ab.le f fc) (wing ap ab.le g gc);let pins:=truePin ap ab.le
    (∫w,phase (J (removeCharges pins V) w+pinShift pins t V) ∂P)=
       conditionalSignature (areaCoeff a b) (crossCoeff a b f g) (markCoeff a b f g) (-t s):=by
  intro V pins
  obtain ⟨A,B⟩:=pairLoad_pinned_moments ap ab s f g fc gc t
  rw [projected_phase_mean J law,show ‖removeCharges pins V‖^2=_ from A,show pinShift pins t V=_ from B]
  unfold conditionalSignature;congr 2;ring

#print axioms single_shape_isonormal_slice
end KiwiLean.R007.BlockFourier.MacroBridge
