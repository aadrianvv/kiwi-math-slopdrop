import KiwiLean.R007.ExactFourWingMarkedLLT
import Mathlib.Probability.ConditionalProbability
/-! Honest conditional characteristic in the original one-size fiber.
The unmarked normalizer is strictly positive in the limit, including
positive or negative standardized charge offsets. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set
open scoped ENNReal Topology Interval

def areaDensity (A ξ:ℝ):ℝ:=sqrt (2*Real.pi/A)*exp (-(ξ^2/A)/2)/(2*Real.pi)
def conditionalSignature (A B C ξ:ℝ):ℂ:=(exp (-(C-B^2/A)/2):ℝ)*phase (-ξ*B/A)

theorem density_pos {A:ℝ}(p:0<A)(ξ:ℝ):0<areaDensity A ξ:=by unfold areaDensity;positivity
theorem marked_factor (A B C ξ:ℝ):markedSlice A B C ξ/((2*Real.pi:ℝ):ℂ)=
    (areaDensity A ξ:ℂ)*conditionalSignature A B C ξ:=by
  unfold markedSlice areaDensity conditionalSignature
  have E: -(ξ^2/A+(C-B^2/A))/2=-(ξ^2/A)/2+(-(C-B^2/A)/2):=by ring
  rw [E,exp_add];push_cast;ring

namespace AreaMarkSequence
variable {M:ℕ→ℝ}{P:∀k,0<M k}

theorem modal_unmarked (h:AreaMarkSequence M P)(large:Tendsto M atTop atTop):
   Tendsto (fun k=>(M k*sqrt (M k))*(h.law k).real (h.pin k)) atTop (𝓝 (areaDensity (areaCoeff h.a h.b) h.ξ)):=by
  have H:=h.marked large (fun _=>0) (fun _=>0) continuous_const continuous_const
  have U (k:ℕ)(v:h.Space k):h.test (fun _=>0) (fun _=>0) k v=1:=by
    simp [test,combinedMark,centeredStatistic,scalarRecord,phase]
  have V:h.limit (fun _=>0) (fun _=>0)=(areaDensity (areaCoeff h.a h.b) h.ξ:ℂ):=by
    rw [limit,marked_factor];simp [conditionalSignature,crossCoeff,markCoeff,phase]
  simp_rw [U] at H;rw [V] at H
  have R:=Complex.continuous_re.continuousAt.tendsto.comp H
  convert R using 1
  funext k
  simp [measureReal_def,Complex.real_smul]

theorem exact_conditional_characteristic (h:AreaMarkSequence M P)(large:Tendsto M atTop atTop)
    (f g:ℝ→ℝ)(fc:Continuous f)(gc:Continuous g):
    Tendsto (fun k=>∫z,h.test f g k z ∂ProbabilityTheory.cond (h.law k) (h.pin k)) atTop
      (𝓝 (conditionalSignature (areaCoeff h.a h.b) (crossCoeff h.a h.b f g) (markCoeff h.a h.b f g) h.ξ)):=by
  have un:=h.modal_unmarked large
  let D:=areaDensity (areaCoeff h.a h.b) h.ξ
  have dp:0<D:=density_pos (areaCoeff_pos h.ap h.ab) h.ξ
  have L:=h.marked large f g fc gc
  rw [limit,marked_factor] at L
  have U:=Complex.continuous_ofReal.continuousAt.tendsto.comp un
  have E:=L.div U (show (areaDensity (areaCoeff h.a h.b) h.ξ:ℂ)≠0 by exact_mod_cast dp.ne')
  rw [mul_div_cancel_left₀ _ (show (areaDensity (areaCoeff h.a h.b) h.ξ:ℂ)≠0 by exact_mod_cast dp.ne')] at E
  apply E.congr;intro k
  change ((M k*sqrt (M k):ℝ):ℂ)*(∫z in h.pin k,h.test f g k z ∂h.law k) /
     (((M k*sqrt (M k))*(h.law k).real (h.pin k):ℝ):ℂ)=_
  rw [Complex.ofReal_mul (M k*sqrt (M k)) ((h.law k).real (h.pin k))]
  have hp:(((M k*sqrt (M k)):ℝ):ℂ)≠0:=by exact_mod_cast (mul_pos (P k) (sqrt_pos.mpr (P k))).ne'
  rw [mul_div_mul_left _ _ hp]
  unfold ProbabilityTheory.cond
  rw [integral_smul_measure,ENNReal.toReal_inv,Complex.real_smul]
  simp [measureReal_def,div_eq_inv_mul]

#print axioms exact_conditional_characteristic
end AreaMarkSequence
end KiwiLean.R007.BlockFourier.MacroBridge
