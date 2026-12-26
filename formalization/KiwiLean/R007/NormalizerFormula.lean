import KiwiLean.R007.OriginalSizePrice
/-! Compute the exact unconditioned local size constant. Integrating
the side-dependent price mixes its intrinsic two-wing variance with
the variance from fluctuation of the Durfee side itself. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.SideCLT
open MeasureTheory ProbabilityTheory Filter Real Finset Set KiwiLean.R007.BlockFourier
open scoped ENNReal Topology

def priceSlope:ℝ:=2+((4*b/sqrt (clock b))/sqrt 2)^2/2
theorem priceSlope_pos:0<priceSlope:=by dsimp only [priceSlope];positivity
theorem joint_weight_shape (x:ℝ):sideDensity x*conditionalPrice x=
  (sideDensity 0*conditionalPrice 0)*exp (-priceSlope*x^2):=by
  let a:=(4*b/sqrt (clock b))/sqrt 2
  have E:-(((4*b)*x/sqrt (clock b))/sqrt 2)^2/2=-(a^2/2)*x^2:=by dsimp only [a];ring
  have e:exp (-priceSlope*x^2)=exp (-2*x^2)*exp (-(a^2/2)*x^2):=by
    rw [←Real.exp_add];congr 1;dsimp only [priceSlope,a];ring
  simp only [sideDensity,conditionalPrice,mul_zero,zero_div,zero_pow (by decide : 2≠0),
    neg_zero,exp_zero,E,e];ring

theorem normalizer_eq : normalizerPrice=(sideDensity 0*conditionalPrice 0)*sqrt (Real.pi/priceSlope):=by
  unfold normalizerPrice
  rw [funext joint_weight_shape]
  rw [integral_const_mul,integral_gaussian]
theorem normalizer_pos : 0<normalizerPrice:=by
  rw [normalizer_eq];have PS:=conditionalPrice_pos 0;have S:=priceSlope_pos
  have D:0<sideDensity 0:=by unfold sideDensity;positivity
  positivity

theorem priceSlope_formula : priceSlope*clock b=2*(clock b+2*b^2):=by
  have P:0<clock b:=clock_positive (Real.log_pos (by norm_num))
  have V:=Real.sq_sqrt P.le
  unfold priceSlope;rw [div_pow,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2),V]
  field_simp [P.ne'];ring

theorem normalizer_variance : normalizerPrice=(sqrt (4*Real.pi*(clock b+2*b^2)))⁻¹:=by
  have I:0<clock b:=clock_positive (Real.log_pos (by norm_num))
  have S:0<priceSlope:=priceSlope_pos
  have V:0<4*Real.pi*(clock b+2*b^2):=by positivity
  have target:0<(sqrt (4*Real.pi*(clock b+2*b^2)))⁻¹:=by positivity
  apply (sq_eq_sq₀ normalizer_pos.le target.le).mp
  rw [normalizer_eq,mul_pow,Real.sq_sqrt (div_nonneg Real.pi_pos.le S.le)]
  simp only [sideDensity,conditionalPrice,mul_zero,zero_pow (by decide : 2≠0),zero_div,
    neg_zero,exp_zero,mul_one,mul_pow,div_pow,inv_pow,one_pow]
  rw [Real.sq_sqrt (by positivity : 0≤Real.pi/2),Real.sq_sqrt (by norm_num : (0:ℝ)≤2),
    Real.sq_sqrt (by positivity : 0≤2*Real.pi),Real.sq_sqrt I.le,Real.sq_sqrt V.le]
  have F:=priceSlope_formula
  field_simp [I.ne',S.ne',Real.pi_pos.ne',V.ne']
  nlinarith only [congrArg (fun z:ℝ=>z*Real.pi^2) F,congrArg (fun z:ℝ=>z*Real.pi) F,F]

theorem original_exact_size_explicit:
    Tendsto (fun n=>originalScale n*(boltzLaw (originalTilt n)).real (atArea n)) atTop
      (𝓝 ((sqrt (4*Real.pi*(clock b+2*b^2)))⁻¹)):=normalizer_variance ▸ original_exact_size_price
#print axioms original_exact_size_explicit
end KiwiLean.R007.SideCLT
