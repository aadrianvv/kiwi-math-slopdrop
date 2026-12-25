import KiwiLean.R007.ExactPositiveJointSaddle
import KiwiLean.R007.ExactJointGibbsNumerator
import KiwiLean.R007.ExactRankedConstants
import KiwiLean.R007.ExactFirstTwoModal
/-! Final two-Durfee bridge into the literal ranked statement.  The
outstanding paired input is entirely local in typical side coordinates,
plus a polynomial envelope. The whole double-side normalization, tail
integration, positivity, graph/conjugate parity, integer pin prices and
unordered tie subtraction are consequences, not hypotheses. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open Real MeasureTheory ProbabilityTheory Filter Set SideCLT PartitionSmooth
open scoped ENNReal NNReal Topology

def twoSideScale(θ:ℝ)(n:ℕ):ℝ:=(temperature n)^(2*θ)*(originalScale n)^2
def trueScaledPair(θ:ℝ)(n d e:ℕ):ℝ:=twoSideScale θ n*(sidePairPrice (originalTilt n) d e n).toReal

def JointPolynomialBound(θ:ℝ)(k:ℕ)(K:ℝ):Prop:=∀ᶠ n in atTop,∀d e,trueScaledPair θ n d e≤
    K*(1+|loc (temperature n) d|)^k*(1+|loc (temperature n) e|)^k
def JointLocalKernel(θ:ℝ)(f:ℝ→ℝ→ℝ):Prop:=∀x y:ℝ,Tendsto
    (fun n=>trueScaledPair θ n (indexedSide (temperature n) x) (indexedSide (temperature n) y))
    atTop (𝓝 (f x y))
def jointAmplitude(f:ℝ→ℝ→ℝ):ℝ:=∫z:ℝ×ℝ,sideDensity z.1*(sideDensity z.2*f z.1 z.2) ∂(volume.prod volume)

theorem genuine_two_area_numerator (θ:ℝ)(f:ℝ→ℝ→ℝ)(k:ℕ){K:ℝ}(Kp:0≤K)
    (poly:JointPolynomialBound θ k K)(test:JointLocalKernel θ f):
    Tendsto (fun n=>twoSideScale θ n*orderedRaw (originalTilt n) n) atTop (𝓝 (jointAmplitude f)):=by
  let F:=trueScaledPair θ
  have sp(n:ℕ):0≤twoSideScale θ n:=mul_nonneg (Real.rpow_nonneg (temperature_pos _).le _) (sq_nonneg _)
  have non(n d e:ℕ):0≤F n d e:=mul_nonneg (sp n) ENNReal.toReal_nonneg
  have fin(n:ℕ):∃B:ℝ,∀d e,F n d e≤B:=by
    refine ⟨twoSideScale θ n,fun d e=>mul_le_of_le_one_right (sp n) ?_⟩
    change ((pairLaw (originalTilt n) d).prod (pairLaw (originalTilt n) e)).real _≤1
    exact measureReal_le_one
  have T:=polynomial_joint_saddle F f non fin k Kp poly test
  apply T.congr
  intro n
  let w:=fun d:ℕ=>(sideLaw (originalTilt n)).real {d}
  let P:=fun d e:ℕ=>(sidePairPrice (originalTilt n) d e n).toReal
  let s:=twoSideScale θ n
  rw [orderedRaw,pair_gibbs_numerator,←tsum_mul_left]
  apply tsum_congr;intro d
  change w d*∑'e,w e*(s*P d e)=s*(w d*∑'e,w e*P d e)
  rw [mul_left_comm s (w d)]
  apply congrArg ((w d)*·)
  rw [←tsum_mul_left]
  apply tsum_congr;intro e;ring

theorem ranked_from_modal_and_joint_kernel (θ c:ℝ)(cp:0<c)(ordinary:OrdinaryModalSharp θ c)
    (f:ℝ→ℝ→ℝ)(pos:∀x y,0<f x y)(k:ℕ){K:ℝ}(Kp:0≤K)
    (poly:JointPolynomialBound θ k K)(test:JointLocalKernel θ f):
    ∃ G C:ℝ,0<G ∧ 0<C ∧
      Tendsto (fun n:ℕ=>((2*n:ℕ):ℝ)^(θ/2)*(graphicalProbability (2*n)).toReal) atTop (𝓝 G) ∧
      Tendsto (fun n:ℕ=>(n:ℝ)^(θ/2)*(conjugateProbability n).toReal) atTop (𝓝 G) ∧
      Tendsto (fun n:ℕ=>(n:ℝ)^θ*(comparableProbability n).toReal) atTop (𝓝 C) ∧
      Tendsto (fun n:ℕ=>(comparableProbability (2*n)).toReal/((graphicalProbability (2*n)).toReal)^2)
        atTop (𝓝 (C/G^2)) ∧
      Tendsto (fun n:ℕ=>(graphicalProbability (2*n)).toReal/(conjugateProbability (2*n)).toReal)
        atTop (𝓝 1):=by
  let J:=jointAmplitude f
  have jp:0<J:=positive_joint_saddle (trueScaledPair θ) f pos k Kp poly test
  let d:=J/normalizerPrice^2
  have dp:0<d:=div_pos jp (sq_pos_of_pos SideCLT.normalizer_pos)
  apply ranked_leading_constants_from_priced_limits θ c d cp dp (genuine_pooled_numerator cp ordinary)
  have E:d*normalizerPrice^2=J:=div_mul_cancel₀ _ (pow_ne_zero _ SideCLT.normalizer_pos.ne')
  rw [E]
  exact genuine_two_area_numerator θ f k Kp poly test

#print axioms genuine_two_area_numerator
#print axioms ranked_from_modal_and_joint_kernel
end KiwiLean.R007.BlockFourier.Temperature

