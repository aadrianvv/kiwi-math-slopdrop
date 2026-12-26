import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
/-! An explicit smooth normal contraction realizing the true positive part
to uniform error ε/2. It fixes zero exactly for every positive ε. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Real Metric
open scoped NNReal ContDiff Topology

def markovRise (s t:ℝ):ℝ:=(t+sqrt (t^2+s^2)-s)/2

theorem markov_rise_zero {s:ℝ} (sp:0<s):markovRise s 0=0:=by
  simp [markovRise,Real.sqrt_sq sp.le]

theorem markov_rise_smooth {s:ℝ} (sp:0<s):ContDiff ℝ ∞ (markovRise s):=by
  have sq:ContDiff ℝ ∞ (fun t:ℝ=>sqrt (t^2+s^2)):=
    ((contDiff_id.pow 2).add contDiff_const).sqrt (fun t=>(show 0<t^2+s^2 by positivity).ne')
  exact (((contDiff_id.add sq).sub contDiff_const).div_const 2)

theorem markov_rise_lip {s:ℝ} (sp:0<s):LipschitzWith 1 (markovRise s):=by
  apply lipschitzWith_of_nnnorm_deriv_le ((markov_rise_smooth sp).differentiable (by norm_num))
  intro x
  let R:=sqrt (x^2+s^2)
  have nn:0<x^2+s^2:=by positivity
  have rp:0<R:=Real.sqrt_pos.mpr nn
  have xx:|x|≤R:=by
    calc |x|=sqrt (x^2):=(Real.sqrt_sq_eq_abs _).symm
         _ ≤ R:=Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have p:HasDerivAt (fun t:ℝ=>t^2+s^2) (2*x) x:=by
    convert (hasDerivAt_pow 2 x).add_const (s^2) using 1; norm_num
  have dd:HasDerivAt (markovRise s) ((1+2*x/(2*R))/2) x:=
    (((hasDerivAt_id x).add (p.sqrt nn.ne')).sub_const s).div_const 2
  rw [dd.deriv]
  change |(1+2*x/(2*R))/2|≤1
  have rat:-(1:ℝ)≤2*x/(2*R) ∧ 2*x/(2*R)≤1:=by
    constructor
    · apply (le_div_iff₀ (by positivity)).mpr
      linarith [(abs_le.mp xx).1]
    · apply (div_le_iff₀ (by positivity)).mpr
      linarith [(abs_le.mp xx).2]
  exact abs_le.mpr ⟨by linarith [rat.1],by linarith [rat.2]⟩

theorem markov_rise_error {s:ℝ} (sp:0<s) (x:ℝ):|markovRise s x-max x 0|≤s/2:=by
  have ls:|x|≤sqrt (x^2+s^2):=by
    calc |x|=sqrt (x^2):=(Real.sqrt_sq_eq_abs _).symm
         _ ≤ _:=Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have us:sqrt (x^2+s^2)≤|x|+s:=by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,by nlinarith [sq_abs x,mul_nonneg (abs_nonneg x) sp.le]⟩
  unfold markovRise
  by_cases h:0≤x
  · rw [abs_of_nonneg h] at ls us
    rw [max_eq_left h]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [abs_of_nonpos (le_of_not_ge h)] at ls us
    rw [max_eq_right (le_of_not_ge h)]
    exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms markov_rise_smooth
#print axioms markov_rise_lip
#print axioms markov_rise_error
end KiwiLean.S0003
