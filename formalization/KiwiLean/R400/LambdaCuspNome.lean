module

public import KiwiLean.R400.ThetaCusp
public import KiwiLean.R400.ThetaLambdaLaw
public import Mathlib.Analysis.Analytic.OfScalars

@[expose] public section

/-!
# Actual theta lambda at the zero cusp

In the exact nome q = exp(iπτ), the fourth power removes the
quarter-power prefactor: lambda = q times an analytic function
whose value at zero is 16. Thus the λ/q limit is an actual
nonzero leading coefficient, uniform in the horizontal direction.
-/

namespace KiwiLean.R400.LambdaCuspNome

open JacobiProduct StripAmplitude SampleD IntervalReplay ThetaCusp ThetaLambdaLaw
open Set Filter
open scoped Topology NNReal
noncomputable section

def nomeUnit (q : ℂ) : ℂ :=
  16 * powerSeries (thetaCoefficient 2) q ^ 4 / powerSeries (thetaCoefficient 1) q ^ 4

def lambdaInNome (q : ℂ) : ℂ := q * nomeUnit q

private theorem thetaCore_analyticAt_zero (t : ℕ) :
    AnalyticAt ℂ (powerSeries (thetaCoefficient t)) 0 := by
  let p := FormalMultilinearSeries.ofScalars ℂ (fun n : ℕ => (thetaCoefficient t n : ℂ))
  have radius : 1 ≤ p.radius := by
    have bound := p.le_radius_of_bound 2 (r := (1 : ℝ≥0)) (fun n => by
      have coeff : (thetaCoefficient t n : ℝ) ≤ 2 := by exact_mod_cast thetaCoefficient_le_two t n
      simpa [p, FormalMultilinearSeries.ofScalars_norm, Complex.norm_natCast] using coeff)
    simpa using bound
  have exactSum : p.sum = powerSeries (thetaCoefficient t) := by
    funext q
    unfold powerSeries modeTerm
    change FormalMultilinearSeries.ofScalarsSum _ q = _
    rw [FormalMultilinearSeries.ofScalars_sum_eq]
    rfl
  rw [← exactSum]
  exact (p.hasFPowerSeriesOnBall (zero_lt_one.trans_le radius)).analyticAt

private theorem thetaCore_zero (t : ℕ) : powerSeries (thetaCoefficient t) 0 = 1 := by
  have h := norm_core_sub_one_le t (q := (0 : ℂ)) (by simp)
  have h0 : ‖powerSeries (thetaCoefficient t) 0 - 1‖ ≤ 0 := by simpa using h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

theorem nomeUnit_zero : nomeUnit 0 = 16 := by simp [nomeUnit, thetaCore_zero]

theorem nomeUnit_analyticAt_zero : AnalyticAt ℂ nomeUnit 0 := by
  unfold nomeUnit
  exact (analyticAt_const.mul ((thetaCore_analyticAt_zero 2).pow 4)).div
    ((thetaCore_analyticAt_zero 1).pow 4) (by rw [thetaCore_zero]; norm_num)

theorem lambdaInNome_analyticAt_zero : AnalyticAt ℂ lambdaInNome 0 :=
  analyticAt_id.mul nomeUnit_analyticAt_zero

theorem lambdaInNome_zero : lambdaInNome 0 = 0 := by simp [lambdaInNome]

theorem lambdaInNome_hasDerivAt_zero : HasDerivAt lambdaInNome 16 0 := by
  have diff := nomeUnit_analyticAt_zero.differentiableAt.hasDerivAt
  have out := (hasDerivAt_id (0 : ℂ)).mul diff
  change HasDerivAt lambdaInNome (1 * nomeUnit 0 + 0 * deriv nomeUnit 0) 0 at out
  rwa [nomeUnit_zero, one_mul, zero_mul, add_zero] at out

/-- Exact identity of the actual τ-based series and the q-based
extension; no limit or positivity premise is needed for the identity. -/
theorem thetaLambda_eq_lambdaInNome (τ : ℂ) :
    thetaLambda τ = lambdaInNome (exactNome τ) := by
  have pref : quarterPrefactor τ ^ 4 = 16 * exactNome τ := by
    unfold quarterPrefactor exactNome
    rw [mul_pow, ← Complex.exp_nat_mul]
    have arg : (4 : ℂ) * ((Complex.I * (Real.pi : ℂ) / 4) * τ) =
        Complex.I * (Real.pi : ℂ) * τ := by ring
    norm_num only [Nat.cast_ofNat, arg]
  unfold thetaLambda thetaSeries thetaPrefactor
  norm_num only [Nat.reduceEqDiff, ↓reduceIte, one_mul, mul_pow, pref]
  unfold lambdaInNome nomeUnit
  rw [← mul_div_assoc]
  ring

theorem thetaLambda_div_exactNome (τ : ℂ) :
    thetaLambda τ / exactNome τ = nomeUnit (exactNome τ) := by
  rw [thetaLambda_eq_lambdaInNome, lambdaInNome, mul_comm, mul_div_cancel_right₀]
  exact Complex.exp_ne_zero _

theorem tendsto_exactNome_of_im_tendsto_atTop {X : Type*} {l : Filter X} {f : X → ℂ}
    (high : Tendsto (fun x => (f x).im) l atTop) :
    Tendsto (fun x => exactNome (f x)) l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have grow := high.const_mul_atTop Real.pi_pos
  simpa only [Function.comp_def, neg_mul, norm_nome, radius] using
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp grow)

theorem tendsto_thetaLambda_div_exactNome {X : Type*} {l : Filter X} {f : X → ℂ}
    (high : Tendsto (fun x => (f x).im) l atTop) :
    Tendsto (fun x => thetaLambda (f x) / exactNome (f x)) l (𝓝 16) := by
  have dc := nomeUnit_analyticAt_zero.continuousAt
  rw [ContinuousAt, nomeUnit_zero] at dc
  simpa only [Function.comp_def, thetaLambda_div_exactNome] using
    dc.comp (tendsto_exactNome_of_im_tendsto_atTop high)

end
end KiwiLean.R400.LambdaCuspNome
