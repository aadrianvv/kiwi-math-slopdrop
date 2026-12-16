module

public import KiwiLean.R400.JacobiGoldberg
public import KiwiLean.R400.ThetaDoublingDerivative

@[expose] public section

/-!
# The actual Goldberg theta normalization at the cusp

On τ, 2τ, 4τ, ... the nome radius tends to zero. The exact full
theta denominator tends to 1 and the exact weighted numerator tends
to zero; no finite truncation is used. Thus the normalized derivative
quotient has limit 1, as needed by doubling.
-/
namespace KiwiLean.R400.ThetaCusp

open JacobiProduct JacobiGoldberg ThetaDoublingDerivative StripAmplitude SampleD IntervalReplay Filter
open scoped Topology
noncomputable section

private theorem coefficient_zero (t : ℕ) : thetaCoefficient t 0 = 1 := by
  by_cases first : t = 1
  · simp [thetaCoefficient, first]
  · exact (thetaCoefficient_second t 0 first).mpr ⟨0, by simp⟩

/-- Uniform geometric comparison for the exact unweighted series. -/
theorem norm_core_sub_one_le (t : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    ‖powerSeries (thetaCoefficient t) q - 1‖ ≤ 2 * ‖q‖ / (1 - ‖q‖) := by
  have hm (n : ℕ) : ‖modeTerm (thetaCoefficient t) q n‖ ≤ 2 * ‖q‖ ^ n := by
    rw [modeTerm, norm_mul, norm_pow, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast thetaCoefficient_le_two t n)
      (pow_nonneg (norm_nonneg _) _)
  have geom := (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (2 : ℝ)
  have summable := geom.of_norm_bounded hm
  have tailMajorant : HasSum (fun n : ℕ => 2 * ‖q‖ ^ (n + 1)) (2 * ‖q‖ / (1 - ‖q‖)) := by
    convert (hasSum_geometric_of_lt_one (norm_nonneg q) hq).mul_left (2 * ‖q‖) using 1
    · funext n
      rw [pow_succ']
      ring
    · rw [div_eq_mul_inv]
  have normTail : Summable (fun n : ℕ => ‖modeTerm (thetaCoefficient t) q (n + 1)‖) :=
    tailMajorant.summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => hm (n + 1))
  rw [powerSeries, summable.tsum_eq_zero_add]
  have constant : modeTerm (thetaCoefficient t) q 0 = 1 := by simp [modeTerm, coefficient_zero]
  rw [constant, add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm normTail).trans
    ((Summable.tsum_le_tsum (fun n => hm (n + 1)) normTail tailMajorant.summable).trans_eq
      tailMajorant.tsum_eq)

/-- Same tail control for the exact weighted derivative numerator. -/
theorem norm_weighted_le (t : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    ‖powerSeries (weightedCoefficient t) q‖ ≤ 2 * (‖q‖ / (1 - ‖q‖) ^ 2) := by
  have hr : ‖‖q‖‖ < 1 := by simpa using hq
  have geom := (hasSum_coe_mul_geometric_of_norm_lt_one hr).mul_left (2 : ℝ)
  have hm (n : ℕ) : ‖modeTerm (weightedCoefficient t) q n‖ ≤ 2 * ((n : ℝ) * ‖q‖ ^ n) := by
    rw [modeTerm, norm_mul, norm_pow, Complex.norm_natCast, weightedCoefficient, Nat.cast_mul]
    have hc : (thetaCoefficient t n : ℝ) ≤ 2 := by exact_mod_cast thetaCoefficient_le_two t n
    calc
      _ ≤ ((n : ℝ) * 2) * ‖q‖ ^ n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg n))
          (pow_nonneg (norm_nonneg _) _)
      _ = _ := by ring
  have normSum : Summable (fun n : ℕ => ‖modeTerm (weightedCoefficient t) q n‖) :=
    geom.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hm
  unfold powerSeries
  exact (norm_tsum_le_tsum_norm normSum).trans
    ((Summable.tsum_le_tsum hm normSum geom.summable).trans_eq geom.tsum_eq)

private def step (τ : ℂ) (n : ℕ) : ℂ := (2 : ℂ) ^ n * τ

private theorem step_upper {τ : ℂ} (inside : τ ∈ upper) (n : ℕ) : step τ n ∈ upper := by
  have iy : 0 < τ.im := inside
  have phase : step τ n = (((2 : ℝ) ^ n : ℝ) : ℂ) * τ := by
    unfold step
    rw [Complex.ofReal_pow, Complex.ofReal_ofNat]
  change 0 < (step τ n).im
  rw [phase, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  exact mul_pos (by positivity) iy

private theorem step_height {τ : ℂ} (inside : τ ∈ upper) :
    Tendsto (fun n => (step τ n).im) atTop atTop := by
  have phase (n : ℕ) : step τ n = (((2 : ℝ) ^ n : ℝ) : ℂ) * τ := by
    unfold step
    rw [Complex.ofReal_pow, Complex.ofReal_ofNat]
  simp_rw [phase, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  exact (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).atTop_mul_const inside

private theorem exp_step_height {τ : ℂ} (inside : τ ∈ upper) {c : ℝ} (pos : 0 < c) :
    Tendsto (fun n => Real.exp (-c * (step τ n).im)) atTop (𝓝 0) := by
  have grow := (step_height inside).const_mul_atTop pos
  simpa only [Function.comp_def, neg_mul] using
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp grow)

private theorem nome_radius_tends {τ : ℂ} (inside : τ ∈ upper) :
    Tendsto (fun n => ‖exactNome (step τ n)‖) atTop (𝓝 0) := by
  simpa only [norm_nome, radius] using exp_step_height inside Real.pi_pos

private theorem coreLimit (t : ℕ) {τ : ℂ} (inside : τ ∈ upper) :
    Tendsto (fun n => powerSeries (thetaCoefficient t) (exactNome (step τ n))) atTop (𝓝 1) := by
  have hq := nome_radius_tends inside
  have bound : Tendsto (fun n => 2 * ‖exactNome (step τ n)‖ / (1 - ‖exactNome (step τ n)‖))
      atTop (𝓝 0) := by
    have d := (hq.const_mul 2).div (tendsto_const_nhds.sub hq) (by norm_num : (1 - 0 : ℝ) ≠ 0)
    have funcs :
        ((fun n => 2 * ‖exactNome (step τ n)‖) / (fun n => 1 - ‖exactNome (step τ n)‖)) =
          (fun n => 2 * ‖exactNome (step τ n)‖ / (1 - ‖exactNome (step τ n)‖)) := by
      funext n
      exact Pi.div_apply _ _ _
    rw [funcs] at d
    simpa only [mul_zero, sub_zero, zero_div] using d
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => norm_core_sub_one_le t ?_) bound
  simpa only [norm_nome] using radius_lt_one (step_upper inside n)

private theorem weightedLimit (t : ℕ) {τ : ℂ} (inside : τ ∈ upper) :
    Tendsto (fun n => powerSeries (weightedCoefficient t) (exactNome (step τ n))) atTop (𝓝 0) := by
  have hq := nome_radius_tends inside
  have den := (tendsto_const_nhds.sub hq : Tendsto
    (fun n => (1 : ℝ) - ‖exactNome (step τ n)‖) atTop (𝓝 (1 - 0))).pow 2
  have bound : Tendsto (fun n => 2 * (‖exactNome (step τ n)‖ / (1 - ‖exactNome (step τ n)‖) ^ 2))
      atTop (𝓝 0) := by
    simpa using (hq.div den (by norm_num : ((1 - 0 : ℝ) ^ 2) ≠ 0)).const_mul 2
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => norm_weighted_le t ?_) bound
  simpa only [norm_nome] using radius_lt_one (step_upper inside n)

private theorem thetaThreeLimit {τ : ℂ} (inside : τ ∈ upper) :
    Tendsto (fun n => thetaSeries 1 (step τ n)) atTop (𝓝 1) := by
  simpa [thetaSeries, thetaPrefactor] using coreLimit 1 inside

private theorem thetaTwoLimit {τ : ℂ} (inside : τ ∈ upper) :
    Tendsto (fun n => thetaSeries 2 (step τ n)) atTop (𝓝 0) := by
  have pref : Tendsto (fun n => quarterPrefactor (step τ n)) atTop (𝓝 0) := by
    have value (z : ℂ) : ‖quarterPrefactor z‖ = 2 * Real.exp (-(Real.pi / 4) * z.im) := by
      unfold quarterPrefactor
      rw [norm_mul, Complex.norm_exp, Complex.norm_ofNat]
      congr 2
      simp [Complex.mul_re, Complex.mul_im]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp_rw [value]
    simpa using (exp_step_height inside (show 0 < Real.pi / 4 by positivity)).const_mul 2
  simpa [thetaSeries, thetaPrefactor] using pref.mul (coreLimit 2 inside)

private theorem thetaLogLimit (t : ℕ) {τ : ℂ} (inside : τ ∈ upper) :
    Tendsto (fun n => logDeriv (thetaSeries t) (step τ n)) atTop
      (𝓝 (Complex.I * (Real.pi : ℂ) * (if t = 1 then 0 else 1 / 4))) := by
  have ratio := (weightedLimit t inside).div (coreLimit t inside) one_ne_zero
  have exactLog (n : ℕ) :
      logDeriv (thetaSeries t) (step τ n) =
        Complex.I * (Real.pi : ℂ) * thetaRatio t (exactNome (step τ n)) :=
    logDeriv_thetaSeries_eq t (jacobiSeriesIdentity t) (step_upper inside n)
  simp_rw [exactLog, thetaRatio]
  simpa only [Pi.div_apply, zero_div, zero_add] using (ratio.add_const (if t = 1 then 0 else 1 / 4)).const_mul
    (Complex.I * (Real.pi : ℂ))

/-- No abstract cusp limit remains for the actual theta kernels. -/
theorem actualDoublingLimit : DoublingLimit (thetaSeries 1) (thetaSeries 2) := by
  intro τ inside
  have hm := (thetaLogLimit 2 inside).sub (thetaLogLimit 1 inside)
  have denom := ((thetaThreeLimit inside).pow 4).sub ((thetaTwoLimit inside).pow 4)
  have hphase : Complex.I * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (by exact_mod_cast Real.pi_ne_zero)
  have nonzero : Complex.I * (Real.pi : ℂ) * ((1 : ℂ) ^ 4 - 0 ^ 4) ≠ 0 := by
    simp [hphase]
  have limit := (hm.const_mul (4 : ℂ)).div (denom.const_mul (Complex.I * (Real.pi : ℂ))) nonzero
  change Tendsto (fun n => normalizedRate (thetaSeries 1) (thetaSeries 2) (step τ n)) atTop (𝓝 1)
  have value : (4 * ((Complex.I * (Real.pi : ℂ) * (if (2 : ℕ) = 1 then 0 else 1 / 4)) -
      Complex.I * (Real.pi : ℂ) * (if (1 : ℕ) = 1 then 0 else 1 / 4))) /
      (Complex.I * (Real.pi : ℂ) * (1 ^ 4 - 0 ^ 4)) = 1 := by
    have piNZ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    norm_num
    field_simp [piNZ, Complex.I_ne_zero]
  have funcs :
      ((fun n => 4 * (logDeriv (thetaSeries 2) (step τ n) - logDeriv (thetaSeries 1) (step τ n))) /
        (fun n => Complex.I * (Real.pi : ℂ) * (thetaSeries 1 (step τ n) ^ 4 - thetaSeries 2 (step τ n) ^ 4))) =
      (fun n => normalizedRate (thetaSeries 1) (thetaSeries 2) (step τ n)) := by
    funext n
    rw [Pi.div_apply, normalizedRate]
  rw [value, funcs] at limit
  exact limit

end
end KiwiLean.R400.ThetaCusp
