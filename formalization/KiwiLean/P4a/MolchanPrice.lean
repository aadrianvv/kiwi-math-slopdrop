import KiwiLean.P4b.OrthantEnergy

/-! A fixed Cameron–Martin price on every finite grid. A Cauchy
translation costing an exponent two can be interpolated with the
untranslated event by Gaussian log-concavity. This yields exponent
1+δ with cost independent of the number and spacing of observations. -/
namespace KiwiLean.P4a.Molchan
open MeasureTheory ProbabilityTheory Real
open KiwiLean.P4b.Gauss

private lemma price_calc {p z r δ : ℝ} (hd : 0 < δ) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (htr : p^2 ≤ exp ((4/δ)^2) * z)
    (hpl : p^(1-δ) * z^δ ≤ r) :
    p^(1+δ) ≤ exp (16/δ) * r := by
  rcases hp.eq_or_lt with he | hp
  · rw [← he,zero_rpow (by positivity)]
    positivity
  have hz : 0 < z := pos_of_mul_pos_right ((pow_pos hp 2).trans_le htr) (exp_pos _).le
  have hl := log_le_log (pow_pos hp 2) htr
  rw [log_pow,log_mul (exp_pos _).ne' hz.ne',log_exp,Nat.cast_ofNat] at hl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hpl (exp_pos _).le)
  rw [rpow_def_of_pos hp, rpow_def_of_pos hp, rpow_def_of_pos hz,
    ← exp_add,← exp_add,exp_le_exp]
  have h := mul_le_mul_of_nonneg_left hl hd.le
  rw [mul_add,show δ*(4/δ)^2 = 16/δ by field_simp; ring] at h
  linarith

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → (ι → ℝ)} {A : ι → ι → ℝ}

/-- The anchor is one coordinate of variance 1 whose covariance with
all observed values is at least 1/2. Singularity is allowed. -/
theorem finite_price (hX : HasGaussianLaw X μ) (hc : ∀ i, ∫ ω, X ω i ∂μ = 0)
    (hA : ∀ i j, cov[fun ω ↦ X ω i,fun ω ↦ X ω j; μ] = A i j)
    (i₀ : ι) (hdiag : A i₀ i₀ = 1) (ha : ∀ i, 1/2 ≤ A i i₀)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1) :
    Orthant X μ (fun _ ↦ 1) ^ (1+δ) ≤ exp (16/δ) * Orthant X μ (fun _ ↦ -1) := by
  classical
  obtain ⟨M,hM,he⟩ := gaussian_factor hX hc hA
  have hm : AEMeasurable (applyRows M) (normal ι) := by fun_prop
  rw [orthant_law hX.aemeasurable,he,← orthant_law hm]
  let w := fun i ↦ if i = i₀ then 4/δ else 0
  let x : ι → ℝ := fun _ ↦ 1
  let y := x - action A w
  have hw (i) : action A w i = (4/δ) * A i i₀ := by simp [action,w]
  have hq : energy A w = (4/δ)^2 := by
    simp only [energy,hw]
    simp [w,hdiag,sq]
  have ht := gram_shift hM x w
  rw [hq] at ht
  have hu : (1-δ) • x + δ • y ≤ (fun _ ↦ (-1:ℝ)) := by
    intro i
    change (1-δ) * 1 + δ*(1-action A w i) ≤ -1
    rw [hw,mul_sub δ,← mul_assoc δ, mul_div_cancel₀ _ hd.ne']
    linarith [ha i]
  refine price_calc hd measureReal_nonneg measureReal_nonneg ht ?_
  exact (orthant_pl _ _ (normal_pl ι) (sub_nonneg.mpr hd'.le) hd.le
    (by ring) x y).trans (measureReal_mono (fun _ hh ↦ le_trans hh hu))

#print axioms finite_price
end KiwiLean.P4a.Molchan
