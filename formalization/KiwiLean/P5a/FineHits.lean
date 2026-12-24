module

public import KiwiLean.P5a.Bernstein

/-!
# Exponential bound for predictable hit counts

For zero-one observations the exponential is exactly affine. Its predictable
compensator is therefore bounded using the conditional first moment only.
The final estimate allows any upper bounds on these conditional moments.
-/

@[expose] public section
namespace KiwiLean.P5a.FineBins
open Filter MeasureTheory Real Finset
open scoped ProbabilityTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m} {Z P : ℕ → Ω → ℝ} {n : ℕ}

private theorem hit_step {t : ℕ} (had : Measurable[ℱ (t+1)] (Z t))
    (hz : ∀ ω, Z t ω = 0 ∨ Z t ω = 1) :
    Integrable (fun ω => exp (Z t ω)) μ ∧ ∀ᵐ ω ∂μ,
      μ[(fun x => exp (Z t x)) | ℱ t] ω ≤ exp ((exp 1 - 1) * μ[Z t | ℱ t] ω) := by
  have hi : Integrable (Z t) μ := by
    refine Integrable.of_bound (had.mono (ℱ.le _) le_rfl).aestronglyMeasurable 1
      (ae_of_all _ fun ω => ?_)
    rcases hz ω with he | he <;> simp [he]
  have he : (fun ω => exp (Z t ω)) = (fun _ => (1 : ℝ)) + (exp 1 - 1) • Z t := by
    funext ω
    rcases hz ω with he | he <;> simp [he]
  have h₀ := integrable_const (μ := μ) (1 : ℝ)
  have h₁ := hi.smul (exp 1 - 1)
  rw [he]
  refine ⟨h₀.add h₁, ?_⟩
  have hlin := condExp_add h₀ h₁ (ℱ t)
  rw [condExp_const (ℱ.le _)] at hlin
  filter_upwards [hlin, condExp_smul (μ := μ) (exp 1 - 1) (Z t) (ℱ t)] with ω hω hs
  rw [hω, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, add_comm]
  exact add_one_le_exp _

/-- The compensated exponential has mean at most one for any adapted zero-one process. -/
theorem hit_exponential (had : ∀ t < n, Measurable[ℱ (t+1)] (Z t))
    (hz : ∀ t < n, ∀ ω, Z t ω = 0 ∨ Z t ω = 1) :
    let Y := fun ω => exp ((∑ t ∈ range n, Z t ω) -
      (exp 1 - 1) * ∑ t ∈ range n, μ[Z t | ℱ t] ω)
    Integrable Y μ ∧ (∫ ω, Y ω ∂μ) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let Y := fun ω => exp ((∑ t ∈ range n, Z t ω) -
      (exp 1 - 1) * ∑ t ∈ range n, μ[Z t | ℱ t] ω)
    obtain ⟨hi,hle⟩ : Integrable Y μ ∧ (∫ ω, Y ω ∂μ) ≤ 1 :=
      ih (fun t ht => had t (Nat.lt_succ_of_lt ht)) (fun t ht => hz t (Nat.lt_succ_of_lt ht))
    let v := μ[Z n | ℱ n]
    let W := fun ω => Y ω / exp ((exp 1 - 1) * v ω)
    let g := fun ω => exp (Z n ω)
    have hmY : Measurable[ℱ n] Y := by
      have hsum : Measurable[ℱ n] (fun ω => ∑ t ∈ range n, Z t ω) := by
        refine Finset.measurable_fun_sum _ fun i hi => ?_
        exact (had i (Nat.lt_succ_of_lt (mem_range.mp hi))).mono
          (ℱ.mono (mem_range.mp hi)) le_rfl
      have hsum' : Measurable[ℱ n] (fun ω => ∑ t ∈ range n, μ[Z t | ℱ t] ω) := by
        refine Finset.measurable_fun_sum _ fun i hi => ?_
        exact stronglyMeasurable_condExp.measurable.mono (ℱ.mono (mem_range.mp hi).le) le_rfl
      exact (hsum.sub (measurable_const.mul hsum')).exp
    have hmv : Measurable[ℱ n] v := stronglyMeasurable_condExp.measurable
    have hmW : Measurable[ℱ n] W := hmY.div (measurable_const.mul hmv).exp
    have hzn := hz n (Nat.lt_succ_self n)
    have hv : 0 ≤ᵐ[μ] v := by
      apply condExp_nonneg
      refine ae_of_all _ fun ω => ?_
      rcases hzn ω with he | he <;> simp [he]
    have hW : Integrable W μ := by
      refine hi.mono' (hmW.mono (ℱ.le n) le_rfl).aestronglyMeasurable ?_
      filter_upwards [hv] with ω hω
      have hy : 0 ≤ Y ω := (exp_pos _).le
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hy (exp_pos _).le)]
      exact div_le_self hy (one_le_exp (mul_nonneg (sub_nonneg.mpr (one_le_exp zero_le_one)) hω))
    obtain ⟨hg,hmg⟩ := hit_step (μ := μ) (had n (Nat.lt_succ_self n)) hzn
    have hprod : Integrable (W * g) μ := by
      refine hW.mul_bdd hg.aestronglyMeasurable (c := exp 1) (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact exp_le_exp.mpr (by rcases hzn ω with he | he <;> simp [he])
    have heq : (fun ω => exp ((∑ t ∈ range (n+1), Z t ω) -
        (exp 1 - 1) * ∑ t ∈ range (n+1), μ[Z t | ℱ t] ω)) = W * g := by
      funext ω
      simp only [Pi.mul_apply, W, g, Y, v, sum_range_succ, ← exp_sub, ← exp_add]
      ring_nf
    dsimp only
    rw [heq]
    refine ⟨hprod, le_trans ?_ hle⟩
    rw [← integral_condExp (ℱ.le n) (f := W * g)]
    refine integral_mono_ae integrable_condExp hi ?_
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hmW.stronglyMeasurable hprod hg,
      hmg] with ω he hm
    rw [he, Pi.mul_apply]
    have hy : 0 ≤ Y ω := (exp_pos _).le
    exact (mul_le_mul_of_nonneg_left hm (div_nonneg hy (exp_pos _).le)).trans_eq
      (div_mul_cancel₀ _ (exp_pos _).ne')

/-- Large hit count with small total conditional hit budget. -/
theorem hit_tail (had : ∀ t < n, Measurable[ℱ (t+1)] (Z t))
    (hz : ∀ t < n, ∀ ω, Z t ω = 0 ∨ Z t ω = 1)
    (hp : ∀ t < n, μ[Z t | ℱ t] ≤ᵐ[μ] P t) (u : ℝ) :
    μ.real {ω | u ≤ ∑ t ∈ range n, Z t ω ∧
      (∑ t ∈ range n, P t ω) ≤ u / (2 * (exp 1 - 1))} ≤ exp (-u/2) := by
  obtain ⟨hi,hle⟩ := hit_exponential (μ := μ) had hz
  have hm := (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ fun _ => (exp_pos _).le) hi (exp (u/2))).trans hle
  simp only [exp_le_exp] at hm
  rw [neg_div, exp_neg, ← one_div, le_div_iff₀' (exp_pos _)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le) hm
  apply ENNReal.toReal_mono (measure_ne_top μ _)
  apply measure_mono_ae
  have hv : ∀ᵐ ω ∂μ, ∀ t ∈ range n, μ[Z t | ℱ t] ω ≤ P t ω :=
    (eventually_all_finset _).mpr fun t ht => hp t (mem_range.mp ht)
  filter_upwards [hv] with ω hω
  rintro ⟨hz',hp'⟩
  have hc : 0 < exp 1 - 1 := by linarith [add_one_le_exp 1]
  have hb := (le_div_iff₀ (by positivity : 0 < 2 * (exp 1 - 1))).mp
    ((sum_le_sum hω).trans hp')
  linarith only [hb, hz']

end KiwiLean.P5a.FineBins
