module

public import KiwiLean.S0512.DualPointwise
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

namespace KiwiLean.S0512

open MeasureTheory Set Filter
open scoped Topology ENNReal

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

def BoundedTestCalibrated (μ : Measure Ω) (B X : Ω → ℝ) : Prop :=
  ∀ g : ℝ → ℝ, Measurable g → (∃ C : ℝ, ∀ x, |g x| ≤ C) →
    ∫ ω, (B ω - X ω) * g (X ω) ∂μ = 0

def probabilityPrior (μ : Measure Ω) (B : Ω → ℝ) : ℝ :=
  ∫ ω, B ω ∂μ

def disagreementIndicator (X Y : Ω → ℝ) (d : ℝ) (ω : Ω) : ℝ :=
  if d ≤ |X ω - Y ω| then 1 else 0

def probabilityDisagreement (μ : Measure Ω) (X Y : Ω → ℝ) (d : ℝ) : ℝ :=
  ∫ ω, disagreementIndicator X Y d ω ∂μ

def dualRHS (a c : ℝ) (B X Y : Ω → ℝ) (f g : ℝ → ℝ) (ω : Ω) : ℝ :=
  a * B ω + c * (1 - B ω) + (B ω - X ω) * f (X ω) +
    (B ω - Y ω) * g (Y ω)

def forecastPosPart (x : ℝ) : ℝ := max x 0

def forecastTruncPos (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  min (forecastPosPart (f x)) n

lemma forecastPosPart_nonneg (x : ℝ) : 0 ≤ forecastPosPart x :=
  le_max_right _ _

lemma forecastTruncPos_nonneg (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    0 ≤ forecastTruncPos f n x := by
  exact le_min (forecastPosPart_nonneg _) (Nat.cast_nonneg _)

lemma forecastTruncPos_le (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    forecastTruncPos f n x ≤ n :=
  min_le_right _ _

lemma abs_forecastTruncPos_le (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    |forecastTruncPos f n x| ≤ n := by
  rw [abs_of_nonneg (forecastTruncPos_nonneg f n x)]
  exact forecastTruncPos_le f n x

lemma measurable_forecastTruncPos {f : ℝ → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable (forecastTruncPos f n) := by
  unfold forecastTruncPos forecastPosPart
  fun_prop

lemma monotone_forecastTruncPos (f : ℝ → ℝ) (x : ℝ) :
    Monotone (fun n : ℕ => forecastTruncPos f n x) := by
  intro m n hmn
  exact min_le_min_left _ (by exact_mod_cast hmn)

lemma tendsto_forecastTruncPos (f : ℝ → ℝ) (x : ℝ) :
    Tendsto (fun n : ℕ => forecastTruncPos f n x) atTop
      (𝓝 (forecastPosPart (f x))) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (forecastPosPart (f x))
  apply tendsto_atTop_of_eventually_const (i₀ := n)
  intro m hnm
  exact min_eq_left (hn.trans (by exact_mod_cast hnm))

lemma mul_forecastTruncPos_le_abs_mul {f : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    x * forecastTruncPos f n x ≤ |x * f x| := by
  by_cases hfx : 0 ≤ f x
  · rw [forecastTruncPos, forecastPosPart, max_eq_left hfx]
    calc
      x * min (f x) (n : ℝ) ≤ x * f x :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) hx
      _ ≤ |x * f x| := le_abs_self _
  · have hfx' : f x ≤ 0 := le_of_not_ge hfx
    simp [forecastTruncPos, forecastPosPart, max_eq_right hfx']
    positivity

lemma mul_forecastPosPart_le_abs_mul {f : ℝ → ℝ} {x : ℝ} (_hx : 0 ≤ x) :
    x * forecastPosPart (f x) ≤ |x * f x| := by
  by_cases hfx : 0 ≤ f x
  · rw [forecastPosPart, max_eq_left hfx]
    exact le_abs_self _
  · have hfx' : f x ≤ 0 := le_of_not_ge hfx
    simp [forecastPosPart, max_eq_right hfx']
    positivity

lemma forecastPosPart_sub_posPart_neg (x : ℝ) :
    forecastPosPart x - forecastPosPart (-x) = x := by
  rcases le_total 0 x with hx | hx
  · rw [forecastPosPart, forecastPosPart, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
    ring
  · rw [forecastPosPart, forecastPosPart, max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
    ring

def posOutcomeSeq (B X : Ω → ℝ) (f : ℝ → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  B ω * forecastTruncPos f n (X ω)

def posForecastSeq (X : Ω → ℝ) (f : ℝ → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  X ω * forecastTruncPos f n (X ω)

def posOutcomeLimit (B X : Ω → ℝ) (f : ℝ → ℝ) (ω : Ω) : ℝ :=
  B ω * forecastPosPart (f (X ω))

def posForecastLimit (X : Ω → ℝ) (f : ℝ → ℝ) (ω : Ω) : ℝ :=
  X ω * forecastPosPart (f (X ω))

lemma measurable_posOutcomeSeq {B X : Ω → ℝ} {f : ℝ → ℝ}
    (hB : Measurable B) (hX : Measurable X) (hf : Measurable f) (n : ℕ) :
    Measurable (posOutcomeSeq B X f n) := by
  exact hB.mul ((measurable_forecastTruncPos hf n).comp hX)

lemma measurable_posForecastSeq {X : Ω → ℝ} {f : ℝ → ℝ}
    (hX : Measurable X) (hf : Measurable f) (n : ℕ) :
    Measurable (posForecastSeq X f n) := by
  exact hX.mul ((measurable_forecastTruncPos hf n).comp hX)

lemma measurable_posOutcomeLimit {B X : Ω → ℝ} {f : ℝ → ℝ}
    (hB : Measurable B) (hX : Measurable X) (hf : Measurable f) :
    Measurable (posOutcomeLimit B X f) := by
  exact hB.mul ((hf.max measurable_const).comp hX)

lemma measurable_posForecastLimit {X : Ω → ℝ} {f : ℝ → ℝ}
    (hX : Measurable X) (hf : Measurable f) :
    Measurable (posForecastLimit X f) := by
  exact hX.mul ((hf.max measurable_const).comp hX)

omit [MeasurableSpace Ω] in
lemma norm_posOutcomeSeq_le {B X : Ω → ℝ} {f : ℝ → ℝ}
    (hB1 : ∀ ω, B ω ≤ 1) (hB0 : ∀ ω, 0 ≤ B ω) (n : ℕ) (ω : Ω) :
    ‖posOutcomeSeq B X f n ω‖ ≤ n := by
  rw [posOutcomeSeq, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (hB0 ω), abs_of_nonneg (forecastTruncPos_nonneg f n (X ω))]
  calc
    B ω * forecastTruncPos f n (X ω) ≤ 1 * n :=
      mul_le_mul (hB1 ω) (forecastTruncPos_le f n (X ω))
        (forecastTruncPos_nonneg f n (X ω)) zero_le_one
    _ = n := one_mul _

omit [MeasurableSpace Ω] in
lemma norm_posForecastSeq_le {X : Ω → ℝ} {f : ℝ → ℝ}
    (hX0 : ∀ ω, 0 ≤ X ω) (hX1 : ∀ ω, X ω ≤ 1) (n : ℕ) (ω : Ω) :
    ‖posForecastSeq X f n ω‖ ≤ n := by
  rw [posForecastSeq, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (hX0 ω), abs_of_nonneg (forecastTruncPos_nonneg f n (X ω))]
  calc
    X ω * forecastTruncPos f n (X ω) ≤ 1 * n :=
      mul_le_mul (hX1 ω) (forecastTruncPos_le f n (X ω))
        (forecastTruncPos_nonneg f n (X ω)) zero_le_one
    _ = n := one_mul _

omit [MeasurableSpace Ω] in
lemma posOutcomeSeq_nonneg {B X : Ω → ℝ} {f : ℝ → ℝ}
    (hB0 : ∀ ω, 0 ≤ B ω) (n : ℕ) (ω : Ω) : 0 ≤ posOutcomeSeq B X f n ω :=
  mul_nonneg (hB0 ω) (forecastTruncPos_nonneg f n (X ω))

omit [MeasurableSpace Ω] in
lemma posForecastSeq_nonneg {X : Ω → ℝ} {f : ℝ → ℝ}
    (hX0 : ∀ ω, 0 ≤ X ω) (n : ℕ) (ω : Ω) : 0 ≤ posForecastSeq X f n ω :=
  mul_nonneg (hX0 ω) (forecastTruncPos_nonneg f n (X ω))

omit [MeasurableSpace Ω] in
lemma posOutcomeLimit_nonneg {B X : Ω → ℝ} {f : ℝ → ℝ}
    (hB0 : ∀ ω, 0 ≤ B ω) (ω : Ω) : 0 ≤ posOutcomeLimit B X f ω :=
  mul_nonneg (hB0 ω) (forecastPosPart_nonneg _)

omit [MeasurableSpace Ω] in
lemma posForecastLimit_nonneg {X : Ω → ℝ} {f : ℝ → ℝ}
    (hX0 : ∀ ω, 0 ≤ X ω) (ω : Ω) : 0 ≤ posForecastLimit X f ω :=
  mul_nonneg (hX0 ω) (forecastPosPart_nonneg _)

lemma integrable_posParts_of_calibrated [IsProbabilityMeasure μ]
    {B X : Ω → ℝ} {f : ℝ → ℝ} {C : ℝ}
    (hB : Measurable B) (hX : Measurable X) (hf : Measurable f)
    (hB0 : ∀ ω, 0 ≤ B ω) (hB1 : ∀ ω, B ω ≤ 1)
    (hX0 : ∀ ω, 0 ≤ X ω) (hX1 : ∀ ω, X ω ≤ 1)
    (hcal : BoundedTestCalibrated μ B X)
    (hC : ∀ x, 0 ≤ x → x ≤ 1 → |x * f x| ≤ C) :
    Integrable (posOutcomeLimit B X f) μ ∧ Integrable (posForecastLimit X f) μ ∧
      (∫ ω, posOutcomeLimit B X f ω ∂μ) = ∫ ω, posForecastLimit X f ω ∂μ := by
  have hF_int (n : ℕ) : Integrable (posOutcomeSeq B X f n) μ :=
    Integrable.of_bound (measurable_posOutcomeSeq hB hX hf n).aestronglyMeasurable n
      (ae_of_all _ (norm_posOutcomeSeq_le hB1 hB0 n))
  have hG_int (n : ℕ) : Integrable (posForecastSeq X f n) μ :=
    Integrable.of_bound (measurable_posForecastSeq hX hf n).aestronglyMeasurable n
      (ae_of_all _ (norm_posForecastSeq_le hX0 hX1 n))
  have heq (n : ℕ) :
      (∫ ω, posOutcomeSeq B X f n ω ∂μ) = ∫ ω, posForecastSeq X f n ω ∂μ := by
    have h := hcal (forecastTruncPos f n) (measurable_forecastTruncPos hf n)
      ⟨n, fun x => abs_forecastTruncPos_le f n x⟩
    simp only [sub_mul] at h
    change (∫ ω, posOutcomeSeq B X f n ω - posForecastSeq X f n ω ∂μ) = 0 at h
    rw [integral_sub (hF_int n) (hG_int n)] at h
    exact sub_eq_zero.mp h
  have hG_le (n : ℕ) : (∫ ω, posForecastSeq X f n ω ∂μ) ≤ C := by
    calc
      (∫ ω, posForecastSeq X f n ω ∂μ) ≤ ∫ _ω : Ω, C ∂μ := by
        apply integral_mono_ae (hG_int n) (integrable_const C)
        filter_upwards [] with ω
        exact (mul_forecastTruncPos_le_abs_mul (hX0 ω) n).trans (hC (X ω) (hX0 ω) (hX1 ω))
      _ = C := by simp
  have hF_le (n : ℕ) : (∫ ω, posOutcomeSeq B X f n ω ∂μ) ≤ C := by
    rw [heq n]
    exact hG_le n
  have hF_mono : Monotone (fun n : ℕ => posOutcomeSeq B X f n) := by
    intro m n hmn ω
    exact mul_le_mul_of_nonneg_left (monotone_forecastTruncPos f (X ω) hmn) (hB0 ω)
  have hG_mono : Monotone (fun n : ℕ => posForecastSeq X f n) := by
    intro m n hmn ω
    exact mul_le_mul_of_nonneg_left (monotone_forecastTruncPos f (X ω) hmn) (hX0 ω)
  have hF_tendsto (ω : Ω) :
      Tendsto (fun n : ℕ => posOutcomeSeq B X f n ω) atTop
        (𝓝 (posOutcomeLimit B X f ω)) := by
    exact (tendsto_forecastTruncPos f (X ω)).const_mul (B ω)
  have hG_tendsto (ω : Ω) :
      Tendsto (fun n : ℕ => posForecastSeq X f n ω) atTop
        (𝓝 (posForecastLimit X f ω)) := by
    exact (tendsto_forecastTruncPos f (X ω)).const_mul (X ω)
  have hG_limit_int : Integrable (posForecastLimit X f) μ := by
    apply Integrable.of_bound (measurable_posForecastLimit hX hf).aestronglyMeasurable C
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (posForecastLimit_nonneg hX0 ω)]
    exact (mul_forecastPosPart_le_abs_mul (hX0 ω)).trans (hC (X ω) (hX0 ω) (hX1 ω))
  have hsup (ω : Ω) :
      ENNReal.ofReal (posOutcomeLimit B X f ω) =
        ⨆ n : ℕ, ENNReal.ofReal (posOutcomeSeq B X f n ω) := by
    apply le_antisymm
    · apply le_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp (hF_tendsto ω))
      intro n
      exact le_iSup (fun n : ℕ => ENNReal.ofReal (posOutcomeSeq B X f n ω)) n
    · apply iSup_le
      intro n
      apply ENNReal.ofReal_le_ofReal
      apply ge_of_tendsto (hF_tendsto ω)
      filter_upwards [eventually_ge_atTop n] with m hm
      exact hF_mono hm ω
  have hF_finite : HasFiniteIntegral (posOutcomeLimit B X f) μ := by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (posOutcomeLimit_nonneg hB0))]
    calc
      (∫⁻ ω, ENNReal.ofReal (posOutcomeLimit B X f ω) ∂μ) =
          ∫⁻ ω, (⨆ n : ℕ, ENNReal.ofReal (posOutcomeSeq B X f n ω)) ∂μ :=
        lintegral_congr hsup
      _ = ⨆ n : ℕ, ∫⁻ ω, ENNReal.ofReal (posOutcomeSeq B X f n ω) ∂μ := by
        apply lintegral_iSup
        · intro n
          exact (measurable_posOutcomeSeq hB hX hf n).ennreal_ofReal
        · intro m n hmn ω
          exact ENNReal.ofReal_le_ofReal (hF_mono hmn ω)
      _ ≤ ENNReal.ofReal C := by
        apply iSup_le
        intro n
        rw [← ofReal_integral_eq_lintegral_ofReal (hF_int n)
          (ae_of_all _ (posOutcomeSeq_nonneg hB0 n))]
        exact ENNReal.ofReal_le_ofReal (hF_le n)
      _ < ∞ := ENNReal.ofReal_lt_top
  have hF_limit_int : Integrable (posOutcomeLimit B X f) μ :=
    ⟨(measurable_posOutcomeLimit hB hX hf).aestronglyMeasurable, hF_finite⟩
  have hF_integral_tendsto :
      Tendsto (fun n : ℕ => ∫ ω, posOutcomeSeq B X f n ω ∂μ) atTop
        (𝓝 (∫ ω, posOutcomeLimit B X f ω ∂μ)) := by
    apply integral_tendsto_of_tendsto_of_monotone hF_int hF_limit_int
    · exact ae_of_all _ fun ω m n hmn => hF_mono hmn ω
    · exact ae_of_all _ hF_tendsto
  have hG_integral_tendsto :
      Tendsto (fun n : ℕ => ∫ ω, posForecastSeq X f n ω ∂μ) atTop
        (𝓝 (∫ ω, posForecastLimit X f ω ∂μ)) := by
    apply integral_tendsto_of_tendsto_of_monotone hG_int hG_limit_int
    · exact ae_of_all _ fun ω m n hmn => hG_mono hmn ω
    · exact ae_of_all _ hG_tendsto
  simp_rw [← heq] at hG_integral_tendsto
  exact ⟨hF_limit_int, hG_limit_int,
    tendsto_nhds_unique hF_integral_tendsto hG_integral_tendsto⟩

def calibrationCorrection (B X : Ω → ℝ) (f : ℝ → ℝ) (ω : Ω) : ℝ :=
  (B ω - X ω) * f (X ω)

lemma integrable_calibrationCorrection_of_calibrated [IsProbabilityMeasure μ]
    {B X : Ω → ℝ} {f : ℝ → ℝ} {C : ℝ}
    (hB : Measurable B) (hX : Measurable X) (hf : Measurable f)
    (hB0 : ∀ ω, 0 ≤ B ω) (hB1 : ∀ ω, B ω ≤ 1)
    (hX0 : ∀ ω, 0 ≤ X ω) (hX1 : ∀ ω, X ω ≤ 1)
    (hcal : BoundedTestCalibrated μ B X)
    (hC : ∀ x, 0 ≤ x → x ≤ 1 → |x * f x| ≤ C) :
    Integrable (calibrationCorrection B X f) μ ∧
      (∫ ω, calibrationCorrection B X f ω ∂μ) = 0 := by
  obtain ⟨hBp, hXp, heqpos⟩ := integrable_posParts_of_calibrated
    hB hX hf hB0 hB1 hX0 hX1 hcal hC
  obtain ⟨hBn, hXn, heqneg⟩ := integrable_posParts_of_calibrated
    hB hX hf.neg hB0 hB1 hX0 hX1 hcal
      (fun x hx0 hx1 => by
        simpa only [Pi.neg_apply, mul_neg, abs_neg] using hC x hx0 hx1)
  have hdecomp (ω : Ω) :
      calibrationCorrection B X f ω =
        (posOutcomeLimit B X f ω - posForecastLimit X f ω) -
          (posOutcomeLimit B X (-f) ω - posForecastLimit X (-f) ω) := by
    have h := forecastPosPart_sub_posPart_neg (f (X ω))
    simp only [calibrationCorrection, posOutcomeLimit, posForecastLimit, Pi.neg_apply]
    linear_combination -(B ω - X ω) * h
  have hInt : Integrable (calibrationCorrection B X f) μ := by
    rw [show calibrationCorrection B X f = fun ω =>
      (posOutcomeLimit B X f ω - posForecastLimit X f ω) -
        (posOutcomeLimit B X (-f) ω - posForecastLimit X (-f) ω) from funext hdecomp]
    exact (hBp.sub hXp).sub (hBn.sub hXn)
  refine ⟨hInt, ?_⟩
  calc
    (∫ ω, calibrationCorrection B X f ω ∂μ) =
        ∫ ω, (posOutcomeLimit B X f ω - posForecastLimit X f ω) -
          (posOutcomeLimit B X (-f) ω - posForecastLimit X (-f) ω) ∂μ :=
      integral_congr_ae (ae_of_all _ hdecomp)
    _ = (∫ ω, posOutcomeLimit B X f ω - posForecastLimit X f ω ∂μ) -
        (∫ ω, posOutcomeLimit B X (-f) ω - posForecastLimit X (-f) ω ∂μ) :=
      integral_sub (hBp.sub hXp) (hBn.sub hXn)
    _ = 0 := by
      rw [integral_sub hBp hXp, integral_sub hBn hXn, heqpos, heqneg]
      ring

lemma measurable_disagreementIndicator {X Y : Ω → ℝ}
    (hX : Measurable X) (hY : Measurable Y) (d : ℝ) :
    Measurable (disagreementIndicator X Y d) := by
  unfold disagreementIndicator
  exact Measurable.ite (measurableSet_le measurable_const (by fun_prop))
    measurable_const measurable_const

lemma probabilityDisagreement_le_of_calibrated [IsProbabilityMeasure μ]
    {B X Y : Ω → ℝ} {f g : ℝ → ℝ} {a c C D d : ℝ}
    (hB : Measurable B) (hX : Measurable X) (hY : Measurable Y)
    (hf : Measurable f) (hg : Measurable g)
    (hB0 : ∀ ω, 0 ≤ B ω) (hB1 : ∀ ω, B ω ≤ 1)
    (hX0 : ∀ ω, 0 ≤ X ω) (hX1 : ∀ ω, X ω ≤ 1)
    (hY0 : ∀ ω, 0 ≤ Y ω) (hY1 : ∀ ω, Y ω ≤ 1)
    (hcalX : BoundedTestCalibrated μ B X) (hcalY : BoundedTestCalibrated μ B Y)
    (hCf : ∀ x, 0 ≤ x → x ≤ 1 → |x * f x| ≤ C)
    (hCg : ∀ x, 0 ≤ x → x ≤ 1 → |x * g x| ≤ D)
    (hpoint : ∀ᵐ ω ∂μ, disagreementIndicator X Y d ω ≤ dualRHS a c B X Y f g ω) :
    probabilityDisagreement μ X Y d ≤
      a * probabilityPrior μ B + c * (1 - probabilityPrior μ B) := by
  have hIndicator : Integrable (disagreementIndicator X Y d) μ := by
    apply Integrable.of_bound (measurable_disagreementIndicator hX hY d).aestronglyMeasurable 1
    filter_upwards [] with ω
    unfold disagreementIndicator
    split <;> norm_num
  have hBint : Integrable B μ := by
    apply Integrable.of_bound hB.aestronglyMeasurable 1
    filter_upwards [] with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (hB0 ω)]
    exact hB1 ω
  have hcorrX := integrable_calibrationCorrection_of_calibrated
    hB hX hf hB0 hB1 hX0 hX1 hcalX hCf
  have hcorrY := integrable_calibrationCorrection_of_calibrated
    hB hY hg hB0 hB1 hY0 hY1 hcalY hCg
  have hAint : Integrable (fun ω => a * B ω) μ := hBint.const_mul a
  have hCint : Integrable (fun ω => c * (1 - B ω)) μ :=
    ((integrable_const (1 : ℝ)).sub hBint).const_mul c
  have hSum : Integrable (fun ω => a * B ω + c * (1 - B ω)) μ := hAint.add hCint
  have hSumX : Integrable (fun ω =>
      a * B ω + c * (1 - B ω) + calibrationCorrection B X f ω) μ := hSum.add hcorrX.1
  have hRHS : Integrable (dualRHS a c B X Y f g) μ := hSumX.add hcorrY.1
  calc
    probabilityDisagreement μ X Y d ≤ ∫ ω, dualRHS a c B X Y f g ω ∂μ :=
      integral_mono_ae hIndicator hRHS hpoint
    _ = a * probabilityPrior μ B + c * (1 - probabilityPrior μ B) := by
      change (∫ ω, a * B ω + c * (1 - B ω) + calibrationCorrection B X f ω +
        calibrationCorrection B Y g ω ∂μ) = _
      rw [integral_add hSumX hcorrY.1, integral_add hSum hcorrX.1,
        integral_add hAint hCint, integral_const_mul, integral_const_mul,
        integral_sub (integrable_const (1 : ℝ)) hBint, hcorrX.2, hcorrY.2]
      simp [probabilityPrior]

end

end KiwiLean.S0512
