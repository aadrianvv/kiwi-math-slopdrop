module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Variance-sensitive concentration for predictable policies

We prove (4) in the clock argument with an explicit polynomial failure probability.
The exponential tilt uses the true conditional second moments. Grouping these sums
in bins of width equal to the squared increment bound needs at most n+1 bins.
-/

@[expose] public section
open Filter MeasureTheory Real
open scoped ProbabilityTheory

namespace KiwiLean.P5a

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ m} {Z : ℕ → Ω → ℝ} {b a : ℝ} {n : ℕ}

/-- Martingale differences at observations 1 through n, indexed by the preceding time.
The filtration may contain extra information available to a predictable policy. -/
structure BoundedDifferences (μ : Measure Ω) (ℱ : Filtration ℕ m)
    (Z : ℕ → Ω → ℝ) (n : ℕ) (b : ℝ) : Prop where
  adapted : ∀ t < n, Measurable[ℱ (t+1)] (Z t)
  bounded : ∀ t < n, ∀ᵐ ω ∂μ, |Z t ω| ≤ b
  centered : ∀ t < n, μ[Z t | ℱ t] =ᵐ[μ] 0

/-- Predictable variance of the sum, using conditional centering. -/
noncomputable def predictableVariance (μ : Measure Ω) (ℱ : Filtration ℕ m)
    (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ t ∈ Finset.range n, μ[(fun x => Z t x ^ 2) | ℱ t] ω

namespace BoundedDifferences

variable (h : BoundedDifferences μ ℱ Z n b)

include h in
private theorem moment {t : ℕ} (ht : t < n) :
    Integrable (Z t) μ ∧ Integrable (fun ω => Z t ω ^ 2) μ ∧
    (∀ᵐ ω ∂μ, 0 ≤ μ[(fun x => Z t x ^ 2) | ℱ t] ω ∧
      μ[(fun x => Z t x ^ 2) | ℱ t] ω ≤ b ^ 2) := by
  have hm := (h.adapted t ht).mono (ℱ.le _) le_rfl
  have hb : (fun x => Z t x ^ 2) ≤ᵐ[μ] fun _ => b ^ 2 := by
    filter_upwards [h.bounded t ht] with ω hω
    exact sq_le_sq.mpr (hω.trans (le_abs_self _))
  have hi : Integrable (fun x => Z t x ^ 2) μ := by
    refine Integrable.of_bound ((hm.pow_const 2).aestronglyMeasurable) (b ^ 2) ?_
    filter_upwards [hb] with ω hω
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Z t ω))] using hω
  refine ⟨Integrable.of_bound hm.aestronglyMeasurable b ?_, hi, ?_⟩
  · simpa only [Real.norm_eq_abs] using h.bounded t ht
  · have hu := condExp_mono (m := ℱ t) hi (integrable_const _) hb
    rw [condExp_const (ℱ.le _)] at hu
    exact (condExp_nonneg (m := ℱ t) (μ := μ) (f := fun x => Z t x ^ 2)
      (ae_of_all _ fun x => sq_nonneg _)).and hu

include h in
private theorem exp_step {t : ℕ} (ht : t < n) (ha : |a| * b ≤ 1) :
    Integrable (fun ω => exp (a * Z t ω)) μ ∧
    (∀ᵐ ω ∂μ, μ[(fun x => exp (a * Z t x)) | ℱ t] ω ≤
      exp (a ^ 2 * μ[(fun x => Z t x ^ 2) | ℱ t] ω)) := by
  have hm := (h.adapted t ht).mono (ℱ.le _) le_rfl
  have hab : ∀ᵐ ω ∂μ, |a * Z t ω| ≤ 1 := by
    filter_upwards [h.bounded t ht] with ω hω
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hω (abs_nonneg _)).trans ha
  have hi : Integrable (fun ω => exp (a * Z t ω)) μ := by
    refine Integrable.of_bound ((measurable_const.mul hm).exp.aestronglyMeasurable) (exp 1) ?_
    filter_upwards [hab] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr ((le_abs_self _).trans hω)
  refine ⟨hi, ?_⟩
  obtain ⟨hz, hz2, -⟩ := h.moment ht
  have h₀ := integrable_const (μ := μ) (1 : ℝ)
  have h₁ := hz.smul a
  have h₂ := hz2.smul (a ^ 2)
  have hle := condExp_mono (m := ℱ t) hi ((h₀.add h₁).add h₂) (by
    filter_upwards [hab] with ω hω
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [(abs_le.mp (abs_exp_sub_one_sub_id_le hω)).2])
  have hlin := condExp_add h₀ h₁ (ℱ t)
  rw [condExp_const (ℱ.le _)] at hlin
  filter_upwards [hle, condExp_add (h₀.add h₁) h₂ (ℱ t), hlin,
    condExp_smul (μ := μ) a (Z t) (ℱ t),
    condExp_smul (μ := μ) (a ^ 2) (fun x => Z t x ^ 2) (ℱ t),
    h.centered t ht] with ω hω hc hl hs hs₂ hc₀
  apply hω.trans
  rw [hc, Pi.add_apply, hl, Pi.add_apply, hs, hs₂, Pi.smul_apply, Pi.smul_apply,
    hc₀, Pi.zero_apply, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, add_comm]
  exact add_one_le_exp _

include h in
theorem variance_bounds :
    ∀ᵐ ω ∂μ, 0 ≤ predictableVariance μ ℱ Z n ω ∧
      predictableVariance μ ℱ Z n ω ≤ n * b ^ 2 := by
  have hsteps : ∀ᵐ ω ∂μ, ∀ t ∈ Finset.range n, 0 ≤ μ[(fun x => Z t x ^ 2) | ℱ t] ω ∧
      μ[(fun x => Z t x ^ 2) | ℱ t] ω ≤ b ^ 2 :=
    (eventually_all_finset _).mpr fun t ht => (h.moment (Finset.mem_range.mp ht)).2.2
  filter_upwards [hsteps] with ω hω
  refine ⟨Finset.sum_nonneg fun t ht => (hω t ht).1, ?_⟩
  simpa only [predictableVariance, Finset.card_range, nsmul_eq_mul] using
    Finset.sum_le_card_nsmul (Finset.range n)
      (fun t => μ[(fun x => Z t x ^ 2) | ℱ t] ω) (b ^ 2) (fun t ht => (hω t ht).2)

include h in
/-- The compensated exponential has expectation at most one for either sign of a. -/
theorem exponential (ha : |a| * b ≤ 1) :
    Integrable (fun ω => exp (a * (∑ t ∈ Finset.range n, Z t ω) -
      a ^ 2 * predictableVariance μ ℱ Z n ω)) μ ∧
    (∫ ω, exp (a * (∑ t ∈ Finset.range n, Z t ω) -
      a ^ 2 * predictableVariance μ ℱ Z n ω) ∂μ) ≤ 1 := by
  induction n with
  | zero => simp [predictableVariance]
  | succ n ih =>
    have h' : BoundedDifferences μ ℱ Z n b :=
      ⟨fun t ht => h.adapted t (Nat.lt_succ_of_lt ht),
       fun t ht => h.bounded t (Nat.lt_succ_of_lt ht),
       fun t ht => h.centered t (Nat.lt_succ_of_lt ht)⟩
    let Y := fun ω => exp (a * (∑ t ∈ Finset.range n, Z t ω) -
      a ^ 2 * predictableVariance μ ℱ Z n ω)
    obtain ⟨hi, hle⟩ : Integrable Y μ ∧ (∫ ω, Y ω ∂μ) ≤ 1 := ih h'
    let v := μ[(fun x => Z n x ^ 2) | ℱ n]
    let W := fun ω => Y ω / exp (a ^ 2 * v ω)
    let g := fun ω => exp (a * Z n ω)
    have hmY : Measurable[ℱ n] Y := by
      have hsum : Measurable[ℱ n] (fun ω => ∑ t ∈ Finset.range n, Z t ω) := by
        refine Finset.measurable_fun_sum _ fun i hi => ?_
        exact (h'.adapted i (Finset.mem_range.mp hi)).mono
          (ℱ.mono (Finset.mem_range.mp hi)) le_rfl
      have hv : Measurable[ℱ n] (predictableVariance μ ℱ Z n) := by
        unfold predictableVariance
        refine Finset.measurable_fun_sum _ fun i hi => ?_
        exact stronglyMeasurable_condExp.measurable.mono
          (ℱ.mono (Finset.mem_range.mp hi).le) le_rfl
      exact ((measurable_const.mul hsum).sub (measurable_const.mul hv)).exp
    have hmv : Measurable[ℱ n] v := stronglyMeasurable_condExp.measurable
    have hmW : Measurable[ℱ n] W := hmY.div (measurable_const.mul hmv).exp
    have hW : Integrable W μ := by
      refine hi.mono' (hmW.mono (ℱ.le n) le_rfl).aestronglyMeasurable ?_
      filter_upwards [(h.moment (Nat.lt_succ_self n)).2.2] with ω hv
      have hv₀ : 0 ≤ v ω := hv.1
      have hY₀ : 0 ≤ Y ω := (exp_pos _).le
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hY₀ (exp_pos _).le)]
      exact div_le_self hY₀ (one_le_exp (mul_nonneg (sq_nonneg _) hv₀))
    obtain ⟨hg, hmg⟩ := h.exp_step (Nat.lt_succ_self n) ha
    have hprod : Integrable (W * g) μ := by
      refine hW.mul_bdd hg.aestronglyMeasurable (c := exp 1) ?_
      filter_upwards [h.bounded n (Nat.lt_succ_self n)] with ω hω
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      apply exp_le_exp.mpr
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hω (abs_nonneg _)).trans ha
    have heq : (fun ω => exp (a * (∑ t ∈ Finset.range (n+1), Z t ω) -
        a ^ 2 * predictableVariance μ ℱ Z (n+1) ω)) = W * g := by
      funext ω
      simp only [Pi.mul_apply, W, g, Y, v, predictableVariance, Finset.sum_range_succ,
        ← exp_sub, ← exp_add]
      ring_nf
    rw [heq]
    refine ⟨hprod, le_trans ?_ hle⟩
    rw [← integral_condExp (ℱ.le n) (f := W * g)]
    refine integral_mono_ae integrable_condExp hi ?_
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hmW.stronglyMeasurable hprod hg,
        hmg] with ω he hm
    rw [he, Pi.mul_apply]
    have hY₀ : 0 ≤ Y ω := (exp_pos _).le
    exact (mul_le_mul_of_nonneg_left hm (div_nonneg hY₀ (exp_pos _).le)).trans_eq
      (div_mul_cancel₀ _ (exp_pos _).ne')

include h in
/-- Exponential Markov inequality for the compensated sum. -/
theorem exponential_tail (ha : |a| * b ≤ 1) (u : ℝ) :
    μ.real {ω | u ≤ a * (∑ t ∈ Finset.range n, Z t ω) -
      a ^ 2 * predictableVariance μ ℱ Z n ω} ≤ exp (-u) := by
  obtain ⟨hi, hle⟩ := h.exponential ha
  have hm := (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ fun _ => (exp_pos _).le) hi (exp u)).trans hle
  simp only [exp_le_exp] at hm
  rw [exp_neg, ← one_div, le_div_iff₀' (exp_pos _)]
  exact hm

include h in
/-- Two-sided bound with any deterministic variance ceiling v. -/
theorem bernstein_tail (hb : 0 < b) {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v) :
    μ.real {ω | predictableVariance μ ℱ Z n ω ≤ v ∧
      2 * (√(v * u) + b * u) ≤ |∑ t ∈ Finset.range n, Z t ω|} ≤
    2 * exp (-u) := by
  let d := √(v * u) + b * u
  have hd : 0 < d := by unfold d; positivity
  let c := u / d
  have hc : 0 < c := div_pos hu hd
  have hc₁ : |c| * b ≤ 1 := by
    rw [abs_of_pos hc, show c = u / d from rfl, div_mul_eq_mul_div, div_le_iff₀ hd, one_mul]
    unfold d
    linarith [Real.sqrt_nonneg (v * u)]
  have hc₂ : c ^ 2 * v ≤ u := by
    have hsq : v * u ≤ d ^ 2 := by
      calc
        _ = √(v * u) ^ 2 := (sq_sqrt (by positivity)).symm
        _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right (by positivity)) _
    unfold c
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hsq hu.le]
  have hneg : |-c| * b ≤ 1 := by rwa [abs_neg]
  have hunion := (measureReal_union_le (μ := μ) _ _).trans
    (add_le_add (h.exponential_tail hc₁ u) (h.exponential_tail hneg u))
  rw [two_mul (exp (-u))]
  refine le_trans (measureReal_mono ?_ (measure_ne_top μ _)) hunion
  intro ω hω
  obtain ⟨hV, hM⟩ := hω
  have hV' := (mul_le_mul_of_nonneg_left hV (sq_nonneg c)).trans hc₂
  have hcd : c * d = u := div_mul_cancel₀ _ hd.ne'
  change 2 * d ≤ |_| at hM
  rcases le_abs.mp hM with hpos | hneg
  · left
    simp only [Set.mem_ofPred_eq]
    linarith only [hcd, hV', mul_le_mul_of_nonneg_left hpos hc.le]
  · right
    simp only [Set.mem_ofPred_eq, neg_sq]
    linarith only [hcd, hV', mul_le_mul_of_nonneg_left hneg hc.le]

private theorem variance_bin {u v : ℝ} (hb : 0 < b) (hu : 1 ≤ u)
    (hv : 0 ≤ v) (hvn : v ≤ n * b ^ 2) :
    ∃ i ∈ Finset.range (n+1), v ≤ (i+1 : ℝ) * b ^ 2 ∧
      √((i+1 : ℝ) * b ^ 2 * u) ≤ √(v * u) + b * u := by
  let i := ⌊v / b ^ 2⌋₊
  have hb₂ : 0 < b ^ 2 := by positivity
  have hu' : 0 < u := lt_of_lt_of_le zero_lt_one hu
  have hi : i ≤ n := by
    simpa only [Nat.floor_natCast] using Nat.floor_mono ((div_le_iff₀ hb₂).mpr hvn)
  have hlo : i * b ^ 2 ≤ v := (le_div_iff₀ hb₂).mp (Nat.floor_le (by positivity))
  have hhi : v ≤ (i+1 : ℝ) * b ^ 2 :=
    ((div_lt_iff₀ hb₂).mp (Nat.lt_floor_add_one _)).le
  refine ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), hhi, ?_⟩
  refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h₁ : b ^ 2 * u ≤ b ^ 2 * u ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) hb₂.le
  have h₂ : 0 ≤ √(v * u) * b * u := by positivity
  nlinarith only [Real.sq_sqrt (mul_nonneg hv hu'.le), h₁, h₂,
    mul_le_mul_of_nonneg_right hlo hu'.le]

include h in
/-- Peel the predictable variance into n+1 bins of width b². This yields an observable
threshold and the logarithmic price of the peeling is only log(n+1). -/
theorem variance_tail (hb : 0 < b) {u : ℝ} (hu : 1 ≤ u) :
    μ.real {ω | 2 * √(predictableVariance μ ℱ Z n ω * u) + 4 * b * u ≤
      |∑ t ∈ Finset.range n, Z t ω|} ≤ (n+1 : ℝ) * (2 * exp (-u)) := by
  let E := fun i : ℕ => {ω | predictableVariance μ ℱ Z n ω ≤ (i+1 : ℝ) * b ^ 2 ∧
    2 * (√((i+1 : ℝ) * b ^ 2 * u) + b * u) ≤ |∑ t ∈ Finset.range n, Z t ω|}
  have hE : ∀ i, μ.real (E i) ≤ 2 * exp (-u) :=
    fun _ => h.bernstein_tail hb (zero_lt_one.trans_le hu) (by positivity)
  have hsum := (measureReal_biUnion_finset_le (μ := μ) (Finset.range (n+1)) E).trans
    (Finset.sum_le_card_nsmul _ _ _ (fun i _ => hE i))
  rw [Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hsum
  refine le_trans ?_ hsum
  apply ENNReal.toReal_mono (measure_ne_top μ _)
  apply measure_mono_ae
  filter_upwards [h.variance_bounds] with ω hω
  intro hM
  obtain ⟨i, hi, hv, hs⟩ := variance_bin hb hu hω.1 hω.2
  refine Set.mem_iUnion₂.mpr ⟨i, hi, hv, ?_⟩
  exact le_trans (by linarith only [hs]) hM


variable {Y W : ℕ → Ω → ℝ} {c : ℝ}

include h in
/-- A predictable weight preserves conditional centering. -/
theorem weight (hw : ∀ t < n, Measurable[ℱ t] (W t))
    (hc : ∀ t < n, ∀ᵐ ω ∂μ, |W t ω| ≤ c) :
    BoundedDifferences μ ℱ (fun t => W t * Z t) n (c * b) where
  adapted t ht := ((hw t ht).mono (ℱ.mono (Nat.le_succ _)) le_rfl).mul (h.adapted t ht)
  bounded t ht := by
    filter_upwards [hc t ht, h.bounded t ht] with ω hω hz
    rw [Pi.mul_apply, abs_mul]
    exact mul_le_mul hω hz (abs_nonneg _) ((abs_nonneg _).trans hω)
  centered t ht := by
    have hi := (h.moment ht).1
    have hprod : Integrable (W t * Z t) μ := by
      refine hi.bdd_mul ((hw t ht).mono (ℱ.le t) le_rfl).aestronglyMeasurable (c := c) ?_
      simpa only [Real.norm_eq_abs] using hc t ht
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (hw t ht).stronglyMeasurable
      hprod hi, h.centered t ht] with ω he h₀
    rw [he, Pi.mul_apply, h₀, Pi.zero_apply, mul_zero]

include h in
/-- Exact conditional second moments for predictable weights, including skipped times. -/
theorem weight_variance (hw : ∀ t < n, Measurable[ℱ t] (W t))
    (hc : ∀ t < n, ∀ᵐ ω ∂μ, |W t ω| ≤ c) :
    ∀ᵐ ω ∂μ, predictableVariance μ ℱ (fun t => W t * Z t) n ω =
      ∑ t ∈ Finset.range n, W t ω ^ 2 * μ[(fun x => Z t x ^ 2) | ℱ t] ω := by
  have hwz := h.weight hw hc
  have hsteps : ∀ᵐ ω ∂μ, ∀ t ∈ Finset.range n,
      μ[(fun x => (W t * Z t) x ^ 2) | ℱ t] ω =
        W t ω ^ 2 * μ[(fun x => Z t x ^ 2) | ℱ t] ω := by
    refine (eventually_all_finset _).mpr fun t ht => ?_
    have ht' := Finset.mem_range.mp ht
    have hi := (hwz.moment ht').2.1
    simp only [Pi.mul_apply, mul_pow] at hi ⊢
    exact condExp_mul_of_stronglyMeasurable_left ((hw t ht').pow_const 2).stronglyMeasurable
      hi (h.moment ht').2.1
  filter_upwards [hsteps] with ω hω
  exact Finset.sum_congr rfl hω

include h in
/-- Compare two predictable policies driven by the same noise. -/
theorem sub (hy : BoundedDifferences μ ℱ Y n c) :
    BoundedDifferences μ ℱ (fun t => Z t - Y t) n (b + c) where
  adapted t ht := (h.adapted t ht).sub (hy.adapted t ht)
  bounded t ht := by
    filter_upwards [h.bounded t ht, hy.bounded t ht] with ω hz hω
    exact (abs_sub _ _).trans (add_le_add hz hω)
  centered t ht := by
    filter_upwards [condExp_sub (h.moment ht).1 (hy.moment ht).1 (ℱ t),
      h.centered t ht, hy.centered t ht] with ω he hz hω
    rw [he, Pi.sub_apply, hz, hω, sub_self, Pi.zero_apply]

include h in
/-- The sum of conditional second moments controls a difference without independence. -/
theorem sub_variance (hy : BoundedDifferences μ ℱ Y n c) :
    ∀ᵐ ω ∂μ, predictableVariance μ ℱ (fun t => Z t - Y t) n ω ≤
      2 * (predictableVariance μ ℱ Z n ω + predictableVariance μ ℱ Y n ω) := by
  have hsteps : ∀ᵐ ω ∂μ, ∀ t ∈ Finset.range n,
      μ[(fun x => (Z t - Y t) x ^ 2) | ℱ t] ω ≤
        2 * (μ[(fun x => Z t x ^ 2) | ℱ t] ω +
          μ[(fun x => Y t x ^ 2) | ℱ t] ω) := by
    refine (eventually_all_finset _).mpr fun t ht => ?_
    have ht' := Finset.mem_range.mp ht
    have hz := (h.moment ht').2.1
    have hY := (hy.moment ht').2.1
    have hle := condExp_mono (m := ℱ t) ((h.sub hy).moment ht').2.1
      ((hz.add hY).smul (2 : ℝ)) (ae_of_all μ fun ω => by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
        nlinarith [sq_nonneg (Z t ω + Y t ω)])
    filter_upwards [hle, condExp_smul (μ := μ) (2 : ℝ)
      ((fun x => Z t x ^ 2) + fun x => Y t x ^ 2) (ℱ t),
      condExp_add hz hY (ℱ t)] with ω hω hs ha
    rw [hs, Pi.smul_apply, ha, Pi.add_apply, smul_eq_mul] at hω
    exact hω
  filter_upwards [hsteps] with ω hω
  unfold predictableVariance
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum hω

end BoundedDifferences

variable {ι : Type*}

/-- Union bound over policies. Each policy may have its own increment bound and
complexity parameter. The family may be searched after seeing all observations. -/
theorem simultaneous_bernstein (s : Finset ι) (D : ι → ℕ → Ω → ℝ)
    (B U : ι → ℝ) (h : ∀ i ∈ s, BoundedDifferences μ ℱ (D i) n (B i))
    (hb : ∀ i ∈ s, 0 < B i) (hu : ∀ i ∈ s, 1 ≤ U i) :
    μ.real {ω | ∃ i ∈ s, 2 * √(predictableVariance μ ℱ (D i) n ω * U i) +
      4 * B i * U i ≤ |∑ t ∈ Finset.range n, D i t ω|} ≤
    ∑ i ∈ s, (n+1 : ℝ) * (2 * exp (-U i)) := by
  let E := fun i => {ω | 2 * √(predictableVariance μ ℱ (D i) n ω * U i) +
      4 * B i * U i ≤ |∑ t ∈ Finset.range n, D i t ω|}
  have hE := (measureReal_biUnion_finset_le (μ := μ) s E).trans
    (Finset.sum_le_sum fun i hi => (h i hi).variance_tail (hb i hi) (hu i hi))
  refine le_trans (measureReal_mono ?_ (measure_ne_top μ _)) hE
  rintro ω ⟨i, hi, hω⟩
  exact Set.mem_iUnion₂.mpr ⟨i, hi, hω⟩

/-- Explicit choice of U for the polynomial failure probability in clock.md (4). -/
noncomputable def bernsteinBudget (N n k : ℕ) : ℝ :=
  log (2 * (N : ℝ)) + ((k : ℝ) + 2) * log n

theorem bernsteinBudget_ge_one {N : ℕ} (hN : 0 < N) (hn : 2 ≤ n) (k : ℕ) :
    1 ≤ bernsteinBudget N n k := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 ≤ log (2 * (N : ℝ)) := log_nonneg (by linarith)
  have hln : 1 / 2 ≤ log (n : ℝ) := by
    have h₂ := log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by positivity)
    rw [log_inv] at h₂
    linarith [Real.log_le_log (by norm_num) hn']
  unfold bernsteinBudget
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (le_trans (by norm_num) hln)]

/-- The simultaneous inequality (4), with failure at most 1/n^k. In particular k = 12
costs log(2N) + 14 log n. Only a positive bound on each difference is needed. -/
theorem simultaneous_bernstein_polynomial (s : Finset ι) (hs : s.Nonempty)
    (hn : 2 ≤ n) (k : ℕ) (D : ι → ℕ → Ω → ℝ) (B : ι → ℝ)
    (h : ∀ i ∈ s, BoundedDifferences μ ℱ (D i) n (B i)) (hb : ∀ i ∈ s, 0 < B i) :
    let u := bernsteinBudget s.card n k
    μ.real {ω | ∃ i ∈ s, 2 * √(predictableVariance μ ℱ (D i) n ω * u) +
      4 * B i * u ≤ |∑ t ∈ Finset.range n, D i t ω|} ≤ 1 / (n : ℝ) ^ k := by
  intro u
  have hN := Finset.card_pos.mpr hs
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  have hU : 1 ≤ u := bernsteinBudget_ge_one hN hn k
  refine (simultaneous_bernstein s D B (fun _ => u) h hb (fun _ _ => hU)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, exp_neg]
  have hrewrite : exp u = (2 * (s.card : ℝ)) * ((n : ℝ)^k * n^2) := by
    unfold u bernsteinBudget
    rw [exp_add, exp_log (by positivity), add_mul, exp_add, exp_nat_mul,
        two_mul (log (n : ℝ)), exp_add, exp_log hn₀, sq]
  rw [hrewrite]
  have hn₂ : (n : ℝ) + 1 ≤ (n : ℝ)^2 := by nlinarith
  field_simp
  exact hn₂

end KiwiLean.P5a
