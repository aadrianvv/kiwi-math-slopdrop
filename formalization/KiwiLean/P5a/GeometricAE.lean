module
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Tactic.Linarith

/-!
# Geometric tails give almost-sure bounds at dyadic times

Taking the tail parameter to be the ceiling of six times the logarithm of
the dyadic index gives summable failure probabilities. This argument uses
only the first Borel–Cantelli lemma, with no independence across times.
-/

@[expose] public section

namespace KiwiLean.P5a

open Filter MeasureTheory Real

private theorem log_parameter_valid {m : ℕ} (hm : 5 ≤ m) :
    1 ≤ ⌈6 * log (m : ℝ)⌉₊ ∧ ⌈6 * log (m : ℝ)⌉₊ ≤ 2 ^ m := by
  have hpow : 6 * m ≤ 2 ^ m := by
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih => rw [pow_succ]; omega
  have hm' : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  refine ⟨Nat.ceil_pos.mpr (mul_pos (by norm_num) (log_pos hm')), ?_⟩
  apply le_trans _ hpow
  rw [Nat.ceil_le, Nat.cast_mul, Nat.cast_ofNat]
  linarith [log_le_sub_one_of_pos (zero_lt_one.trans hm')]

private theorem geometric_log_le {m : ℕ} (hm : 5 ≤ m) :
    (1 / 2 : ℝ) ^ ⌈6 * log (m : ℝ)⌉₊ ≤ 1 / (m : ℝ) ^ 2 := by
  have hm' : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hlog := log_pos hm'
  have hhalf := log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow, one_div ((m : ℝ) ^ 2), log_inv, log_pow, Nat.cast_ofNat]
  linarith [mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg (α := ℝ) ⌈6 * log (m : ℝ)⌉₊),
    Nat.le_ceil (6 * log (m : ℝ))]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem ae_eventually_avoid_geometric (s : ℕ → Set Ω)
    (h : ∀ m : ℕ, 5 ≤ m → μ.real (s m) ≤ (1 / 2 : ℝ) ^ ⌈6 * log (m : ℝ)⌉₊) :
    ∀ᵐ ω ∂μ, ∀ᶠ m in atTop, ω ∉ s m := by
  have hs : Summable (fun m => μ.real (s m)) := by
    apply (summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).of_norm_bounded_eventually
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop 5] with m hm
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact (h m hm).trans (geometric_log_le hm)
  have ht := ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hs
  simp only [ofReal_measureReal (measure_ne_top μ _)] at ht
  apply ae_eventually_notMem
  rw [← ht]
  exact ENNReal.ofReal_ne_top

/-- If the upper and lower tails relative to `M` are geometrically small
at dyadic index `m`, then eventually the ratios in both directions are
bounded almost surely by explicit multiples of `⌈6 log m⌉`. -/
theorem ae_dyadic_geometric (L : ℕ → Ω → ℝ) (M : ℕ → ℝ)
    (hu : ∀ m j : ℕ, 1 ≤ j →
      μ.real {ω | L m ω > 3 * (j : ℝ) * M m} ≤ (1 / 2 : ℝ) ^ j)
    (hl : ∀ m j : ℕ, 1 ≤ j → j ≤ 2 ^ m →
      μ.real {ω | M m > 8 * (j : ℝ) * L m ω} ≤ (1 / 2 : ℝ) ^ j) :
    ∀ᵐ ω ∂μ, ∀ᶠ m : ℕ in atTop,
      M m ≤ 8 * (⌈6 * log (m : ℝ)⌉₊ : ℝ) * L m ω ∧
      L m ω ≤ 3 * (⌈6 * log (m : ℝ)⌉₊ : ℝ) * M m := by
  let j (m : ℕ) := ⌈6 * log (m : ℝ)⌉₊
  have hU := ae_eventually_avoid_geometric (μ := μ)
    (fun m => {ω | L m ω > 3 * (j m : ℝ) * M m})
    (fun m hm => hu m _ (log_parameter_valid hm).1)
  have hL := ae_eventually_avoid_geometric (μ := μ)
    (fun m => {ω | M m > 8 * (j m : ℝ) * L m ω})
    (fun m hm => hl m _ (log_parameter_valid hm).1 (log_parameter_valid hm).2)
  filter_upwards [hL, hU] with ω hlow hupp
  filter_upwards [hlow, hupp] with m hm₁ hm₂
  exact ⟨le_of_not_gt hm₁, le_of_not_gt hm₂⟩

end KiwiLean.P5a
