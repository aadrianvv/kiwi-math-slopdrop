module

public import KiwiLean.P5a.Variance
public import KiwiLean.P5a.Regime
public import KiwiLean.P5a.Balance

/-! # Second moment at the chosen density scale -/

@[expose] public section
namespace KiwiLean.P5a.Query.Regime
open MeasureTheory ProbabilityTheory Finset Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z : Grid → Ω → ℕ}
    {k m h a : ℕ} {δ D ε : ℝ} (w : Regime D k m a h δ)

/-- The probability charged in the variance bound concerns only the
selected profile. A simultaneous estimate is used to bound it from above. -/
theorem chosen_failure_le (hz : iIndepFun Z μ) (hm : ∀ p, Measurable (Z p))
    (hl : ∀ p n, μ.real {ω | Z p ω = n} = generationMass a n) :
    μ.real {ω | w.window.good (threshold k m) (array Z ω)}ᶜ ≤ 1 / D ^ 20 := by
  have : IsProbabilityMeasure μ := hz.isProbabilityMeasure
  apply le_trans _ (w.failure hz hm hl)
  refine measureReal_mono (Set.compl_subset_compl.mpr ?_) (measure_ne_top μ _)
  intro ω hω i hi
  rw [w.window.count_eq]
  exact w.window.chosen_error hω hi

theorem variance_bound (hz : iIndepFun Z μ) (hm : ∀ p, Measurable (Z p))
    (hl : ∀ p n, μ.real {ω | Z p ω = n} = generationMass a n) :
    let T := 1 + (scanLength h : ℝ)
    (∫ ω, (∑ i ∈ range k, ((w.window.child (threshold k m) (array Z ω) i : ℝ) / a - D) ^ 2)
      / k ∂μ) ≤ 8 * D ^ 2 * δ ^ 2 * h +
      360000000 * (1 + (k : ℝ) ^ 2 + D * T * (1 + log k) + T ^ 2 + (D ^ 18)⁻¹) := by
  intro T
  have ha : 1 ≤ (a : ℝ) := by exact_mod_cast w.child
  have hk := w.window.pos
  have hd : 0 < D := by
    have heq : D = (m : ℝ) / (k * (a : ℝ)) := by
      rw [eq_div_iff (by positivity), w.density, mul_assoc]
    have hm' := hk.trans_le w.window.roots
    rw [heq]
    positivity
  have h₁ := (w.window.child_variance hz hm hl w.child w.density w.high w.grid).2
  have h₂ := mul_le_mul_of_nonneg_left (w.chosen_failure_le hz hm hl) (sq_nonneg D)
  rw [show D ^ 2 * (1 / D ^ 20) = (D ^ 18)⁻¹ by field_simp] at h₂
  have h₃ := div_le_self (show (0 : ℝ) ≤ 4 by norm_num) (one_le_pow₀ ha (n := 2))
  unfold T
  linarith only [h₁, h₂, h₃, show 0 ≤ (D ^ 18)⁻¹ by positivity]

/-- The squared displacement estimate at the scale used in the split drift. -/
theorem child_variance (hz : iIndepFun Z μ) (hm : ∀ p, Measurable (Z p))
    (hl : ∀ p n, μ.real {ω | Z p ω = n} = generationMass a n)
    (hε : 0 < ε) (hD : balanceThreshold 360000000 ε ≤ D)
    (hk : D ^ (2 / 5 : ℝ) ≤ k) (hk' : (k : ℝ) < 2 * D ^ (2 / 5 : ℝ))
    (hδ : δ = ε * D ^ (-1 / 3 : ℝ)) :
    (∫ ω, (∑ i ∈ range k, ((w.window.child (threshold k m) (array Z ω) i : ℝ) / a - D) ^ 2)
      / k ∂μ) ≤ 9 * ε ^ 2 * D ^ (4 / 3 : ℝ) * h := by
  exact split_variance_balance hε hD hk hk' hδ (by exact_mod_cast w.count)
    (by positivity) (add_le_add_right w.scan _) (w.variance_bound hz hm hl)

end KiwiLean.P5a.Query.Regime
