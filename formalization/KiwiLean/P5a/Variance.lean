module

public import KiwiLean.P5a.TentAllocation
public import KiwiLean.P5a.AllocationBounds
public import KiwiLean.P5a.VarianceIntegral
public import KiwiLean.P5a.ErrorMoment

/-! # Variance of the selected, rounded forest split

Failure is tested on the chosen profile alone. On failure all allocated
counts vanish, so the mean squared displacement is exactly D². -/

@[expose] public section

namespace KiwiLean.P5a.Query.Window
open MeasureTheory Finset Real ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k m h a : ℕ} {δ u D C : ℝ} {Z : Grid → Ω → ℕ} (w : Window k m h δ)

include w in
/-- The cutoff on a power-of-two grid aligns every tent breakpoint. -/
theorem tent_grid (hk : ∃ r : ℕ, k = 2 ^ r) : TentGrid k h := by
  obtain ⟨r, rfl⟩ := hk
  apply tentGrid_of_pow_two
  intro j hj
  have hd := w.amplitude
  have hs := w.slope_at hj
  rw [Nat.cast_succ] at hs
  have hδ : δ ≤ 1 := by
    linarith only [hs, mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) j)]
  have hc := w.cut j hj
  have hw := width_pos j
  have h₁ := hc.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (Nat.cast_nonneg _) hδ) hw.le)
  apply (Nat.cast_le (α := ℝ)).mp
  apply le_of_mul_le_mul_right _ hw
  rw [Nat.cast_mul, mul_assoc, width_grid]
  norm_num
  push_cast at h₁
  linarith

omit [MeasurableSpace Ω] in
/-- Pointwise comparison with squared stopped errors on the chosen success set. -/
theorem child_variance_path (Z : Grid → Ω → ℕ) (ha : 1 ≤ a)
    (hD : (m : ℝ) = D * k * a) (hu : u ≤ m) (hg : TentGrid k h) (ω : Ω) :
    let G := {y | w.good u (array Z y)}
    let E := fun i => G.indicator (fun y =>
      (stoppedError (gridRows m Z) (w.curve (array Z y)) u i y) ^ 2)
    (∑ i ∈ range k, ((w.child u (array Z ω) i : ℝ) / a - D) ^ 2) / k ≤
      8 * D ^ 2 * δ ^ 2 * h + 4 / (a : ℝ) ^ 2 + 36 / (a : ℝ) ^ 2 *
        (∑ i ∈ range k, E i ω / ((k : ℝ) - i) ^ 2) / k +
        Gᶜ.indicator (fun _ => D ^ 2) ω := by
  intro G E
  have hk := w.pos
  by_cases hw : ω ∈ G
  · have hh : w.good u (array Z ω) := hw
    have h₁ (i : ℕ) (hi : i ∈ range k) :
        (w.child u (array Z ω) i : ℝ) / a =
          allocatedDensity (w.chosen (array Z ω)) δ a h k i (w.count u (array Z ω) i) := by
      rw [child, ite_eq_left hh, w.reserve_eq hh hu (mem_range.mp hi)]
      rfl
    have h₂ (i : ℕ) : E i ω =
        ((w.count u (array Z ω) i : ℝ) - m * w.curve (array Z ω) i) ^ 2 := by
      unfold E
      rw [Set.indicator_of_mem hw, w.count_eq]
      rfl
    rw [Set.indicator_of_notMem (show ω ∉ Gᶜ from fun h => h hw), add_zero]
    simp_rw [h₂, ← div_pow]
    apply le_trans _ (allocatedDensity_energy (w.chosen (array Z ω))
      (w.count u (array Z ω)) (by positivity) hD hk hg w.amplitude.le w.slope)
    exact le_of_eq (congrArg (· / (k : ℝ)) (sum_congr rfl fun i hi => by rw [h₁ i hi]))
  · have hh : ¬w.good u (array Z ω) := hw
    have he (i : ℕ) : E i ω = 0 := Set.indicator_of_notMem hw _
    have hk' : (k : ℝ) ≠ 0 := by positivity
    rw [Set.indicator_of_mem (show ω ∈ Gᶜ from hw)]
    simp only [child, ite_eq_right hh, Nat.cast_zero, zero_div, zero_sub, neg_sq, sum_const,
      card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ hk', he, mul_zero, add_zero]
    exact le_add_of_nonneg_left (by positivity)

/-- The variance estimate given bounds on the successful endpoint errors. -/
theorem child_variance_of_moments [IsProbabilityMeasure μ] (hm : ∀ p, Measurable (Z p))
    (ha : 1 ≤ a) (hD : (m : ℝ) = D * k * a) (hu : u ≤ m) (hg : TentGrid k h) (hC : 0 ≤ C)
    (he : ∀ i < k,
      let E := {y | w.good u (array Z y)}.indicator (fun y =>
        (stoppedError (gridRows m Z) (w.curve (array Z y)) u i y) ^ 2)
      Integrable E μ ∧ (∫ ω, E ω ∂μ) ≤ C *
        ((k : ℝ) ^ 2 + m * a * ((k : ℝ) - i) * (1 + (scanLength h : ℝ)) +
          (a : ℝ) ^ 2 * (1 + (scanLength h : ℝ)) ^ 2)) :
    Integrable (fun ω => (∑ i ∈ range k, ((w.child u (array Z ω) i : ℝ) / a - D) ^ 2) / k) μ ∧
    (∫ ω, (∑ i ∈ range k, ((w.child u (array Z ω) i : ℝ) / a - D) ^ 2) / k ∂μ) ≤
      8 * D ^ 2 * δ ^ 2 * h + 4 / (a : ℝ) ^ 2 +
      36 * C * ((k : ℝ) ^ 2 + D * (1 + (scanLength h : ℝ)) * (1 + log k) +
        (1 + (scanLength h : ℝ)) ^ 2) + D ^ 2 * μ.real {ω | w.good u (array Z ω)}ᶜ := by
  have hz : Measurable (array Z) := Measurable.of_eval hm
  have hG : MeasurableSet {ω | w.good u (array Z ω)} := hz (w.measurable_good u)
  have hk := w.pos
  have hd : 0 ≤ D := by
    have heq : D = (m : ℝ) / (k * (a : ℝ)) := by
      rw [eq_div_iff (by positivity), hD, mul_assoc]
    rw [heq]
    positivity
  refine integrate_endpoint_bound hk (by exact_mod_cast ha) hD hd (by positivity) hC hG ?_ ?_
    (w.child_variance_path Z ha hD hu hg) he
  · apply Measurable.div_const
    apply Finset.measurable_fun_sum
    intro i _
    exact (measurable_of_countable (fun n : ℕ => ((n : ℝ) / a - D) ^ 2)).comp
      ((w.measurable_child u i).comp hz)
  · intro ω
    exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

/-- Second moment of the actual rounded split on the same independent
array used for the adaptive sign queries. -/
theorem child_variance (hz : iIndepFun Z μ) (hm : ∀ p, Measurable (Z p))
    (hl : ∀ p n, μ.real {ω | Z p ω = n} = generationMass a n)
    (ha : 1 ≤ a) (hD : (m : ℝ) = D * k * a) (hu : u ≤ m) (hg : TentGrid k h) :
    Integrable (fun ω => (∑ i ∈ range k, ((w.child u (array Z ω) i : ℝ) / a - D) ^ 2) / k) μ ∧
    (∫ ω, (∑ i ∈ range k, ((w.child u (array Z ω) i : ℝ) / a - D) ^ 2) / k ∂μ) ≤
      8 * D ^ 2 * δ ^ 2 * h + 4 / (a : ℝ) ^ 2 +
      360000000 * ((k : ℝ) ^ 2 + D * (1 + (scanLength h : ℝ)) * (1 + log k) +
        (1 + (scanLength h : ℝ)) ^ 2) + D ^ 2 * μ.real {ω | w.good u (array Z ω)}ᶜ := by
  have : IsProbabilityMeasure μ := hz.isProbabilityMeasure
  have hZ : Measurable (array Z) := Measurable.of_eval hm
  let σ := fun ω => w.chosen (array Z ω)
  have hσ (ω : Ω) : σ ω ∈ histories h := w.possible _
  have hσm (s : Signs) : MeasurableSet {ω | σ ω = s} := by
    have hr := (w.schedule.plan.measurable_run (scanLength h)).comp hZ
    exact hr (show MeasurableSet {x : History | signs x = s} from Set.to_countable _ |>.measurableSet)
  let G := {ω | w.good u (array Z ω)}
  have hG : MeasurableSet G := hZ (w.measurable_good u)
  have hgood (ω : Ω) (hw : ω ∈ G) (i : ℕ) (hi : i < k) :
      |stoppedError (gridRows m Z) (sampledSurvival (σ ω) δ h k) u i ω| ≤ u := by
    have h₁ := (show w.good u (array Z ω) from hw) i hi
    rw [w.count_eq] at h₁
    exact h₁
  rw [show (360000000 : ℝ) = 36 * 10000000 by norm_num]
  apply w.child_variance_of_moments hm ha hD hu hg (by norm_num)
  exact fun _ hi => chosen_error_moment w (freshRows m hz hm hl) ha hu σ hσ hσm hG hgood hi

end KiwiLean.P5a.Query.Window
