import KiwiLean.R404.TentMeasureTests

/-! Tent tests recover the mass of each open interval compactly
contained in the window, without an atomlessness hypothesis. -/

open Filter MeasureTheory Set Function
open scoped Topology

namespace KiwiLean.R404

noncomputable def tentRamp (c r : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  min 1 ((n : ℝ)*tent c r x)

theorem tentRamp_lip (c r : ℝ) (n : ℕ) : LipschitzWith (n : NNReal) (tentRamp c r n) := by
  have h : LipschitzWith (n : NNReal) (fun x => (n : ℝ)*tent c r x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have e : (n : ℝ)*tent c r x - (n : ℝ)*tent c r y =
        (n : ℝ)*(tent c r x - tent c r y) := by rw [mul_sub]
    rw [Real.dist_eq, e, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), ← Real.dist_eq]
    exact mul_le_mul_of_nonneg_left (by simpa using (tent_lipschitz c r).dist_le_mul x y)
      (Nat.cast_nonneg _)
  have := h.min_const 1
  change LipschitzWith (n : NNReal) (fun x => min 1 ((n : ℝ)*tent c r x))
  simpa only [min_comm] using this

theorem tentRamp_support {c r : ℝ} (n : ℕ) : Function.support (tentRamp c r n) ⊆ Metric.ball c r := by
  intro x hx
  by_contra hn
  rw [Metric.mem_ball, not_lt] at hn
  exact hx (by simp [tentRamp,tent_eq_zero_of_far hn])

theorem tentRamp_compactSupport (c r : ℝ) (n : ℕ) : HasCompactSupport (tentRamp c r n) :=
  (isCompact_closedBall (x := c) (r := r)).of_isClosed_subset isClosed_closure
    (closure_minimal (tentRamp_support n |>.trans Metric.ball_subset_closedBall)
      Metric.isClosed_closedBall)

theorem integral_tentRamp_tendsto (μ : Measure ℝ) [IsFiniteMeasure μ] (c r : ℝ) :
    Tendsto (fun n => ∫ x, tentRamp c r n x ∂μ) atTop (𝓝 (μ.real (Metric.ball c r))) := by
  rw [← integral_indicator_one (μ := μ) Metric.isOpen_ball.measurableSet]
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · intro n
    exact (tentRamp_lip c r n).continuous.aestronglyMeasurable
  · exact integrable_const _
  · intro n
    apply Eventually.of_forall
    intro x
    have nonneg : 0 ≤ tentRamp c r n x :=
      le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (le_max_left ..))
    rw [Real.norm_eq_abs, abs_of_nonneg nonneg]
    exact min_le_left _ _
  · apply Eventually.of_forall
    intro x
    by_cases h : x ∈ Metric.ball c r
    · rw [indicator_of_mem h]
      have hpos : 0 < tent c r x :=
        lt_of_lt_of_le (sub_pos.mpr (Metric.mem_ball.mp h)) (le_max_right ..)
      have huge : Tendsto (fun n : ℕ => (n : ℝ)*tent c r x) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_mul_const hpos
      have ev : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ)*tent c r x := huge.eventually_ge_atTop 1
      apply tendsto_const_nhds.congr'
      filter_upwards [ev] with n hn
      simp [tentRamp,min_eq_left hn]
    · rw [indicator_of_notMem h]
      have far := not_lt.mp (fun h' : dist x c < r => h (Metric.mem_ball.mpr h'))
      have zero : ∀ n : ℕ, tentRamp c r n x = 0 := by
        intro n
        simp [tentRamp,tent_eq_zero_of_far far]
      simpa only [zero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

theorem open_ball_measure_eq_of_local_tents (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {c r δ : ℝ} (hδ : 0 < δ)
    (test : ∀ y ∈ Metric.ball c r, ∀ h, 0 < h → h ≤ δ →
      (∫ x, tent y h x ∂μ) = ∫ x, tent y h x ∂ν) :
    μ (Metric.ball c r) = ν (Metric.ball c r) := by
  have e (n : ℕ) : (∫ x, tentRamp c r n x ∂μ) = ∫ x, tentRamp c r n x ∂ν :=
    lipschitz_integral_eq_of_local_tents μ ν hδ (tentRamp_lip c r n) (tentRamp_compactSupport c r n)
      (fun y hy => test y (tentRamp_support n hy))
  have eq := tendsto_nhds_unique (integral_tentRamp_tendsto μ c r)
    (by simpa only [e] using integral_tentRamp_tendsto ν c r)
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ _) (measure_ne_top ν _)).mp
  exact eq

#print axioms open_ball_measure_eq_of_local_tents

end KiwiLean.R404
