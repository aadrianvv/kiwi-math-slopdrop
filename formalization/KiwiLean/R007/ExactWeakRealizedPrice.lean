import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! Compact-uniform convergence for varying prices on changing probability
spaces. The finite measures only have to converge after observing the marks.
The cutoffs here are continuous functions of the marks alone. -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

theorem finite_square_weak {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [Nonempty E]
    {μ : ℕ → FiniteMeasure E} {ν : FiniteMeasure E} (hn : ν ≠ 0)
    (h : Tendsto μ atTop (𝓝 ν)) :
    Tendsto (fun n => (μ n).prod (μ n)) atTop (𝓝 (ν.prod ν)) := by
  have eq (m : FiniteMeasure E) :
      m.prod m = m.mass • m.mass • (m.normalize.prod m.normalize).toFiniteMeasure := by
    have H := m.self_eq_mass_smul_normalize
    calc
      m.prod m = (m.mass • m.normalize.toFiniteMeasure).prod (m.mass • m.normalize.toFiniteMeasure) :=
        congrArg (fun u : FiniteMeasure E => u.prod u) H
      _ = _ := by
        apply Subtype.ext
        simp only [FiniteMeasure.val_eq_toMeasure, FiniteMeasure.toMeasure_prod,
          FiniteMeasure.toMeasure_smul, Measure.prod_smul_left, Measure.prod_smul_right]
        rfl
  have H := FiniteMeasure.tendsto_normalize_of_tendsto h hn
  have T := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (H.prodMk_nhds H)
  simp_rw [eq]
  exact h.mass.smul (h.mass.smul (ProbabilityMeasure.toFiniteMeasure_continuous.continuousAt.tendsto.comp T))

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
  [MeasurableSpace E] [BorelSpace E]

private def tailTest (B : ℝ) (bp : 0 ≤ B) (j : ℕ) : E →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z : E => B * min 1 ((1 + ‖z‖) / ((j : ℝ) + 1))) (by fun_prop) B
    (by
      intro z
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right bp (min_le_left _ _))

omit [ProperSpace E] in
private theorem tailTest_vanish (ν : FiniteMeasure E) (B : ℝ) (bp : 0 ≤ B) :
    Tendsto (fun j => ∫ z, tailTest B bp j z ∂ν.toMeasure) atTop (𝓝 0) := by
  have H : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have point (z : E) : Tendsto (fun j => tailTest B bp j z) atTop (𝓝 0) := by
    have L : Tendsto (fun j : ℕ => (1 + ‖z‖) / ((j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop H
    change Tendsto (fun j : ℕ => B * min 1 ((1 + ‖z‖) / ((j : ℝ) + 1))) atTop (𝓝 0)
    simpa only [min_eq_right zero_le_one, mul_zero] using
      ((tendsto_const_nhds (x := (1 : ℝ))).min L).const_mul B
  have bd (j : ℕ) (z : E) : ‖tailTest B bp j z‖ ≤ B := by
    change ‖B * min 1 ((1 + ‖z‖) / ((j : ℝ) + 1))‖ ≤ B
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right bp (min_le_left _ _)
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (fun _ : E => B)
    (fun j => (tailTest B bp j).continuous.aestronglyMeasurable)
    (integrable_const (μ := ν.toMeasure) B) (fun j => ae_of_all _ (bd j)) (ae_of_all _ point)

theorem weak_realized_price {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, FiniteMeasure (Ω n)) (X : ∀ n, Ω n → E)
    (xm : ∀ n, Measurable (X n)) (ν : FiniteMeasure E)
    (weak : Tendsto (fun n => (μ n).map (X n))
      atTop (𝓝 ν)) (F : ∀ n, Ω n → ℝ) (fm : ∀ n, Measurable (F n)) (g : E →ᵇ ℝ)
    {B : ℝ} (bp : 0 < B)
    (bound : ∀ᶠ n in atTop, ∀ w, |F n w - g (X n w)| ≤ B)
    (local_limit : ∀ C : Set E, IsCompact C → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ n in atTop, ∀ w, X n w ∈ C → |F n w - g (X n w)| < δ) :
    Tendsto (fun n => ∫ w, F n w ∂(μ n).toMeasure) atTop (𝓝 (∫ z, g z ∂ν.toMeasure)) := by
  have obs (f : E →ᵇ ℝ) : Tendsto (fun n => ∫ w, f (X n w) ∂(μ n).toMeasure)
      atTop (𝓝 (∫ z, f z ∂ν.toMeasure)) := by
    apply (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp weak f).congr
    intro n
    exact integral_map (xm n).aemeasurable f.continuous.aestronglyMeasurable
  apply (obs g).congr_dist
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨j, small⟩ := ((tailTest_vanish ν B bp.le).eventually (gt_mem_nhds ep)).exists
  have δp : 0 < B / ((j : ℝ) + 1) := by positivity
  filter_upwards [bound, local_limit _ (isCompact_closedBall (0 : E) (j : ℝ)) _ δp,
    (obs (tailTest B bp.le j)).eventually (gt_mem_nhds small)] with n bd near far
  have major (w : Ω n) : ‖g (X n w) - F n w‖ ≤ tailTest B bp.le j (X n w) := by
    rw [Real.norm_eq_abs, abs_sub_comm]
    change _ ≤ B * min 1 ((1 + ‖X n w‖) / ((j : ℝ) + 1))
    by_cases h : ‖X n w‖ ≤ (j : ℝ)
    · apply (near w (by simpa only [Metric.mem_closedBall, dist_zero_right] using h)).le.trans
      rw [← mul_one_div]
      apply mul_le_mul_of_nonneg_left _ bp.le
      exact le_min ((div_le_one (by positivity)).mpr (by simp))
        (div_le_div_of_nonneg_right (by simp) (by positivity))
    · rw [min_eq_left ((one_le_div (by positivity)).mpr (by linarith)), mul_one]
      exact bd w
  have int (f : E →ᵇ ℝ) : Integrable (fun w => f (X n w)) (μ n).toMeasure :=
    Integrable.of_bound (f.continuous.measurable.comp (xm n)).aestronglyMeasurable ‖f‖
      (ae_of_all _ fun w => f.norm_coe_le_norm _)
  have intF : Integrable (F n) (μ n).toMeasure := by
    apply Integrable.of_bound (fm n).aestronglyMeasurable (B + ‖g‖)
    refine ae_of_all _ fun w => (norm_le_norm_sub_add (F n w) (g (X n w))).trans ?_
    exact add_le_add (by rw [Real.norm_eq_abs]; exact bd w) (g.norm_coe_le_norm _)
  have z := norm_integral_le_of_norm_le (int (tailTest B bp.le j)) (ae_of_all _ major)
  rw [integral_sub (int g) intF] at z
  rw [dist_zero_right, Real.norm_of_nonneg dist_nonneg, dist_eq_norm]
  exact z.trans_lt far

#print axioms weak_realized_price
end KiwiLean.R007.BlockFourier.MacroBridge
