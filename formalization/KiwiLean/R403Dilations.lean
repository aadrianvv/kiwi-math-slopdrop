import KiwiLean.R403KernelCompression

/-!
# R403: physical windows and their overlap

A normalized continuous real pulse of compact support suffices. Spreading
it over all of physical space by L²-isometric dilations sends each fixed
translation overlap to one. No Følner or approximate-unit property is
required as an input.
-/

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal Real
noncomputable section
namespace KiwiLean.R403.Transfer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

structure Pulse (c : E → ℝ) : Prop where
  continuous : Continuous c
  compact : HasCompactSupport c
  unit : (∫ v, c v ^ 2) = 1

variable {c : E → ℝ}

lemma Pulse.integrable (h : Pulse c) : Integrable c :=
  h.continuous.integrable_of_hasCompactSupport h.compact

lemma Pulse.square (h : Pulse c) : Integrable (fun v ↦ c v ^ 2) :=
  (show Continuous (fun v ↦ c v ^ 2) by have := h.continuous; fun_prop).integrable_of_hasCompactSupport
    (h.compact.comp_left (g := fun r ↦ r ^ 2) (by simp))

theorem exists_pulse (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] :
    ∃ c : E → ℝ, Pulse c := by
  let b (v : E) := max 0 (1 - ‖v‖)
  have hc : Continuous b := by unfold b; fun_prop
  have hs : HasCompactSupport b := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) 1) ?_
    intro v hv
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! h
    exact hv (max_eq_left (sub_nonpos.mpr h.le))
  have hc2 : Continuous (fun v ↦ b v ^ 2) := by fun_prop
  have hi : Integrable (fun v ↦ b v ^ 2) :=
    hc2.integrable_of_hasCompactSupport
      (hs.comp_left (g := fun r ↦ r ^ 2) (by simp))
  let a := ∫ v, b v ^ 2
  have ha : 0 < a := integral_pos_of_integrable_nonneg_nonzero (x := 0)
    hc2 hi (fun v ↦ sq_nonneg _) (by simp [b])
  refine ⟨fun v ↦ (√a)⁻¹ * b v, continuous_const.mul hc,
    hs.mul_left (f := fun _ ↦ (√a)⁻¹), ?_⟩
  simp_rw [mul_pow, integral_const_mul, inv_pow, Real.sq_sqrt ha.le]
  exact inv_mul_cancel₀ ha.ne'

def dilate (c : E → ℝ) (R : ℝ) (v : E) : ℝ :=
  (√(R ^ Module.finrank ℝ E))⁻¹ * c (R⁻¹ • v)

variable {R : ℝ}

lemma Pulse.dilated (h : Pulse c) (hR : 0 < R) : Pulse (dilate c R) := by
  refine ⟨continuous_const.mul (h.continuous.comp (continuous_const.smul continuous_id)), ?_, ?_⟩
  · exact (h.compact.comp_homeomorph (Homeomorph.smul (Units.mk0 R⁻¹ (by positivity)))).mul_left
      (f := fun _ ↦ (√(R ^ Module.finrank ℝ E))⁻¹)
  · simp only [Transfer.dilate, mul_pow, integral_const_mul, inv_pow,
      Real.sq_sqrt (pow_nonneg hR.le _)]
    rw [Measure.integral_comp_inv_smul_of_nonneg volume (fun v ↦ c v ^ 2) hR.le, h.unit,
      smul_eq_mul, mul_one, inv_mul_cancel₀ (by positivity)]

lemma Pulse.overlap_continuous (h : Pulse c) : Continuous (overlap c) := by
  obtain ⟨C, hC⟩ := (h.compact.isCompact_range h.continuous).exists_bound_of_continuousOn
    continuousOn_id
  have hc := h.continuous
  rw [continuous_iff_continuousAt]
  intro y
  unfold ContinuousAt overlap
  refine tendsto_integral_filter_of_dominated_convergence (fun v ↦ ‖c v‖ * C) ?_ ?_
    (h.integrable.norm.mul_const C) ?_
  · exact Eventually.of_forall fun z ↦ (show Continuous
      (fun v ↦ c v * c (v + (2 * π)⁻¹ • z)) by fun_prop).aestronglyMeasurable
  · refine Eventually.of_forall fun z ↦ Eventually.of_forall fun v ↦ ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _ ⟨_, rfl⟩) (norm_nonneg _)
  · exact Eventually.of_forall fun v ↦ (show Continuous
      (fun z ↦ c v * c (v + (2 * π)⁻¹ • z)) by fun_prop).continuousAt

lemma Pulse.overlap_bound (h : Pulse c) (y : E) : ‖overlap c y‖ ≤ 1 := by
  let z := (2 * π)⁻¹ • y
  have hi : Integrable (fun v ↦ c (v + z) ^ 2) :=
    (measurePreserving_add_right volume z).integrable_comp_of_integrable h.square
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ v, (c v ^ 2 + c (v + z) ^ 2) / 2 := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun v ↦ norm_nonneg _)
        ((h.square.add hi).div_const _) (Eventually.of_forall fun v ↦ ?_)
      dsimp only
      rw [norm_mul]
      have h' := two_mul_le_add_sq ‖c v‖ ‖c (v + z)‖
      simp only [Real.norm_eq_abs, sq_abs] at h' ⊢
      change |c v| * |c (v + z)| ≤ _
      linarith
    _ = 1 := by
      rw [integral_div, integral_add h.square hi, integral_add_right_eq_self (fun v ↦ c v ^ 2),
        h.unit]
      norm_num

lemma overlap_dilate (c : E → ℝ) (hR : 0 < R) (y : E) :
    overlap (dilate c R) y = overlap c (R⁻¹ • y) := by
  let D := R ^ Module.finrank ℝ E
  let f (v : E) := c v * c (v + (2 * π)⁻¹ • R⁻¹ • y)
  calc
    _ = ∫ v, (√D)⁻¹ ^ 2 * f (R⁻¹ • v) := by
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      simp only [dilate, f, D, smul_add, smul_comm R⁻¹ (2 * π)⁻¹]
      ring
    _ = overlap c (R⁻¹ • y) := by
      have hD : 0 < D := pow_pos hR _
      rw [integral_const_mul, inv_pow, Real.sq_sqrt hD.le,
        Measure.integral_comp_inv_smul_of_nonneg volume f hR.le, smul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hD.ne', one_mul]
      rfl

def radius (n : ℕ) : ℝ := n + 1

lemma radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma radius_shrink (y : E) : Tendsto (fun n ↦ (radius n)⁻¹ • y) atTop (𝓝 0) := by
  have h : Tendsto radius atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  simpa only [zero_smul, Function.comp_apply] using (tendsto_inv_atTop_zero.comp h).smul (tendsto_const_nhds (x := y))

lemma Pulse.overlap_tendsto (h : Pulse c) (y : E) :
    Tendsto (fun n ↦ overlap (dilate c (radius n)) y) atTop (𝓝 1) := by
  have he : overlap c 0 = 1 := by simpa [overlap, sq] using h.unit
  simp_rw [fun n ↦ overlap_dilate c (radius_pos n) y]
  rw [← he]
  exact h.overlap_continuous.continuousAt.tendsto.comp (radius_shrink y)

#print axioms exists_pulse
#print axioms Pulse.dilated
#print axioms Pulse.overlap_bound
#print axioms Pulse.overlap_tendsto

end KiwiLean.R403.Transfer
