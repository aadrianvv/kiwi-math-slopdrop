import KiwiLean.R403Smoothing

/-!
# R403: actual windows for the transfer principle

Neither the overlap bound and its limit nor convergence of the smoothed
Fourier multipliers is an input.
-/

open Filter MeasureTheory Set TopologicalSpace Topology FourierTransform
open scoped ENNReal Real
noncomputable section
namespace KiwiLean.R403.Transfer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {c : E → ℝ} {R : ℝ} {s : Set E}

lemma cutoff_density_bound (s : Set E) (c : E → ℝ) (t z : E) :
    ‖s.indicator (1 : E → ℝ) t * density c z‖ ≤ density c z := by
  have hn : 0 ≤ density c z := sq_nonneg _
  rw [norm_mul, Real.norm_eq_abs (density c z), abs_of_nonneg hn]
  exact mul_le_of_le_one_left hn ((norm_indicator_le_norm_self _ _).trans (by simp))

lemma Pulse.smoothing_bound (h : Pulse c) (hR : 0 < R) (hs : MeasurableSet s) (t : E) :
    ‖smoothing (volume.restrict s) (dilate c R) t‖ ≤ 1 := by
  rw [smoothing_dilation c hR hs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← h.density_unit.2]
  exact integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
    h.density_unit.1 (Eventually.of_forall fun z ↦ cutoff_density_bound _ _ _ z)

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma off_frontier {t : E} (ht : t ∉ frontier s) :
    ∀ᶠ u in 𝓝 t, s.indicator (1 : E → ℝ) u = s.indicator (1 : E → ℝ) t := by
  by_cases hc : t ∈ closure s
  · have hi : t ∈ interior s := by
      by_contra h
      exact ht ⟨hc, h⟩
    filter_upwards [mem_interior_iff_mem_nhds.mp hi] with u hu
    simp [hu, interior_subset hi]
  · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with u hu
    have hu' : u ∉ s := fun h ↦ hu (subset_closure h)
    have ht' : t ∉ s := fun h ↦ hc (subset_closure h)
    simp [hu', ht']

lemma Pulse.smoothing_limit (h : Pulse c) (hs : MeasurableSet s) {t : E}
    (ht : t ∉ frontier s) :
    Tendsto (fun n ↦ smoothing (volume.restrict s) (dilate c (radius n)) t)
      atTop (𝓝 (s.indicator (1 : E → ℝ) t)) := by
  simp_rw [fun n ↦ smoothing_dilation c (radius_pos n) hs t]
  have he : (∫ z, s.indicator (1 : E → ℝ) t * density c z) = s.indicator (1 : E → ℝ) t := by
    rw [integral_const_mul, h.density_unit.2, mul_one]
  rw [← he]
  refine tendsto_integral_of_dominated_convergence (density c) ?_ h.density_unit.1 ?_ ?_
  · intro n
    have hm : Measurable (fun z ↦ s.indicator (1 : E → ℝ) (t + (radius n)⁻¹ • z)) :=
      (measurable_const.indicator hs).comp (continuous_const.add
        (continuous_const.smul continuous_id)).measurable
    exact (hm.mul h.density_continuous.measurable).aestronglyMeasurable
  · exact fun n ↦ Eventually.of_forall fun z ↦ cutoff_density_bound _ _ _ z
  · refine Eventually.of_forall fun z ↦ ?_
    have ht' : Tendsto (fun n ↦ t + (radius n)⁻¹ • z) atTop (𝓝 t) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := t)).add (radius_shrink z)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht'.eventually (off_frontier ht)] with n hn
    rw [hn]

def Pulse.window (h : Pulse c) (K : Set E) : Window K where
  m n := smoothing (volume.restrict (interior K)) (dilate c (radius n))
  w n := overlap (dilate c (radius n))
  measurable_m n := (h.dilated (radius_pos n)).smoothing_measurable _
  measurable_w n := (h.dilated (radius_pos n)).overlap_continuous.measurable
  bound_m n := h.smoothing_bound (radius_pos n) isOpen_interior.measurableSet
  bound_w n := (h.dilated (radius_pos n)).overlap_bound
  limit_m _ ht := h.smoothing_limit isOpen_interior.measurableSet ht
  limit_w := h.overlap_tendsto

#print axioms Pulse.smoothing_limit
#print axioms Pulse.window

end KiwiLean.R403.Transfer
