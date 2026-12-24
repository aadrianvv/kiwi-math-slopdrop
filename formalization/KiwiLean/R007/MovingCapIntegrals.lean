import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Moving bounded tests on the joint raw endpoint law

For a fixed pair of caps, `W` is the ordinary (unconditioned) reference law,
`Q i` is the joint law under survival and `V` is its setwise limit. The square-root
estimate is only needed eventually, so it suffices to have it for separated caps.
Tests can depend on both ends and need only converge in measure under `W`.
-/
set_option autoImplicit false
noncomputable section

namespace KiwiLean.R007.Gaussian
open Set MeasureTheory Filter
open scoped Topology

variable {ι X : Type*} [MeasurableSpace X] {l : Filter ι} [l.IsCountablyGenerated]
  {Q : ι → Measure X} [∀ i, IsFiniteMeasure (Q i)] {V W : Measure X}
  [IsFiniteMeasure V] [IsFiniteMeasure W]

private theorem cap_layer_limit {g : ι → X → ℝ} {M C : ℝ} {h : ℝ → ℝ}
    (mass : ∀ᶠ i in l, (Q i).real univ ≤ C)
    (mg : ∀ i, Measurable (g i))
    (bg : ∀ i x, g i x ∈ Icc 0 M)
    (levels : ∀ r : ℝ, 0 < r → Tendsto (fun i => (Q i).real {x | r ≤ g i x}) l (𝓝 (h r))) :
    Tendsto (fun i => ∫ x, g i x ∂Q i) l (𝓝 (∫ r in Ioc 0 M, h r)) := by
  have layer (i) : (∫ x, g i x ∂Q i) =
      ∫ r in Ioc 0 M, (Q i).real {x | r ≤ g i x} := by
    have hg : Integrable (g i) (Q i) := Integrable.of_bound (mg i).aestronglyMeasurable M
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (bg i x).1]
        exact (bg i x).2)
    exact hg.integral_eq_integral_Ioc_meas_le (ae_of_all _ fun x => (bg i x).1)
      (ae_of_all _ fun x => (bg i x).2)
  simp_rw [layer]
  apply tendsto_integral_filter_of_norm_le_const
  · apply Eventually.of_forall
    intro i
    apply Measurable.aestronglyMeasurable
    apply Measurable.ennreal_toReal
    exact Antitone.measurable (fun _ _ hrs => measure_mono fun _ hx => hrs.trans hx)
  · refine ⟨C, ?_⟩
    filter_upwards [mass] with i hi
    apply ae_of_all
    intro r
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (subset_univ _)).trans hi
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact levels r hr.1

/-- Setwise convergence gives convergence for every fixed signed bounded Borel test. -/
theorem cap_setwise_bounded_integral {f : X → ℝ} {M : ℝ}
    (fixed : ∀ A, MeasurableSet A → Tendsto (fun i => (Q i).real A) l (𝓝 (V.real A)))
    (mf : Measurable f) (bf : ∀ x, ‖f x‖ ≤ M) :
    Tendsto (fun i => ∫ x, f x ∂Q i) l (𝓝 (∫ x, f x ∂V)) := by
  let g := fun x => f x + M
  have mg : Measurable g := mf.add_const _
  have bg (x) : g x ∈ Icc 0 (M + M) := by
    obtain ⟨lo, hi⟩ := abs_le.mp (show |f x| ≤ M from bf x)
    exact ⟨neg_le_iff_add_nonneg.mp lo, add_le_add_left hi _⟩
  have hg (μ : Measure X) [IsFiniteMeasure μ] : Integrable f μ :=
    Integrable.of_bound mf.aestronglyMeasurable M (ae_of_all _ bf)
  have he (μ : Measure X) [IsFiniteMeasure μ] :
      (∫ x, f x ∂μ) = (∫ x, g x ∂μ) - μ.real univ * M := by
    unfold g
    rw [integral_add (hg μ) (integrable_const M), integral_const, smul_eq_mul, add_sub_cancel_right]
  have total := fixed univ MeasurableSet.univ
  have H := cap_layer_limit (g := fun _ => g) (h := fun r => V.real {x | r ≤ g x})
    ((total.eventually_lt_const (lt_add_one _)).mono fun _ hi => hi.le)
    (fun _ => mg) (fun _ => bg) (fun r _ => fixed _ (measurableSet_le measurable_const mg))
  have eq := ((hg V).add (integrable_const M)).integral_eq_integral_Ioc_meas_le
    (ae_of_all _ fun x => (bg x).1) (ae_of_all _ fun x => (bg x).2)
  change (∫ x, g x ∂V) = ∫ r in Ioc 0 (M + M), V.real {x | r ≤ g x} at eq
  rw [← eq] at H
  simp_rw [he]
  exact H.sub (total.mul_const M)

/-- For moving tests the expected absolute discrepancy vanishes under the
survival laws, even though the hypothesis on the tests uses the ordinary law. -/
theorem cap_moving_test_error {F : ι → X → ℝ} {f : X → ℝ} {K M : ℝ}
    (dom : ∀ᶠ i in l, ∀ A, MeasurableSet A → (Q i).real A ≤ K * Real.sqrt (W.real A))
    (mF : ∀ i, Measurable (F i)) (mf : Measurable f)
    (bF : ∀ i x, ‖F i x‖ ≤ M) (bf : ∀ x, ‖f x‖ ≤ M)
    (small : TendstoInMeasure W F l f) :
    Tendsto (fun i => ∫ x, ‖F i x - f x‖ ∂Q i) l (𝓝 0) := by
  let g := fun i x => ‖F i x - f x‖
  have mg (i) : Measurable (g i) := ((mF i).sub mf).norm
  have bg (i x) : g i x ∈ Icc 0 (M + M) :=
    ⟨norm_nonneg _, (norm_sub_le _ _).trans (add_le_add (bF i x) (bf x))⟩
  have levels (r : ℝ) (hr : 0 < r) :
      Tendsto (fun i => (Q i).real {x | r ≤ g i x}) l (𝓝 0) := by
    have H := (tendstoInMeasure_iff_measureReal_norm.mp small r hr).sqrt.const_mul K
    rw [Real.sqrt_zero, mul_zero] at H
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H
      (Eventually.of_forall fun _ => measureReal_nonneg)
      (dom.mono fun i hi => hi _ (measurableSet_le measurable_const (mg i)))
  simpa only [integral_zero] using cap_layer_limit (g := g) (h := fun _ => 0)
    (dom.mono fun _ hi => hi _ MeasurableSet.univ) mg bg levels

/-- Apply `joint_cap_setwise` to supply `fixed`. In particular, bounded
likelihoods may vary with the horizon and depend jointly on the two caps.
Uniformity over all Borel tests and convergence in total variation are unnecessary. -/
theorem cap_moving_bounded_integral {F : ι → X → ℝ} {f : X → ℝ} {K M : ℝ}
    (dom : ∀ᶠ i in l, ∀ A, MeasurableSet A → (Q i).real A ≤ K * Real.sqrt (W.real A))
    (fixed : ∀ A, MeasurableSet A → Tendsto (fun i => (Q i).real A) l (𝓝 (V.real A)))
    (mF : ∀ i, Measurable (F i)) (mf : Measurable f)
    (bF : ∀ i x, ‖F i x‖ ≤ M) (bf : ∀ x, ‖f x‖ ≤ M)
    (small : TendstoInMeasure W F l f) :
    Tendsto (fun i => ∫ x, F i x ∂Q i) l (𝓝 (∫ x, f x ∂V)) := by
  have H := cap_setwise_bounded_integral fixed mf bf
  have err := cap_moving_test_error dom mF mf bF bf small
  have diff : Tendsto (fun i => (∫ x, F i x ∂Q i) - ∫ x, f x ∂Q i) l (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) err
    rw [← integral_sub (Integrable.of_bound (mF i).aestronglyMeasurable M (ae_of_all _ (bF i)))
      (Integrable.of_bound mf.aestronglyMeasurable M (ae_of_all _ bf))]
    exact norm_integral_le_integral_norm _
  simpa only [sub_add_cancel, zero_add] using diff.add H

open scoped symmDiff

/-- A moving joint endpoint event can be tested after reweighting by a
moving bounded likelihood. Both approximations use the ordinary law, and
positivity of the limiting normalizer gives eventual positivity at finite horizons. -/
theorem cap_moving_weighted_probability {F : ι → X → ℝ} {f : X → ℝ} {K M : ℝ}
    (dom : ∀ᶠ i in l, ∀ A, MeasurableSet A → (Q i).real A ≤ K * Real.sqrt (W.real A))
    (fixed : ∀ A, MeasurableSet A → Tendsto (fun i => (Q i).real A) l (𝓝 (V.real A)))
    (mF : ∀ i, Measurable (F i)) (mf : Measurable f)
    (bF : ∀ i x, F i x ∈ Icc 0 M) (bf : ∀ x, f x ∈ Icc 0 M)
    (small : TendstoInMeasure W F l f) (pos : 0 < ∫ x, f x ∂V)
    {E : ι → Set X} {A : Set X} (mE : ∀ i, MeasurableSet (E i)) (mA : MeasurableSet A)
    (events : Tendsto (fun i => W.real (E i ∆ A)) l (𝓝 0)) :
    (∀ᶠ i in l, 0 < ∫ x, F i x ∂Q i) ∧
    Tendsto (fun i => (∫ x in E i, F i x ∂Q i) / (∫ x, F i x ∂Q i)) l
      (𝓝 ((∫ x in A, f x ∂V) / (∫ x, f x ∂V))) := by
  have bound {y : ℝ} (hy : y ∈ Icc 0 M) : ‖y‖ ≤ M := by
    rw [Real.norm_eq_abs, abs_of_nonneg hy.1]
    exact hy.2
  have den := cap_moving_bounded_integral dom fixed mF mf
    (fun i x => bound (bF i x)) (fun x => bound (bf x)) small
  have both : TendstoInMeasure W (fun i => (E i).indicator (F i)) l (A.indicator f) := by
    apply tendstoInMeasure_iff_measureReal_norm.mpr
    intro r hr
    have H := events.add (tendstoInMeasure_iff_measureReal_norm.mp small r hr)
    rw [add_zero] at H
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun i => ?_) H
    refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
    intro x hx
    by_cases h : x ∈ E i
    · by_cases k : x ∈ A
      · right
        simpa only [mem_ofPred_eq, indicator_of_mem h, indicator_of_mem k] using hx
      · exact Or.inl (Or.inl ⟨h, k⟩)
    · by_cases k : x ∈ A
      · exact Or.inl (Or.inr ⟨k, h⟩)
      · simp only [mem_ofPred_eq, indicator_of_notMem h, indicator_of_notMem k,
          sub_zero, norm_zero] at hx
        exact (hr.not_ge hx).elim
  have num := cap_moving_bounded_integral dom fixed
    (fun i => (mF i).indicator (mE i)) (mf.indicator mA)
    (fun i x => (norm_indicator_le_norm_self _ _).trans (bound (bF i x)))
    (fun x => (norm_indicator_le_norm_self _ _).trans (bound (bf x))) both
  simp_rw [integral_indicator (mE _), integral_indicator mA] at num
  exact ⟨den.eventually_const_lt pos, num.div den pos.ne'⟩

#print axioms cap_moving_bounded_integral
#print axioms cap_moving_weighted_probability

end KiwiLean.R007.Gaussian
