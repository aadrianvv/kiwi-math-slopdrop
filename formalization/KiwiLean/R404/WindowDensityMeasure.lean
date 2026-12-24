import KiwiLean.R404.WindowTestLimits
import KiwiLean.R404.TentBallMeasure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! R404 §5: identification of local window masses. A nonnegative
continuous volume profile that gives the atom-limit tent integrals
is a density on interior intervals. -/

open Filter MeasureTheory Set Function
open scoped Topology BoundedContinuousFunction

namespace KiwiLean.R404

theorem measure_ball_eq_integral_of_window_profile {a b c r δ : ℝ} (hab : a ≤ b)
    (F : Icc a b →ᵇ ℝ) (nn : ∀ x, 0 ≤ F x)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hd : 0 < δ)
    (inside : Metric.ball c r ⊆ Icc a b)
    (safety : ∀ y ∈ Metric.ball c r, Metric.closedBall y δ ⊆ Ioo a b)
    (ids : ∀ z : WindowTent a b, windowTentIntegral hab z F = ∫ x, tent z.1.1 z.1.2 x ∂μ) :
    μ.real (Metric.ball c r) = ∫ x in Metric.ball c r, F (projIcc a b hab x) := by
  let f (x : ℝ) := F (projIcc a b hab x)
  let vol : Measure ℝ := volume.restrict (Icc a b)
  let ν := vol.withDensity (fun x => ENNReal.ofReal (f x))
  have cf : Continuous f := F.continuous.comp continuous_projIcc
  have int : Integrable f vol := cf.continuousOn.integrableOn_compact isCompact_Icc
  let _ : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal int.2
  have convert_density (g : ℝ → ℝ) : (∫ x, g x ∂ν) = ∫ x, f x * g x ∂vol := by
    have e := integral_withDensity_eq_integral_toReal_smul (μ := vol)
      (f := fun x => ENNReal.ofReal (f x)) cf.measurable.ennreal_ofReal
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) g
    have value (x : ℝ) : (ENNReal.ofReal (f x)).toReal = f x := ENNReal.toReal_ofReal (nn (projIcc a b hab x))
    simp only [value,smul_eq_mul] at e
    exact e
  have eq := open_ball_measure_eq_of_local_tents μ ν hd
    (by
      intro y hy t ht htd
      have hball : Metric.closedBall y t ⊆ Ioo a b :=
        (Metric.closedBall_subset_closedBall htd).trans (safety y hy)
      let z : WindowTent a b := ⟨(y,t), ht, hball⟩
      rw [convert_density, ← ids z]
      change (∫ x in Icc a b, tent y t x * f x) = ∫ x in Icc a b, f x * tent y t x
      simp only [mul_comm])
  change (μ (Metric.ball c r)).toReal = _
  rw [eq, ← measureReal_def, ← integral_indicator_one (μ := ν) Metric.isOpen_ball.measurableSet,
    convert_density]
  have equal : (fun x => f x * (Metric.ball c r).indicator 1 x) =
      (Metric.ball c r).indicator f := by
    funext x
    by_cases h : x ∈ Metric.ball c r <;> simp [h]
  rw [equal, integral_indicator Metric.isOpen_ball.measurableSet]
  change ∫ x, f x ∂((volume.restrict (Icc a b)).restrict (Metric.ball c r)) = _
  rw [Measure.restrict_restrict Metric.isOpen_ball.measurableSet, inter_eq_left.mpr inside]

#print axioms measure_ball_eq_integral_of_window_profile

end KiwiLean.R404
