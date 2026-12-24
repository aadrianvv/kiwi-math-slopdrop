import KiwiLean.R404.TentApproximation
import Mathlib.MeasureTheory.Integral.Prod

/-! Compactly supported test functions can be recovered from their
tent averages. The identity below uses ordinary measures, not a given
density or a regular conditional distribution. -/

open Filter MeasureTheory Set Function
open scoped Topology

namespace KiwiLean.R404

theorem tentAverage_stronglyMeasurable {r : ℝ} {φ : ℝ → ℝ} (cφ : Continuous φ) :
    StronglyMeasurable (tentAverage r φ) := by
  let f (x y : ℝ) := tentKernel r x y * φ y
  have cf : Continuous (uncurry f) :=
    ((continuous_tent_uncurry r).div_const _).mul (cφ.comp continuous_snd)
  exact cf.stronglyMeasurable.integral_prod_right

theorem tentAverage_measure_swap {r : ℝ} {φ : ℝ → ℝ}
    (cφ : Continuous φ) (hφ : HasCompactSupport φ)
    (μ : Measure ℝ) [IsFiniteMeasureOnCompacts μ] :
    (∫ x, tentAverage r φ x ∂μ) = ∫ y, φ y * (∫ x, tentKernel r y x ∂μ) := by
  let f (x y : ℝ) := tentKernel r x y * φ y
  have cf : Continuous (uncurry f) :=
    ((continuous_tent_uncurry r).div_const _).mul (cφ.comp continuous_snd)
  obtain ⟨R,hR⟩ := hφ.isBounded.subset_closedBall (0 : ℝ)
  have hc : HasCompactSupport (uncurry f) := by
    refine ((isCompact_closedBall (x := (0 : ℝ)) (r := R+r)).prod
      (isCompact_closedBall (x := (0 : ℝ)) (r := R))).of_isClosed_subset
        isClosed_closure (closure_minimal ?_ (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall))
    intro p hp
    have py : p.2 ∈ Function.support φ := fun hz => hp (by simp [f,uncurry,hz])
    have pd : dist p.1 p.2 < r := by
      by_contra! h
      rw [dist_comm] at h
      exact hp (by simp [f,uncurry,tentKernel,tent_eq_zero_of_far h])
    have hd := Metric.mem_closedBall.mp (hR (subset_closure py))
    refine ⟨Metric.mem_closedBall.mpr ?_, Metric.mem_closedBall.mpr hd⟩
    exact (dist_triangle p.1 p.2 0).trans (by linarith)
  have h := integral_integral_swap_of_hasCompactSupport (μ := μ) (ν := volume) cf hc
  change (∫ x, (∫ y, f x y ∂volume) ∂μ) = _
  rw [h]
  apply integral_congr_ae
  filter_upwards with y
  have e : (fun x => f x y) = fun x => tentKernel r y x * φ y := by
    funext x; exact congrArg (· * φ y) (tentKernel_symm r x y)
  rw [e, integral_mul_const, mul_comm]

#print axioms tentAverage_measure_swap

end KiwiLean.R404
