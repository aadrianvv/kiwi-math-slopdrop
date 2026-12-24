import KiwiLean.S0006.AnalyticBoundary
import KiwiLean.S0006.Coordinates
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Average

/-! Regularity, normalization, and Euclidean dimension of the counterexample. -/
namespace KiwiLean.S0006
open Set MeasureTheory WithLp
open scoped ENNReal InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On the unit sphere, the radial function extends locally to a real-analytic
ambient function: the explicit reciprocal of a polynomial in the axial coordinate. -/
theorem analytic_radial_extension (e : E) (he : ‖e‖ = 1) :
    ∃ f : E → ℝ, (∀ u : Metric.sphere (0:E) 1, f u = radialRadius e u) ∧
      ∀ u : Metric.sphere (0:E) 1, AnalyticAt ℝ f (u:E) := by
  refine ⟨fun x => (1-(3/5:ℝ)*(axial e x)^2)⁻¹, fun _ => rfl, ?_⟩
  intro u
  have ha : AnalyticAt ℝ (fun x : E => axial e x) (u:E) := (innerSL ℝ e).analyticAt u
  apply (analyticAt_const.sub ((analyticAt_const (v := (3/5:ℝ))).mul (ha.pow 2))).inv
  exact (inv_pos.mp (radialRadius_pos e he u)).ne'

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem hourglass_mass_pos (e : E) : 0 < (volume : Measure E) (hourglass e) :=
  (Metric.measure_ball_pos volume (0:E) zero_lt_one).trans_le
    (measure_mono (Metric.ball_subset_closedBall.trans (hourglass_ball_subset e)))

theorem hourglass_mass_finite (e : E) (he : ‖e‖ = 1) : volume (hourglass e) < ⊤ :=
  (hourglass_compact e he).measure_lt_top

/-- The uniform-in-volume centroid is exactly zero in every dimension. -/
theorem hourglass_centroid (e : E) : (⨍ x in hourglass e, x) = 0 := by
  classical
  let f : E → E := (hourglass e).indicator (fun x => x)
  have hodd : ∀ x, f (-x) = -f x := by
    intro x
    by_cases h : x ∈ hourglass e
    · simp [f,h,(hourglass_symmetric e x).mp h]
    · have h' : -x ∉ hourglass e := fun hm => h ((hourglass_symmetric e x).mpr hm)
      simp [f,h,h']
  have hs := integral_neg_eq_self f (volume : Measure E)
  simp_rw [hodd] at hs
  rw [integral_neg] at hs
  let v := ∫ x, f x
  change -v = v at hs
  have hv : (2:ℝ) • v = 0 := calc
    _ = v + v := two_smul ℝ v
    _ = -v + v := congrArg (· + v) hs.symm
    _ = 0 := neg_add_cancel _
  have hv0 : v = 0 := (smul_eq_zero.mp hv).resolve_left (by norm_num)
  have hInt : (∫ x in hourglass e, x) = 0 := by
    rw [← integral_indicator (hourglass_closed e).measurableSet]
    exact hv0
  rw [setAverage_eq, hInt, smul_zero]

end KiwiLean.S0006
#print axioms KiwiLean.S0006.hourglass_centroid
#print axioms KiwiLean.S0006.analytic_radial_extension
