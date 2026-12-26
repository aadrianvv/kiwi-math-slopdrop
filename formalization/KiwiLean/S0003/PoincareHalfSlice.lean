import KiwiLean.S0003.BallChartSimilarity
import KiwiLean.S0003.PoincareHalfSegment
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Integral.Prod
/-! Genuine physical Haar volume on a convex chart. Unlike a full-segment
bound, the midpoint half retains a bounded change-of-volume constant 2^d. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Metric Set
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]

theorem half_slice_energy (μ:Measure H) [μ.IsAddHaarMeasure] (a:H) (R:ℝ) (g:H→ℝ) (gc:Continuous g)
    (g0:∀x,0≤g x) {y:H} (hy:y∈closedBall a R) {t:ℝ} (t0:0≤t) (th:t≤1/2) :
    (∫x in closedBall a R,g (segmentRead x y t) ∂μ) ≤
      (2:ℝ)^Module.finrank ℝ H*(∫p in closedBall a R,g p ∂μ) :=by
  let C:=closedBall a R
  let I:=physicalImage (t • y) (1-t) C
  have p:0<1-t:=by linarith
  have rep (x:H):segmentRead x y t=t • y+(1-t) • x:=by unfold segmentRead;module
  have incl:I⊆C:=by
    rintro z ⟨x,hx,rfl⟩
    exact (convex_closedBall a R) hy hx t0 p.le (by ring)
  have change:=physical_set_integral μ (t • y) p C measurableSet_closedBall g
  have mg:(∫x in I,g x ∂μ)≤∫x in C,g x ∂μ:=
    setIntegral_mono_set (gc.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
      (Filter.Eventually.of_forall g0) (Filter.Eventually.of_forall incl)
  have w:(1-t)⁻¹≤(2:ℝ):=(inv_le_iff_one_le_mul₀ p).mpr (by linarith)
  have n:(∫x in C,g x ∂μ)≥0:=integral_nonneg g0
  simp_rw [rep]
  rw [change]
  exact (mul_le_mul_of_nonneg_left mg (by positivity)).trans
    (mul_le_mul_of_nonneg_right (by rw [←inv_pow]; exact pow_le_pow_left₀ (inv_nonneg.mpr p.le) w _) n)

#print axioms half_slice_energy
end KiwiLean.S0003
