import S0004ProbUnitDisk
import S0004ProbCartesianFrame

/-! Literal Cartesian statement of the manuscript's inequality. Equality is
expressed with Mathlib's ordinary `AffineEquiv`, not a campaign-specific
ellipse predicate or affine parameter frame. -/
namespace KiwiLean.S0004.Global
open AFEquality MeasureTheory Filter Set Metric Chords
open scoped ENNReal
open KiwiLean.S0004.IID
noncomputable section

/-- The probability here is the `Measure.pi` iid law of n independent draws
from normalized planar Lebesgue measure. Except for n≥4 and positive area,
all geometric properties of the input are in `CartBody`'s definition. -/
theorem planar_ellipse_convex_position (n:ℕ) (hn:4≤n) (K:CartBody) (hk:volume (K:Set Cart)≠0) :
    polygonProb n (K:Set Cart) ≤ polygonProb n {p:ℝ×ℝ | p.1^2+p.2^2≤1} ∧
    (polygonProb n (K:Set Cart)=polygonProb n {p:ℝ×ℝ | p.1^2+p.2^2≤1} ↔
      ∃A:(ℝ×ℝ)≃ᵃ[ℝ](ℝ×ℝ), A '' (K:Set Cart)={p:ℝ×ℝ | p.1^2+p.2^2≤1}) := by
  let B:=unchart standardFrame K
  have hB:chartBody standardFrame B=K:=chart_unchart _ _
  have he:volume (B:Set Plan)=volume (K:Set Cart):= by rw [←chart_volume standardFrame B,hB]
  have hp:0<bodyVolume B:=ENNReal.toReal_pos (he.trans_ne hk) B.isCompact.measure_ne_top
  have h:=ellipse_maximizes_all_samples n hn B hp standardFrame
  rw [hB,chart_unitDisk,isEllipse_cart,hB] at h
  simpa [cartDisk] using h

#print axioms planar_ellipse_convex_position
end
end KiwiLean.S0004.Global
