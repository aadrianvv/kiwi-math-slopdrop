import KiwiLean.R404.Dec24ReferenceRectangleCore
import KiwiLean.R404.TriangularClosedCrossingBlocks
import KiwiLean.R404.TriangularSupercriticalCrossing

/-! Literal reference radius and two ordinary minority crossing events,
independent of their large-radius/pivotal/Fisher estimates. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter Real MeasureTheory
open scoped ENNReal Topology

/-- Only exponential decay of the actual subcritical open rectangles or
supercritical blocking closed rectangles, outside the correlation scale.
No cluster event or one-arm estimate is included. -/
def OffCriticalCrossingDecay : Prop :=
  ∃B c:ℝ,0≤B ∧ 0<c ∧ ∀p:Icc (0:ℝ) 1,(p:ℝ)≠1/2→
    (∀ s:ℕ,0<s→(siteLaw p).real (openHorizontalCrossing s)≤B*Real.exp (-(c*((s:ℝ)/referenceRadius p)))) ∨
    (∀ s:ℕ,0<s→(siteLaw p).real (wideClosedCrossing s)≤B*Real.exp (-(c*((s:ℝ)/referenceRadius p))))

end KiwiLean.R404.Triangular
end
