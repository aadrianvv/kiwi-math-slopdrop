import KiwiLean.R404.TriangularClosedCrossingBlocks
import KiwiLean.R404.TriangularSupercriticalCrossing

/-! Literal reference radius and two ordinary minority crossing events,
independent of their large-radius/pivotal/Fisher estimates. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter Real MeasureTheory
open scoped ENNReal Topology

def referenceRadius (p : Set.Icc (0:ℝ) 1) : ℝ := |(p:ℝ)-1/2|^(-(4/3:ℝ))
theorem referenceRadius_ge_one (p : Set.Icc (0:ℝ) 1) (hp : (p:ℝ) ≠ 1/2) :
    1 ≤ referenceRadius p := by
  have H : 0 < |(p:ℝ)-1/2| := abs_pos.mpr (sub_ne_zero.mpr hp)
  have J : |(p:ℝ)-1/2| ≤ 1 := abs_le.mpr ⟨by linarith [p.property.1],by linarith [p.property.2]⟩
  simpa only [referenceRadius,Real.one_rpow] using
    Real.rpow_le_rpow_of_nonpos H J (by norm_num : -(4/3:ℝ) ≤ 0)

/-- Only exponential decay of the actual subcritical open rectangles or
supercritical blocking closed rectangles, outside the correlation scale.
No cluster event or one-arm estimate is included. -/
def OffCriticalCrossingDecay : Prop :=
  ∃B c:ℝ,0≤B ∧ 0<c ∧ ∀p:Icc (0:ℝ) 1,(p:ℝ)≠1/2→
    (∀ s:ℕ,0<s→(siteLaw p).real (openHorizontalCrossing s)≤B*Real.exp (-(c*((s:ℝ)/referenceRadius p)))) ∨
    (∀ s:ℕ,0<s→(siteLaw p).real (wideClosedCrossing s)≤B*Real.exp (-(c*((s:ℝ)/referenceRadius p))))

end KiwiLean.R404.Triangular
end
