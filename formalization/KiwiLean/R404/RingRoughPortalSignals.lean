import KiwiLean.R404.RingRoughPortalCover

/-! A countable collection of individual paths with axial walls.
The outer polygon depends only on the two rational outer bounds.
The axial wall levels of the hole, sectors and intermediate gates
are rational, so none can coincide with a wall of the outer raster. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
open Set Filter MeasureTheory Clock Corridor Seam.Arms
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom
open scoped Topology Classical

def portalGrid (v u : ℚ) (vu : (v:ℝ) < u) := (flat_disk vu).choose

def portalSignal (F : Finset Pixel) (a : ℝ) (C m : ℕ) (q : RoadIndex (C*m)) (N : ℝ) :
    Set Config :=
  {ω | portTest (pixelSites F N) (roadWidth a C m N) ω q}

def PortalReads {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (G : ℕ → Ω → Config) (R : ℕ → ℝ) (z : ℕ → Site) : Prop :=
  ∀ v u a : ℚ, ∀ vu : (v:ℝ) < u, 0 < (a:ℝ) → 4*(a:ℝ) < v → ∀ C : ℕ, 4 ≤ C →
    ∀ᶠ m in atTop, ∀ q, eventCauchy μ (fun n => G n ⁻¹'
      (shiftConfig (z n) ⁻¹' portalSignal (portalGrid v u vu) a C m q (R n)))

theorem portal_cauchy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : ℕ → Ω → Config} {R : ℕ → ℝ} {z : ℕ → Site} (read : PortalReads μ G R z)
    {v u a : ℚ} (vu : (v:ℝ) < u) (ap : 0 < (a:ℝ)) (wide : 4*(a:ℝ) < v) {C : ℕ} (cp : 4 ≤ C) :
    ∀ᶠ m in atTop, eventCauchy μ (fun n => G n ⁻¹'
      (shiftConfig (z n) ⁻¹' {ω | passPorts (C*m) (roadWidth a C m (R n))
        (pixelSites (portalGrid v u vu) (R n)) ω})) := by
  filter_upwards [read v u a vu ap wide C cp] with m good
  exact eventCauchy_formula μ _ good roadAnswer

#print axioms portal_cauchy
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
