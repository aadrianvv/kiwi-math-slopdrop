import KiwiLean.R404.RingRoughAtlasPrice

/-! Compactness is needed only for a finite selection of squares at
each prescribed tolerance. Every choice lives on the same pair of
regular radii. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set Filter MeasureTheory Metric Rim RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom PivotalAngle.Amplitude
open scoped Topology Classical

theorem atlas_transfer {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (charts : DomainCharts) (read : FlatAngularReads μ)
    {ρ η : ℝ} (ip : 0 < η) (wide : 4*η < ρ) (reg : Regular ρ η)
    {n i : ℕ} (clear : atlasClean n i)
    {h B ε : ℝ} (big : B ≤ n) (fine : panelStep n ≤ h) (ep : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ᶠ M : ℝ in atTop, ∀ S T : PathPanel,
      (inBox B M T → panelRoom h M N T S →
        panelPrice ρ (panelStep i/2) η M true T ≤ panelPrice ρ (panelStep i) η N true S + ε) ∧
      (inBox B N S → panelRoom h N M S T →
        panelPrice ρ (panelStep i) η N false S ≤ panelPrice ρ (panelStep i/2) η M false T + ε) := by
  let δ := panelStep i
  choose l price using atlas_price charts read ip wide reg clear
  have good : ∀ᶠ N : ℝ in atTop, ∀ J : Palette n, ∀ b,
      |panelPrice ρ δ η N b (atlasPanel J N) - l J b| < ε/2 := by
    refine Filter.eventually_all.mpr fun J => Filter.eventually_all.mpr fun b => ?_
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (price J b) _ (half_pos ep)
  filter_upwards [good] with N here
  filter_upwards [good,eventually_gt_atTop (0:ℝ)] with M far mp
  intro S T
  have dp := panel_step_pos i
  constructor
  · intro bound room
    obtain ⟨J,a,b⟩ := atlas_squeeze big fine bound room
    refine (panel_price_mono _ _ _ _ _ a).trans ?_
    have half := (panel_half ρ η dp mp (atlasPanel J M)).1
    have mono : panelPrice ρ δ η N true (atlasPanel J N) ≤ panelPrice ρ δ η N true S :=
      panel_price_mono _ _ _ _ _ b
    linarith only [half,mono,(abs_lt.mp (far J true)).2,(abs_lt.mp (here J true)).1]
  intro bound room
  obtain ⟨J,a,b⟩ := atlas_squeeze big fine bound room
  refine (panel_price_mono _ _ _ _ _ a).trans ?_
  have half := (panel_half ρ η dp mp (atlasPanel J M)).2
  have mono : panelPrice ρ (δ/2) η M false (atlasPanel J M) ≤ panelPrice ρ (δ/2) η M false T :=
    panel_price_mono _ _ _ _ _ b
  linarith only [half,mono,(abs_lt.mp (far J false)).1,(abs_lt.mp (here J false)).2]

#print axioms atlas_transfer
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
