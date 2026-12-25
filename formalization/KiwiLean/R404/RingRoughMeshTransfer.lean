import KiwiLean.R404.RingRoughMeshPrice

/-! Uniform two-mesh comparison at real radii from the finitely many
rounded panel prices at one accuracy. Both the domain and the square
width are compared in the direction required by each colour. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter Metric Rim RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam.Arms PivotalAngle.Amplitude
open scoped Topology Classical

theorem anchor_transfer (charts : DomainCharts) (read : IntegerPathPrices)
    {ρ η : ℝ} (ip : 0 < η) (wide : 4*η < ρ) (reg : Regular ρ η)
    {n i : ℕ} (clear : atlasClean n i)
    {h B ε : ℝ} (big : B+1 ≤ n) (fine : panelStep n ≤ min (h/3) 1) (ep : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ᶠ M : ℝ in atTop, ∀ S T : PathPanel,
      (inBox B M T → panelRoom h M N T S →
        panelPrice ρ (panelStep i/2) η M true T ≤ panelPrice ρ (panelStep i) η N true S + ε) ∧
      (inBox B N S → panelRoom h N M S T →
        panelPrice ρ (panelStep i) η N false S ≤ panelPrice ρ (panelStep i/2) η M false T + ε) := by
  let δ := panelStep i
  choose l price using anchor_price charts read ip wide reg clear
  have good : ∀ᶠ N : ℝ in atTop, ∀ J : Palette n, ∀ b,
      |panelPrice ρ (anchorWidth δ N) η N b (atlasPanel J (anchor N)) - l J b| < ε/2 := by
    refine Filter.eventually_all.mpr fun J => Filter.eventually_all.mpr fun b => ?_
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (price J b) _ (half_pos ep)
  have close := close_mesh (B+2) ((panel_step_pos n).trans_le fine)
  filter_upwards [good,close,eventually_ge_atTop (2:ℝ)] with N here cn np
  filter_upwards [good,close,eventually_ge_atTop (2:ℝ)] with M far cm mp
  intro S T
  have now := (anchor_widths (panel_step_pos i) np).2
  have later := (anchor_widths (panel_step_pos i) mp).1
  constructor
  · intro bound room
    obtain ⟨J,a,b⟩ := anchor_squeeze big fine cm cn bound room
    refine (panel_price_mono _ _ _ _ _ a).trans ?_
    have half := (ordered_widths ρ η later (atlasPanel J (anchor M))).1
    have mono : panelPrice ρ (anchorWidth δ N) η N true (atlasPanel J (anchor N)) ≤
        panelPrice ρ δ η N true S :=
      (ordered_widths ρ η now _).1.trans (panel_price_mono _ _ _ _ _ b)
    linarith only [half,mono,(abs_lt.mp (far J true)).2,(abs_lt.mp (here J true)).1]
  intro bound room
  obtain ⟨J,a,b⟩ := anchor_squeeze big fine cn cm bound room
  refine (panel_price_mono _ _ _ _ _ a).trans ?_
  have half := (ordered_widths ρ η now (atlasPanel J (anchor N))).2
  have mono : panelPrice ρ (anchorWidth δ M) η M false (atlasPanel J (anchor M)) ≤
      panelPrice ρ (δ/2) η M false T :=
    (ordered_widths ρ η later _).2.trans (panel_price_mono _ _ _ _ _ b)
  linarith only [half,mono,(abs_lt.mp (far J false)).1,(abs_lt.mp (here J false)).2]

#print axioms anchor_transfer
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
