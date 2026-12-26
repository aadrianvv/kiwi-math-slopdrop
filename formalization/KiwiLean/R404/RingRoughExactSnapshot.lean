import KiwiLean.R404.RingRoughExactRead

/-! A single complete coupling supplies both the moving tuple
experiments and the auxiliary angular estimates. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

open Banks

theorem prepared_prices {G : ℕ → ℝ → Config} (law : Complete G) (charts : DomainCharts)
    {e : ℝ} (ep : 0 < e) : TuplePricesAt cleanSchedule e := by
  intro Z ct S
  refine (((prepared_raster ep) Z ct S).and_eventually self_mem_nhdsWithin).mono ?_
  rintro γ ⟨⟨out,test⟩,gp⟩
  refine ⟨out,?_⟩
  intro B k t u tp tu u1
  filter_upwards [test B k t u tp tu u1] with y observe
  intro inj
  obtain ⟨a,ap,ae,away,pay⟩ := observe inj
  refine ⟨a,ap,ae,away,pay.mono ?_⟩
  exact fun _ valid => law.tuple charts gp valid.1 valid.2

theorem snapshot_of_complete {G : ℕ → ℝ → Config} (charts : DomainCharts) (law : Complete G) :
    ∃ v, Tendsto (nearState (-1)) atTop (𝓝 v) := by
  have paths := (law.prices.boxes.rooms charts).leaves.separated charts
  obtain ⟨ρ,rp,rs,stable⟩ := stable_of_integer_paths charts paths.paths
  apply snapshot_of_ring_tests charts rp rs stable
  have pos : ∀ᶠ e in 𝓝[>] (0:ℝ), 0 < e := self_mem_nhdsWithin
  exact pos.frequently.mono fun _ ep => rings_of_tuple_prices
    (clean_valid ratios count_ratios) charts (paths.paths.prices charts) ep
    (prepared_prices law charts ep)

#print axioms snapshot_of_complete
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
