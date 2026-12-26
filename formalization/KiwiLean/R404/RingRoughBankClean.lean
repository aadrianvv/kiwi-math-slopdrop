import KiwiLean.R404.RingRoughBankRaster

/-! Test only the generic raster with its nonresonant walls.
Its geometry can be selected before any tuple of marks. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

open Banks

def RectanglePricesAt (R : RasterSchedule) (e : ℝ) : Prop :=
  ∀ Z : Set ℝ, Z.Countable → ∀ S : Finset Index,
    ∃ᶠ γ in 𝓝[>] (0:ℝ), γ ∉ Z ∧ ∀ (B : Finset Site) (k : ℕ),
      ∀ (t u : ℚ) (tp : 0 < t) (tu : t < u) (u1 : u < 1), ∀ᵐ y : Tuple k, Function.Injective y →
        ∃ a : ℝ, 0 < a ∧ 3*a ≤ e ∧ (Pairwise fun i j => 7*a < γ*dist (y i) (y j)) ∧
          ∃ᶠ δ in 𝓝[>] (0:ℝ), ∃ L M, PositivePrices
            (tests (probes e γ δ a (R S t u tp tu u1) B y L M))

theorem RectanglePricesAt.paths {R : RasterSchedule} {e : ℝ} (prices : RectanglePricesAt R e) :
    TuplePricesAt R e := by
  intro Z ct S
  refine (prices Z ct S).mono ?_
  rintro γ ⟨out,h⟩
  refine ⟨out,?_⟩
  intro B k t u tp tu u1
  filter_upwards [h B k t u tp tu u1] with y observe
  intro inj
  obtain ⟨a,ap,ae,away,pay⟩ := observe inj
  refine ⟨a,ap,ae,away,pay.mono ?_⟩
  rintro δ ⟨L,M,price⟩
  exact ⟨L,M,Banks.tuple price⟩

theorem snapshot_of_clean_prices (charts : DomainCharts) (read : AngularRectanglePrices)
    {Z : Set ℝ} (ct : Z.Countable)
    (paths : ∃ᶠ e in 𝓝[>] (0:ℝ), RectanglePricesAt (cleanRaster Z ct) e) :
    ∃ v, Tendsto (nearState (-1)) atTop (𝓝 v) := by
  obtain ⟨ρ,rp,rs,stable⟩ := stable_of_integer_paths charts read.paths
  apply snapshot_of_ring_tests charts rp rs stable
  refine (paths.and_eventually self_mem_nhdsWithin).mono ?_
  exact fun _ h => rings_of_tuple_prices (clean_valid Z ct) charts
    (read.paths.prices charts) h.2 h.1.paths

#print axioms snapshot_of_clean_prices
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
