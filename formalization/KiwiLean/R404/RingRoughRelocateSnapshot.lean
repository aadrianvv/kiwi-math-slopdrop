import KiwiLean.R404.RingRoughRelocateTuple

/-! All probabilistic input for the snapshot is now concentrated in
DomainCharts and countably many fixed unpainted rational-box prices.
The tuple condition is entirely deterministic after the marks are
drawn. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

open Banks

def Prepared (R : RasterSchedule) (e : ℝ) :=
  ∀ Z : Set ℝ, Z.Countable → ∀ S : Finset Index,
    ∃ᶠ γ in 𝓝[>] (0:ℝ), γ ∉ Z ∧ ∀ (B : Finset Site) (k : ℕ),
      ∀ (t u : ℚ) (tp : 0 < t) (tu : t < u) (u1 : u < 1), ∀ᵐ y : Tuple k, Function.Injective y →
        ∃ a : ℝ, 0 < a ∧ 3*a ≤ e ∧ (Pairwise fun i j => 7*a < γ*dist (y i) (y j)) ∧
          ∃ᶠ δ in 𝓝[>] (0:ℝ), ReadyRaster γ δ (R S t u tp tu u1) B y ∧ ReadyShell e γ δ a y

theorem Prepared.prices {R : RasterSchedule} {e : ℝ} (h : Prepared R e)
    (charts : DomainCharts) (read : RationalPrices) : TuplePricesAt R e := by
  obtain ⟨G,law⟩ := read.complete
  intro Z ct S
  refine ((h Z ct S).and_eventually self_mem_nhdsWithin).mono ?_
  rintro γ ⟨⟨out,test⟩,gp⟩
  refine ⟨out,?_⟩
  intro B k t u tp tu u1
  filter_upwards [test B k t u tp tu u1] with y observe
  intro inj
  obtain ⟨a,ap,ae,away,pay⟩ := observe inj
  refine ⟨a,ap,ae,away,pay.mono ?_⟩
  exact fun _ valid => law.tuple charts gp valid.1 valid.2

theorem snapshot_of_prepared (charts : DomainCharts) (read : RationalPrices)
    {R : RasterSchedule} (valid : ValidRaster R)
    (h : ∃ᶠ e in 𝓝[>] (0:ℝ), Prepared R e) :
    ∃ v, Tendsto (nearState (-1)) atTop (𝓝 v) := by
  have paths := (read.literal.boxes.rooms charts).leaves.separated charts
  obtain ⟨ρ,rp,rs,stable⟩ := stable_of_integer_paths charts paths.paths
  apply snapshot_of_ring_tests charts rp rs stable
  refine (h.and_eventually self_mem_nhdsWithin).mono ?_
  exact fun _ m => rings_of_tuple_prices valid charts (paths.paths.prices charts)
    m.2 (m.1.prices charts read)

#print axioms snapshot_of_prepared
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
