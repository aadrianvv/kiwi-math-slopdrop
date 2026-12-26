import KiwiLean.R404.RingRoughSignalTuple

/-! # The snapshot test from unconditioned scalar path prices

The pair of regular radii is chosen before the square width and
independently of all random variables used to read that width.
Consequently no convergence in law of marked clusters or global
coupling over a continuum of marks enters the criterion. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

abbrev RasterSchedule :=
  ∀ S : Finset Index, ∀ t u : ℚ, 0 < t → t < u → u < 1 → (↥S → PixelTest)

def ValidRaster (R : RasterSchedule) : Prop :=
  ∀ S (t u : ℚ) tp tu u1, Bracket S t u (R S t u tp tu u1)

def TuplePricesAt (R : RasterSchedule) (e : ℝ) : Prop :=
  ∀ Z : Set ℝ, Z.Countable → ∀ S : Finset Index,
    ∃ᶠ γ in 𝓝[>] (0:ℝ), γ ∉ Z ∧ ∀ (B : Finset Site) (k : ℕ),
      ∀ (t u : ℚ) (tp : 0 < t) (tu : t < u) (u1 : u < 1), ∀ᵐ y : Tuple k, Function.Injective y →
        ∃ a : ℝ, 0 < a ∧ 3*a ≤ e ∧ (Pairwise fun i j => 7*a < γ*dist (y i) (y j)) ∧
          ∃ᶠ δ in 𝓝[>] (0:ℝ), ∃ L M, PositivePrices
            (tupleSignals e γ δ a (R S t u tp tu u1) B y L M)

theorem rings_of_tuple_prices {R : RasterSchedule} (valid : ValidRaster R)
    (charts : DomainCharts) (prices : Rim.RoadPrices)
    {e : ℝ} (ep : 0 < e) (input : TuplePricesAt R e) : RingTests e := by
  obtain ⟨bad,ct,clearances⟩ := clear_scales ep
  obtain ⟨A,ac,outer⟩ := Rim.regular_surface prices
  choose! E ec reg using outer
  intro S
  refine ((input bad ct S).and_eventually self_mem_nhdsWithin).mono ?_
  rintro γ ⟨⟨out,test⟩,gp⟩ B k t u tp tu u1
  have pos : 0 < γ := gp
  let T := R S t u tp tu u1
  have br : Bracket S t u T := valid S t u tp tu u1
  filter_upwards [test B k t u tp tu u1,clearances γ out pos k,
    ae_all_iff.mpr (fun i => raster_clear pos B k (T i))] with y observe clear pixel
  intro inj
  obtain ⟨ρ,rp,rs,apart,outerOk,inner⟩ := calibrated_ring_radii y inj ep pos A ac E ec
  obtain ⟨a,ap,ae,away,tests⟩ := observe inj
  refine ⟨ρ,rp,rs.le,apart,?_⟩
  intro ε hp
  have ready : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < a/2 ∧
      (∀ m : ℕ, 4 ≤ m → shellsClear e γ δ a y m) ∧ ∀ i, rasterClear γ δ B y (T i) :=
    (show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and
      (((eventually_lt_nhds (half_pos ap)).filter_mono nhdsWithin_le_nhds).and
        ((clear a ap ae away).and (eventually_all.mpr fun i => pixel i inj)))
  refine (tests.and_eventually ready).mono ?_
  rintro δ ⟨⟨L,M,price⟩,dp,small,good,fixed⟩
  obtain ⟨G,law,ports,read,shell⟩ := sample_tuple price
  have span (σ : Fin k → Bool) (j : Fin k) :
      eventCauchy uniform (fun n => G n ⁻¹' singleSpan e γ δ y σ j n) := by
    refine span_of_gates uniform charts G law pos ap ae small.le dp away ?_
    filter_upwards [shell j,eventually_ge_atTop (4:ℕ)] with m gates big
    exact fun idx => gate_of_shell uniform (G:=G) (good m big) (j:=j) (idx:=idx) (gates idx) σ
  refine inner.mono ?_
  rintro η ⟨ip,near,ok⟩
  have wide : 4*η < ρ := by linarith
  obtain ⟨c,cp,mass⟩ := ranked_rings_floor_from_rectangles charts ip (by linarith : 2*η < ρ) k
  refine raster_compare uniform G law hp br pos rp apart ?_ ⟨c,cp,?_⟩ fixed read span
  · have all := event_cauchy_all uniform
      (fun j => Rim.placedRadial G meshRadius (fun n => points γ n y j) ρ η)
      (fun j => (compare_portals charts law mesh_big (ports j)).regular_cauchy prices law
        mesh_big ip wide (reg ρ outerOk η ok ip wide))
    convert all using 1
    funext n
    ext ω
    simp [tupleRings,Rim.rings,Rim.placedRadial]
  filter_upwards [mesh_big.eventually mass,separated_disks pos rp apart] with n pay sep
  exact pay _ (Finset.card_image_le.trans (by simp)) sep

def TuplePathPrices (e : ℝ) := TuplePricesAt chosenRaster e

theorem rings_of_path_prices (charts : DomainCharts) (prices : Rim.RoadPrices)
    {e : ℝ} (ep : 0 < e) (input : TuplePathPrices e) : RingTests e := by
  refine rings_of_tuple_prices (R:=chosenRaster) ?_ charts prices ep input
  intro S t u tp tu u1
  exact (bracket_exists S (by exact_mod_cast tp : (0:ℝ) < t)
    (by exact_mod_cast tu : (t:ℝ) < u) (by exact_mod_cast u1)).choose_spec

theorem snapshot_of_path_prices (charts : DomainCharts) (angular : AngularPathPrices)
    (paths : ∃ᶠ e in 𝓝[>] (0:ℝ), TuplePathPrices e) :
    ∃ v, Tendsto (nearState (-1)) atTop (𝓝 v) := by
  have read := angular_from_prices angular
  obtain ⟨ρ,rp,rs,stable⟩ := stable_of_axial_paths charts read
  apply snapshot_of_ring_tests charts rp rs stable
  refine (paths.and_eventually self_mem_nhdsWithin).mono ?_
  exact fun _ h => rings_of_path_prices charts (read.prices charts) h.2 h.1

#print axioms rings_of_tuple_prices
#print axioms rings_of_path_prices
#print axioms snapshot_of_path_prices
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
