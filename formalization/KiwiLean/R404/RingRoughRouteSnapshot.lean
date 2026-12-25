import KiwiLean.R404.RingRoughRouteTuple
import KiwiLean.R404.RingRoughRouteStable

/-! # The angular and ranked tests from ordinary paths

All events observed on the couplings are individual unpainted paths
of one colour. The arbitrary-radii couplings and the integer-mesh
coupling may be chosen separately, even on different spaces.
No continuity of an arm event is assumed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

def SnapshotPathReads {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) : Prop :=
  ∃ G : ℕ → Ω → Config, (∀ n, MeasurePreserving (G n) μ (siteLaw critical)) ∧
    RankedRoadReads μ G ∧ ∃ᶠ e in 𝓝[>] (0:ℝ), SeparatePathReads μ G e

theorem rings_of_separate_paths {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (charts : DomainCharts) (prices : Rim.RoadPrices)
    (G : ℕ → Ω → Config) (law : ∀ n, MeasurePreserving (G n) μ (siteLaw critical))
    (roads : ∀ γ : ℝ, 0 < γ → ∀ k : ℕ, ∀ᵐ y : Tuple k, ∀ j : Fin k,
      Rim.RadialComparison μ G meshRadius (fun n => points γ n y j))
    {e : ℝ} (ep : 0 < e) (input : SeparatePathReads μ G e) : RingTests e := by
  obtain ⟨bad,ct,uniform⟩ := clear_scales ep
  intro S
  refine ((input bad ct S).and_eventually self_mem_nhdsWithin).mono ?_
  rintro γ ⟨⟨out,test⟩,gp⟩ B k t u tp tu u1
  have pos : 0 < γ := gp
  let T := chosenRaster S t u tp tu u1
  have br : Bracket S t u T := (bracket_exists S (by exact_mod_cast tp : (0:ℝ) < t)
    (by exact_mod_cast tu : (t:ℝ) < u) (by exact_mod_cast u1)).choose_spec
  filter_upwards [test B k t u tp tu u1,uniform γ out pos k,
    ae_all_iff.mpr (fun i => raster_clear pos B k (T i)),roads γ pos k] with y observe clear pixel pass
  intro inj
  obtain ⟨ρ,rp,rs,apart,origin⟩ := ranked_conditioning_from_comparisons μ charts prices G law
    ep pos y inj pass
  obtain ⟨a,ap,ae,away,tests⟩ := observe inj
  refine ⟨ρ,rp,rs.le,apart,?_⟩
  intro ε hp
  have ready : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < a/2 ∧
      (∀ m : ℕ, 4 ≤ m → shellsClear e γ δ a y m) ∧ ∀ i, rasterClear γ δ B y (T i) :=
    (show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and
      (((eventually_lt_nhds (half_pos ap)).filter_mono nhdsWithin_le_nhds).and
        ((clear a ap ae away).and (eventually_all.mpr fun i => pixel i inj)))
  refine (tests.and_eventually ready).mono ?_
  rintro δ ⟨⟨read,shell⟩,dp,small,good,fixed⟩
  have span (σ : Fin k → Bool) (j : Fin k) :
      eventCauchy μ (fun n => G n ⁻¹' singleSpan e γ δ y σ j n) := by
    refine span_of_gates μ charts G law pos ap ae small.le dp away ?_
    filter_upwards [shell j,eventually_ge_atTop (4:ℕ)] with m gates big
    exact fun idx => gate_of_shell μ (G:=G) (good m big) (j:=j) (idx:=idx) (gates idx) σ
  refine origin.mono ?_
  rintro η ⟨_,_,cond,floor⟩
  exact raster_compare μ G law hp br pos rp apart cond floor fixed read span

theorem rings_of_ordinary_paths {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (charts : DomainCharts) (prices : Rim.RoadPrices)
    (G : ℕ → Ω → Config) (law : ∀ n, MeasurePreserving (G n) μ (siteLaw critical))
    (roads : RankedRoadReads μ G)
    {e : ℝ} (ep : 0 < e) (input : SeparatePathReads μ G e) : RingTests e := by
  refine rings_of_separate_paths μ charts prices G law ?_ ep input
  intro γ gp k
  filter_upwards [roads γ gp k] with y hy
  exact fun j => Rim.comparison_of_roads charts law mesh_big (hy j)

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsFiniteMeasure μ] {ν : Measure Ω'} [IsFiniteMeasure ν]

theorem ranked_reads_of_ordinary_paths (charts : DomainCharts)
    (angular : AngularPathReads μ) (paths : SnapshotPathReads ν) :
    (∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1/10000 ∧ Stable (ringExperiment ρ)) ∧
    ∃ᶠ e in 𝓝[>] (0:ℝ), RingTests e := by
  obtain ⟨G,law,roads,tests⟩ := paths
  refine ⟨stable_of_angular_paths charts angular,?_⟩
  refine (tests.and_eventually self_mem_nhdsWithin).mono ?_
  exact fun _ h => rings_of_ordinary_paths ν charts (angular.prices charts) G law roads h.2 h.1

theorem snapshot_of_ordinary_paths (charts : DomainCharts)
    (angular : AngularPathReads μ) (paths : SnapshotPathReads ν) :
    ∃ v, Tendsto (nearState (-1)) atTop (𝓝 v) := by
  obtain ⟨⟨ρ,rp,rs,stable⟩,rings⟩ := ranked_reads_of_ordinary_paths charts angular paths
  exact snapshot_of_ring_tests charts rp rs stable rings

#print axioms ranked_reads_of_ordinary_paths
#print axioms snapshot_of_ordinary_paths
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
